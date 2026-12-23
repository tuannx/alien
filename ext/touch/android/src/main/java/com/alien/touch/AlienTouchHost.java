package com.alien.touch;

import java.nio.charset.StandardCharsets;
import java.util.Set;
import java.util.concurrent.atomic.AtomicLong;

/**
 * Android host coordinator bridging AlienJniBridge, AlienViewReconciler, AlienViewBackend,
 * AMEV encoding, AMMQ/AMMR measurement, AMEF delivery/ack, Pass-2 recovery, and reentrancy guards.
 * All methods must be invoked on the owner thread that constructed the host.
 */
public final class AlienTouchHost implements AutoCloseable {

    public interface EffectHandler { void onEffects(AmProtocol.AmEffectPacket packet); }

    public interface PhysicsFrameListener {
        void onPhysicsValue(int nodeId, int propKind, int valueFormat, boolean settled, int value);
    }

    /** Per-scrollable-node provenance and pending/committed scroll state. */
    public static final class ScrollTrack {
        public long listId, bindIncarnation, scrollGen, jumpSeq, lastSampleSeq;
        public long committedLogicalScrollYQ4, pendingLogicalScrollYQ4, pendingSampleSeq;
        public boolean hasPendingScroll;
    }

    public static final int RELOAD_FLAG_DIFF         = 1;
    public static final int RELOAD_FLAG_AUTO_MIGRATE = 2;
    public static final int RELOAD_FLAG_FORCE_RESET  = 4;

    private static final AtomicLong NEXT_INSTANCE_GEN = new AtomicLong(1L);

    private final long instanceGen;
    private final Thread ownerThread;
    private final AlienViewBackend backend;
    private final AlienViewReconciler reconciler;
    private final AlienInsetsTracker insetsTracker = new AlienInsetsTracker();
    private final AlienDeepLinkQueue deepLinkQueue;
    private final AmProtocol.LongSet outstandingRefreshNodes = new AmProtocol.LongSet(4);
    private long handle, hostMeasureEnvGen = 1L, committedMeasureEnvGen = 0L, activeCodeEpoch = 1L;
    private int committedScaleQ4 = AmProtocol.AM_SCALE_Q4_MIN;
    private int lastViewportWQ4, lastViewportHQ4, lastSafeTopQ4, lastSafeBotQ4, recoveryCount;
    private boolean hasViewport, closed, turnInProgress, applyInProgress, closeRequested;
    private boolean autoAckEffects = true, autoRecoverOnApplyFailure = true, animTickInProgress;
    private EffectHandler effectHandler;
    private long staleScrollDropCount;
    private RuntimeException lastApplyError;
    private Throwable pass2Failure;
    private AmProtocol.AmEffectPacket lastEffects;

    /* Owner-thread reusable scratch buffers (zero per-frame JNI/encoding allocations). */
    private final long[] scratchMeta = new long[AlienJniBridge.META_EXT_LEN];
    private final int[] scratchReceipts = new int[AlienJniBridge.RECEIPTS_BUF_LEN];
    private final int[] scratchEffectLen = new int[1];
    private final int[] animTickScratch = new int[256];
    private byte[] scratchPayload = new byte[16384];
    private byte[] scratchAmev = new byte[256];
    private final byte[] scratchAmmr = new byte[AmProtocol.AM_AMMR_HDR_SIZE + AmProtocol.AM_MAX_MEASURE_BATCH * 12];
    private final long[] scratchMeasureRecs = new long[3 * AmProtocol.AM_MAX_MEASURE_BATCH];

    /* Unboxed O(1) per-node tracking tables. */
    private final AmProtocol.LongObjMap<ScrollTrack> scrollTracks = new AmProtocol.LongObjMap<ScrollTrack>(8);
    private final AmProtocol.LongLongMap textMaxRevByNode = new AmProtocol.LongLongMap(8);
    private final AmProtocol.LongObjMap<String> committedTextByNode = new AmProtocol.LongObjMap<String>(8);
    private final AmProtocol.LongObjMap<Boolean> committedCheckedByNode = new AmProtocol.LongObjMap<Boolean>(8);

    public AlienTouchHost(int hostPolicyMask, AlienViewBackend backend) {
        this(hostPolicyMask, backend, AlienJniBridge.SLAB_TIER_MAX, AmProtocol.PROFILE_LEGACY_V1);
    }

    public AlienTouchHost(int hostPolicyMask, AlienViewBackend backend, int slabTier) {
        this(hostPolicyMask, backend, slabTier, AmProtocol.PROFILE_LEGACY_V1);
    }

    public AlienTouchHost(int hostPolicyMask, AlienViewBackend backend, int slabTier, int profile) {
        if (backend == null) throw new IllegalArgumentException("backend must not be null");
        if (!AmProtocol.isValidProfile(profile)) throw new IllegalArgumentException("Invalid profile: " + profile);
        this.instanceGen = NEXT_INSTANCE_GEN.getAndIncrement();
        this.deepLinkQueue = new AlienDeepLinkQueue(this.instanceGen, null);
        this.ownerThread = Thread.currentThread();
        this.backend = backend;
        this.reconciler = new AlienViewReconciler(profile);
        this.handle = (profile == AmProtocol.PROFILE_LEGACY_V1)
            ? AlienJniBridge.nativeCreateWithTier(hostPolicyMask, slabTier)
            : AlienJniBridge.nativeCreateWithTierProfile(hostPolicyMask, slabTier, profile);
        if (this.handle == 0L) throw new IllegalStateException("am_app_create failed (handle == 0)");
        try {
            backend.setProfile(profile);
            installBackendListeners();
        } catch (RuntimeException | Error e) {
            try { closeNow(); } catch (RuntimeException | Error c) { if (c != e) e.addSuppressed(c); }
            throw e;
        }
    }

    /* Suppress synchronous backend callbacks emitted during an active turn or apply. */
    private boolean canDispatchBackendEvent() { return !turnInProgress && !applyInProgress && !closed; }

    private void installBackendListeners() {
        backend.setTapListener((id, h, ep) -> { if (canDispatchBackendEvent()) sendTap(id, h, ep); });
        backend.setScrollListener((id, h, y, vh, vel, ep, gen, inc) -> {
            if (canDispatchBackendEvent()) sendScroll(id, h, y, vh, vel, ep, gen, inc);
        });
        backend.setTextChangeListener((id, h, txt, ep) -> { if (canDispatchBackendEvent()) sendTextChange(id, h, txt, ep); });
        backend.setTextSubmitListener((id, h, txt, ep) -> { if (canDispatchBackendEvent()) sendTextSubmit(id, h, txt, ep); });
        backend.setToggleListener((id, h, ck, ep) -> { if (canDispatchBackendEvent()) sendToggle(id, h, ck, ep); });
        backend.setDismissModalListener((id, h, d, ep) -> { if (canDispatchBackendEvent()) sendDismissModal(id, h, d, ep); });
        backend.setLongPressListener((id, h, ep) -> { if (canDispatchBackendEvent()) sendLongPress(id, h, ep); });
        backend.setSwipeListener((id, h, dir, dx, dy, ms, ep) -> {
            if (canDispatchBackendEvent()) sendSwipe(id, h, dir, dx, dy, ms, ep);
        });
        backend.setRefreshListener((id, h, pull, ep) -> { if (canDispatchBackendEvent()) sendRefresh(id, h, pull, ep); });
    }

    private void clearBackendListeners() {
        backend.setTapListener(null);
        backend.setScrollListener(null);
        backend.setTextChangeListener(null);
        backend.setTextSubmitListener(null);
        backend.setToggleListener(null);
        backend.setDismissModalListener(null);
        backend.setLongPressListener(null);
        backend.setSwipeListener(null);
        backend.setRefreshListener(null);
    }

    private void clearTrackingTables() {
        scrollTracks.clear();
        textMaxRevByNode.clear();
        committedTextByNode.clear();
        committedCheckedByNode.clear();
        outstandingRefreshNodes.clear();
    }

    public int getProfile()                       { return reconciler.getProfile(); }
    public long getInstanceGen()                  { return instanceGen; }
    public AlienInsetsTracker getInsetsTracker()  { return insetsTracker; }
    public AlienDeepLinkQueue getDeepLinkQueue()  { return deepLinkQueue; }
    public long getHandle()                       { return handle; }
    public AlienViewReconciler getReconciler()    { return reconciler; }
    public long getActiveCodeEpoch()              { return activeCodeEpoch; }
    public long getMeasureEnvGen()                { return hostMeasureEnvGen; }
    public int getCommittedScaleQ4()              { return committedScaleQ4; }
    public int getRecoveryCount()                 { return recoveryCount; }
    public long getStaleScrollDropCount()         { return staleScrollDropCount; }
    public ScrollTrack getScrollTrack(long id)    { return scrollTracks.get(id); }
    public long getCommittedTextRev(long id)      { return getMaxTextRev(id); }
    public RuntimeException getLastApplyError()   { return lastApplyError; }
    public AmProtocol.AmEffectPacket getLastEffects() { return lastEffects; }
    public boolean isClosed()                     { return closed; }
    public void setEffectHandler(EffectHandler h) { this.effectHandler = h; }
    public void setAutoAckEffects(boolean v)      { this.autoAckEffects = v; }
    public void setAutoRecoverOnApplyFailure(boolean v) { this.autoRecoverOnApplyFailure = v; }

    public String getCommittedText(long nodeId) {
        String s = committedTextByNode.get(nodeId);
        if (s != null) return s;
        AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(nodeId);
        return (n != null) ? n.text : null;
    }

    public int loadBytecode(byte[] ambc)          { checkOwnerAndOpen(); return AlienJniBridge.nativeLoadBytecode(handle, ambc); }
    public int registerAot(String moduleName)     { checkOwnerAndOpen(); return AlienJniBridge.nativeRegisterAot(handle, moduleName); }
    public int bindEmbeddedAot()                  { checkOwnerAndOpen(); return AlienJniBridge.nativeBindEmbeddedAot(handle); }
    public static byte[] applyDeltaAmdp(byte[] baseAmbc, byte[] amdp) { return AlienJniBridge.nativeApplyDeltaAmdp(baseAmbc, amdp); }

    private int runReloadOp(int mode, byte[] ambc, byte[] optViewportAmev, int flags) {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        turnInProgress = true;
        try {
            byte[] payload;
            if (mode == 0)      payload = AlienJniBridge.nativeHotReload(handle, ambc, optViewportAmev, scratchMeta, scratchReceipts);
            else if (mode == 1) payload = AlienJniBridge.nativeHotReloadDiff(handle, ambc, optViewportAmev, scratchMeta, scratchReceipts);
            else if (mode == 2) payload = AlienJniBridge.nativeHotReloadLive(handle, ambc, optViewportAmev, flags, scratchMeta, scratchReceipts);
            else                payload = AlienJniBridge.nativeTapeReplayReload(handle, ambc, flags, scratchMeta, scratchReceipts);
            int payloadLen = (payload != null) ? payload.length : 0;
            scratchMeta[AlienJniBridge.META_PAYLOAD_LEN] = payloadLen;
            return finishTransactionScratch(payload, payloadLen, committedScaleQ4, hostMeasureEnvGen);
        } finally {
            finishTurnCleanup();
        }
    }

    public int hotReload(byte[] ambc)                                       { return runReloadOp(0, ambc, null, 0); }
    public int hotReload(byte[] ambc, byte[] optViewportAmev)               { return runReloadOp(0, ambc, optViewportAmev, 0); }
    public int hotReloadDiff(byte[] ambc)                                   { return runReloadOp(1, ambc, null, 0); }
    public int hotReloadDiff(byte[] ambc, byte[] optViewportAmev)           { return runReloadOp(1, ambc, optViewportAmev, 0); }
    public int hotReloadLive(byte[] ambc, int flags)                        { return runReloadOp(2, ambc, null, flags); }
    public int hotReloadLive(byte[] ambc, byte[] optViewportAmev, int flags) { return runReloadOp(2, ambc, optViewportAmev, flags); }
    public int hotReloadReplayTape(byte[] ambc, int flags)                  { return runReloadOp(3, ambc, null, flags); }

    public int startGestureTape() { checkOwnerAndOpen(); return turnInProgress ? AmProtocol.AM_ERR_BUSY : AlienJniBridge.nativeTapeStart(handle); }
    public int stopGestureTape()  { checkOwnerAndOpen(); return turnInProgress ? AmProtocol.AM_ERR_BUSY : AlienJniBridge.nativeTapeStop(handle); }
    public int gestureTapeCount() {
        checkOwnerAndOpen();
        if (turnInProgress) return 0;
        int n = AlienJniBridge.nativeTapeCount(handle);
        return Math.max(0, n);
    }

    /** Advance hostMeasureEnvGen (synced into the insets tracker); false at the rollover limit. */
    private boolean bumpMeasureEnvGen() {
        if (hostMeasureEnvGen + 1L >= AmProtocol.AM_ROLLOVER_LIMIT) return false;
        insetsTracker.syncMinimumGen(++hostMeasureEnvGen);
        return true;
    }

    public long invalidateMeasureEnvDeferred() {
        checkOwnerAndOpen();
        if (!bumpMeasureEnvGen()) throw new IllegalStateException("measureEnvGen rollover limit reached");
        return hostMeasureEnvGen;
    }

    public int invalidateMeasureEnv() {
        checkOwnerAndOpen();
        if (!bumpMeasureEnvGen()) return AmProtocol.AM_ERR_INVALID;
        if (hasViewport && !turnInProgress && !applyInProgress) {
            if (reconciler.getProfile() == AmProtocol.PROFILE_WAVE3_V1 && insetsTracker.getCommitted() != null) {
                AlienInsetsTracker.Env c = insetsTracker.getCommitted();
                return sendViewportAndInsets(c.scaleQ4, c.wQ4, c.hQ4,
                    c.safeTopQ4, c.safeBottomQ4, c.safeLeftQ4, c.safeRightQ4, c.keyboardBottomQ4);
            }
            return sendViewport(committedScaleQ4, lastViewportWQ4, lastViewportHQ4, lastSafeTopQ4, lastSafeBotQ4);
        }
        return AmProtocol.AM_OK;
    }

    public int invalidateMeasureEnv(int displayScaleQ4, int widthQ4, int heightQ4, int safeTopQ4, int safeBotQ4) {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        if (!bumpMeasureEnvGen()) return AmProtocol.AM_ERR_INVALID;
        return sendViewport(displayScaleQ4, widthQ4, heightQ4, safeTopQ4, safeBotQ4);
    }

    private int encodeSingleEventScratch(long viewEpoch, long lastFrameSeq, int flags,
                                         int kind, long targetNodeId, long handlerId,
                                         long timestampMs, long arg0,
                                         int arg1, int arg2, int arg3, int arg4,
                                         long auxSeq, String optUtf8Text) {
        if (optUtf8Text != null && optUtf8Text.length() > AmProtocol.AM_STR_MAX_BYTES) {
            throw new IllegalArgumentException("AMEV string payload exceeds 65535 bytes");
        }
        byte[] strBytes = (optUtf8Text == null || optUtf8Text.isEmpty()) ? null : AmProtocol.encodeUtf8(optUtf8Text);
        int len = AmProtocol.encodeSingleEventInto(scratchAmev, viewEpoch, lastFrameSeq, flags, kind,
            targetNodeId, handlerId, timestampMs, arg0, arg1, arg2, arg3, arg4, auxSeq, strBytes);
        if (len < 0) {
            scratchAmev = new byte[Math.max(-len, scratchAmev.length * 2)];
            len = AmProtocol.encodeSingleEventInto(scratchAmev, viewEpoch, lastFrameSeq, flags, kind,
                targetNodeId, handlerId, timestampMs, arg0, arg1, arg2, arg3, arg4, auxSeq, strBytes);
        }
        return len;
    }

    private void recordCommittedViewport(long gen, int scaleQ4, int wQ4, int hQ4, int topQ4, int botQ4) {
        if (hostMeasureEnvGen < gen) hostMeasureEnvGen = gen;
        insetsTracker.syncMinimumGen(hostMeasureEnvGen);
        committedMeasureEnvGen = gen;
        committedScaleQ4 = scaleQ4;
        lastViewportWQ4 = wQ4;
        lastViewportHQ4 = hQ4;
        lastSafeTopQ4 = topQ4;
        lastSafeBotQ4 = botQ4;
        hasViewport = true;
    }

    public int sendViewport(int displayScaleQ4, int widthQ4, int heightQ4, int safeTopQ4, int safeBotQ4) {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        long plan = viewportPlan(displayScaleQ4, hostMeasureEnvGen, 1L), gen = plan >> 1;
        if (plan < 0L) return AmProtocol.AM_ERR_INVALID;
        int flags = (int) (plan & 1L);
        int amevLen = encodeSingleEventScratch(reconciler.getCommittedViewEpoch(), reconciler.getCommittedFrameSeq(),
            flags, AmProtocol.EV_VIEWPORT, 0L, 0L, 0L, displayScaleQ4, widthQ4, heightQ4, safeTopQ4, safeBotQ4, gen, null);
        int status = runTurnAtScaleSlice(scratchAmev, amevLen, displayScaleQ4, gen);
        if (status == AmProtocol.AM_OK && !closed) {
            recordCommittedViewport(gen, displayScaleQ4, widthQ4, heightQ4, safeTopQ4, safeBotQ4);
        }
        return status;
    }

    public int sendViewportAndInsets(int displayScaleQ4, int widthQ4, int heightQ4,
                                     int safeTopQ4, int safeBotQ4, int safeLeftQ4, int safeRightQ4, int keyboardBotQ4) {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        insetsTracker.syncMinimumGen(hostMeasureEnvGen);
        insetsTracker.setPendingFromAbsolutes(displayScaleQ4, widthQ4, heightQ4,
            safeTopQ4, safeBotQ4, safeLeftQ4, safeRightQ4, keyboardBotQ4);
        AlienInsetsTracker.Env staged = insetsTracker.getPending();
        int vr = insetsTracker.validateStaged(staged);
        if (vr != AmProtocol.AM_OK) return vr;
        long gen = staged.measureEnvGen;
        if (insetsTracker.isEnvGenFaulted(activeCodeEpoch, gen)) return AmProtocol.AM_ERR_INVALID;
        long vp = viewportPlan(displayScaleQ4, gen, 0L);
        int flags = (vp >= 0L) ? (int) (vp & 1L) : 0;
        int need = AmProtocol.AM_AMEV_HDR_SIZE + 2 * AmProtocol.AM_AMEV_REC_HDR_SIZE;
        if (scratchAmev.length < need) scratchAmev = new byte[Math.max(need, scratchAmev.length * 2)];
        int amevLen = AmProtocol.encodeViewportAndInsetsInto(scratchAmev, reconciler.getCommittedViewEpoch(),
            reconciler.getCommittedFrameSeq(), flags, 0L, displayScaleQ4, widthQ4, heightQ4,
            safeTopQ4, safeBotQ4, safeLeftQ4, safeRightQ4, keyboardBotQ4, gen);
        int status = runTurnAtScaleSlice(scratchAmev, amevLen, displayScaleQ4, gen);
        if (status == AmProtocol.AM_OK && !closed) {
            AlienInsetsTracker.Env committed = insetsTracker.commitTuple();
            insetsTracker.clearFaultedEnv();
            recordCommittedViewport(committed.measureEnvGen, displayScaleQ4, widthQ4, heightQ4, safeTopQ4, safeBotQ4);
        } else if (isDeterministicAppTrap(status)) {
            insetsTracker.markEnvGenFaulted(activeCodeEpoch, gen);
        }
        return status;
    }

    /** am_and_s_vp: gen' << 1 | AM_EV_FLAG_REQUEST_RESET (a committed view seeing a new scale or measure-env gen),
     *  bump 1 moving a stale gen past the committed one on a scale change; -1 at the rollover limit. */
    private long viewportPlan(int displayScaleQ4, long gen, long bump) {
        return AlienJniBridge.leaf(AlienJniBridge.LEAF_VP, reconciler.getCommittedViewEpoch(), committedScaleQ4,
            displayScaleQ4, gen, committedMeasureEnvGen, bump, 0L);
    }

    /** OVERFLOW (-2), DIV_ZERO, SHIFT, FUEL, STACK through OOM (-7): deterministic traps of the app itself. */
    private static boolean isDeterministicAppTrap(int s) {
        return s <= AmProtocol.AM_ERR_OVERFLOW && s >= AmProtocol.AM_ERR_OOM;
    }

    /* Event admission and AMEV argument routing run in am_and_s_ev (am_android_leaf_s.aln). Java only gathers the
     * committed facts into ev = [kind, profile, committed view epoch, origin epoch, node, handler, node kind |
     * enabled << 8 | refreshing << 9 (-1 when absent), bound handler (the TEXT_CHANGE one for a host-only
     * TEXT_SUBMIT), node scrollGen, x0..x4, host bits (1 refresh outstanding, 2 text over the AMEV cap),
     * scroll-track bind incarnation]; an admitted event leaves its AMEV words [target, handler, timestampMs, arg0,
     * arg1..arg4, auxSeq] in evOut. Owner-thread scratch: every send checks BUSY before touching it, so a
     * re-entrant send never clobbers an in-flight event. */
    private final long[] ev = new long[16], evOut = new long[9];

    /** AM_OK (evOut filled), a host status (BUSY, STALE_EVENT, INVALID), 1 = text rev rollover (request a reset
     *  turn) or 2 = stale scroll sample (drop and count). */
    private int admit(int kind, long nodeId, long handlerId, long origin, long x0, long x1, long x2, long x3,
                      long x4, String text) {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(nodeId);
        Long bound = (n == null) ? null
            : n.bindings.get((kind == AmProtocol.EV_TEXT_SUBMIT) ? AmProtocol.EV_TEXT_CHANGE : kind);
        ScrollTrack track = scrollTracks.get(nodeId);
        long[] e = ev;
        e[0] = kind; e[1] = reconciler.getProfile(); e[2] = reconciler.getCommittedViewEpoch(); e[3] = origin;
        e[4] = nodeId; e[5] = handlerId; e[6] = (n == null) ? -1L : n.kind | (n.enabled ? 256L : 0L)
            | (n.refreshing ? 512L : 0L);
        e[7] = (bound != null) ? bound.longValue() : 0L; e[8] = (n != null) ? n.scrollGen : 0L;
        e[9] = x0; e[10] = x1; e[11] = x2; e[12] = x3; e[13] = x4;
        e[14] = (outstandingRefreshNodes.contains(nodeId) ? 1L : 0L) | (text != null
            && AmProtocol.utf8Exceeds(text, 0, text.length(), AmProtocol.AM_STR_MAX_BYTES) ? 2L : 0L);
        e[15] = (track != null) ? track.bindIncarnation : 0L;
        return AlienJniBridge.leafCall(AlienJniBridge.LEAF_EV, e, e.length, evOut, null, 0L, 0L, 0L, 0L);
    }

    /** Encode the admitted event in evOut (with optional text) and run it as one turn. */
    private int dispatchAdmitted(int kind, String text) {
        long[] o = evOut;
        int amevLen = encodeSingleEventScratch(reconciler.getCommittedViewEpoch(), reconciler.getCommittedFrameSeq(),
            0, kind, o[0], o[1], o[2], o[3], (int) o[4], (int) o[5], (int) o[6], (int) o[7], o[8], text);
        return runTurnAtScaleSlice(scratchAmev, amevLen, committedScaleQ4, hostMeasureEnvGen);
    }

    private int sendEvent(int kind, long nodeId, long handlerId, long origin, long x0, long x1, long x2, long x3,
                          long x4, String text) {
        int g = admit(kind, nodeId, handlerId, origin, x0, x1, x2, x3, x4, text);
        return (g != AmProtocol.AM_OK) ? g : dispatchAdmitted(kind, text);
    }

    public int sendLongPress(long nodeId, long handlerId, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_LONG_PRESS, nodeId, handlerId, originViewEpoch, 0L, 0L, 0L, 0L, 0L, null);
    }

    public int sendSwipe(long nodeId, long handlerId, int direction, int dxQ4, int dyQ4,
                         int elapsedMs, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_SWIPE, nodeId, handlerId, originViewEpoch, dxQ4, dyQ4, direction, elapsedMs,
            0L, null);
    }

    public int sendRefresh(long nodeId, long handlerId, int pullQ4, long originViewEpoch) {
        int g = admit(AmProtocol.EV_REFRESH, nodeId, handlerId, originViewEpoch, pullQ4, 0L, 0L, 0L, 0L, null);
        if (g != AmProtocol.AM_OK) return g;
        outstandingRefreshNodes.add(nodeId);
        try {
            return dispatchAdmitted(AmProtocol.EV_REFRESH, null);
        } finally {
            outstandingRefreshNodes.remove(nodeId);
        }
    }

    public long enqueueDeepLinkRoute(String route) {
        checkOwnerAndOpen();
        return deepLinkQueue.enqueue(route);
    }

    public long enqueueVerifiedDeepLinkUrl(String httpsUrl, Set<String> allowedHosts, Set<String> allowedRoutes) {
        checkOwnerAndOpen();
        return deepLinkQueue.enqueueVerifiedUrl(httpsUrl, allowedHosts, allowedRoutes);
    }

    public int drainNextDeepLink() {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        AlienDeepLinkQueue.Entry head = deepLinkQueue.peekDrainable();
        if (head == null) return AmProtocol.AM_OK;
        int rc = sendEvent(AmProtocol.EV_DEEP_LINK, 0L, 0L, head.codeEpoch, 0L, 0L, 0L, 0L, 0L, head.route);
        if (rc == AmProtocol.AM_OK && !closed) deepLinkQueue.retireHead(head.ingressId);
        else if (isDeterministicAppTrap(rc) && !closed) deepLinkQueue.dropFaultedHead(head.ingressId);
        return rc;
    }

    public int sendTap(long nodeId, long handlerId, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_TAP, nodeId, handlerId, originViewEpoch, 0L, 0L, 0L, 0L, 0L, null);
    }

    public int dispatchTap(long nodeId, long handlerId, long originViewEpoch) {
        return sendTap(nodeId, handlerId, originViewEpoch);
    }

    public int sendScroll(long nodeId, long handlerId, long scrollYQ4, int viewportHQ4,
                          int velocityQ4, long originViewEpoch, long originScrollGen) {
        return sendScroll(nodeId, handlerId, scrollYQ4, viewportHQ4, velocityQ4, originViewEpoch, originScrollGen, 0L);
    }

    public int sendScroll(long nodeId, long handlerId, long scrollYQ4, int viewportHQ4,
                          int velocityQ4, long originViewEpoch, long originScrollGen, long bindIncarnation) {
        int g = admit(AmProtocol.EV_SCROLL, nodeId, handlerId, originViewEpoch, scrollYQ4, viewportHQ4, velocityQ4,
            originScrollGen, bindIncarnation, null);
        if (g == 2) staleScrollDropCount++;
        if (g != AmProtocol.AM_OK) return (g == 2) ? AmProtocol.AM_OK : g;
        AlienViewReconciler.ShadowNode node = reconciler.getCommittedNode(nodeId);
        ScrollTrack track = scrollTracks.get(nodeId);
        if (track == null) {
            track = new ScrollTrack();
            track.listId = node.listId;
            track.bindIncarnation = (bindIncarnation != 0L) ? bindIncarnation : backend.getScrollBindIncarnation(nodeId);
            track.scrollGen = originScrollGen;
            track.jumpSeq = node.jumpSeq;
            track.committedLogicalScrollYQ4 = node.committedScrollYQ4;
            scrollTracks.put(nodeId, track);
        } else if (track.scrollGen != originScrollGen) {
            track.scrollGen = originScrollGen;
            track.lastSampleSeq = 0L;
            track.hasPendingScroll = false;
        }
        long nextSeq = track.lastSampleSeq + 1L;
        if (nextSeq >= AmProtocol.AM_ROLLOVER_LIMIT) return AmProtocol.AM_ERR_OVERFLOW;
        track.pendingLogicalScrollYQ4 = scrollYQ4;
        track.pendingSampleSeq = nextSeq;
        track.hasPendingScroll = true;
        evOut[8] = nextSeq; /* the sample sequence rides as the AMEV auxSeq */
        int status = dispatchAdmitted(AmProtocol.EV_SCROLL, null);
        if (closed) return status;
        if (status == AmProtocol.AM_OK) {
            AlienViewReconciler.ShadowNode committed = reconciler.getCommittedNode(nodeId);
            if (reconciler.getCommittedViewEpoch() == originViewEpoch && committed != null
                    && committed.kind == node.kind && committed.scrollGen == originScrollGen
                    && scrollTracks.get(nodeId) == track) {
                track.lastSampleSeq = nextSeq;
                if (node.kind == AmProtocol.VIEW_SCROLL_VIEW && track.hasPendingScroll) {
                    track.hasPendingScroll = false;
                    track.committedLogicalScrollYQ4 = scrollYQ4;
                    backend.ackScroll(nodeId, originScrollGen, nextSeq, scrollYQ4);
                }
            }
        } else if (status < 0 && reconciler.getCommittedViewEpoch() == originViewEpoch
                && scrollTracks.get(nodeId) == track) {
            /* Retain pendingLogicalScroll across aborts while restoring widget to last committed scroll offset. */
            backend.restoreCommittedScroll(nodeId, track.committedLogicalScrollYQ4);
        }
        return status;
    }

    public int sendScroll(long nodeId, long scrollYQ4, int viewportHQ4, int velocityQ4) {
        checkOwnerAndOpen();
        AlienViewReconciler.ShadowNode node = reconciler.getCommittedNode(nodeId);
        ScrollTrack track = scrollTracks.get(nodeId);
        Long h = (node != null) ? node.bindings.get(AmProtocol.EV_SCROLL) : null;
        long inc = (track != null) ? track.bindIncarnation : backend.getScrollBindIncarnation(nodeId);
        return sendScroll(nodeId, (h != null) ? h : 0L, scrollYQ4, viewportHQ4, velocityQ4,
            reconciler.getCommittedViewEpoch(), (node != null) ? node.scrollGen : 0L, inc);
    }

    public int sendPinch(long nodeId, long handlerId, int scaleQ8, int focalXQ4, int focalYQ4,
                         int phase, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_PINCH, nodeId, handlerId, originViewEpoch, scaleQ8, focalXQ4, focalYQ4, phase,
            0L, null);
    }

    public int sendPan(long nodeId, long handlerId, int dxQ4, int dyQ4,
                       short vxPtS, short vyPtS, int phase, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_PAN, nodeId, handlerId, originViewEpoch, dxQ4, dyQ4, vxPtS, vyPtS, phase, null);
    }

    public int sendDoubleTap(long nodeId, long handlerId, int xQ4, int yQ4, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_DOUBLE_TAP, nodeId, handlerId, originViewEpoch, xQ4, yQ4, 0L, 0L, 0L, null);
    }

    public int sendLifecycle(int lifecycleKind, long timestampMs) {
        return sendEvent(AmProtocol.EV_LIFECYCLE, 0L, 0L, activeCodeEpoch, lifecycleKind, timestampMs, 0L, 0L, 0L,
            null);
    }

    public int sendNativeEvent(long nodeId, long handlerId, int eventCode, int arg1U, int arg2,
                               String payload, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_NATIVE_EVENT, nodeId, handlerId, originViewEpoch, eventCode, arg1U, arg2, 0L,
            0L, (payload != null) ? payload : "");
    }

    public int sendEffectResult(long effectId, int status, long originCodeEpoch, String detail) {
        return sendEvent(AmProtocol.EV_EFFECT_RESULT, 0L, 0L, originCodeEpoch, effectId, status, 0L, 0L, 0L,
            (detail != null) ? detail : "");
    }

    public int sendTextChange(long nodeId, long handlerId, String newText, long originViewEpoch) {
        checkOwnerAndOpen();
        String textStr = (newText != null) ? newText : "";
        long nextRev = (getMaxTextRev(nodeId) + 2L) & ~1L;
        int g = admit(AmProtocol.EV_TEXT_CHANGE, nodeId, handlerId, originViewEpoch, nextRev, 0L, 0L, 0L, 0L, textStr);
        if (g == 1) { /* text rev rollover: request a reset turn and report the edit stale */
            int rLen = AmProtocol.encodeEmptyAmevInto(scratchAmev, reconciler.getCommittedViewEpoch(),
                reconciler.getCommittedFrameSeq(), AmProtocol.AM_EV_FLAG_REQUEST_RESET);
            int rrc = runTurnAtScaleSlice(scratchAmev, rLen, committedScaleQ4, hostMeasureEnvGen);
            if (rrc != AmProtocol.AM_OK) { restoreWidgetText(nodeId); return rrc; }
            return AmProtocol.AM_ERR_STALE_EVENT;
        }
        if (g == AmProtocol.AM_ERR_STALE_EVENT || g == AmProtocol.AM_ERR_INVALID) restoreWidgetText(nodeId);
        if (g != AmProtocol.AM_OK) return g;
        int status = dispatchAdmitted(AmProtocol.EV_TEXT_CHANGE, textStr);
        if (closed) return status;
        if (status == AmProtocol.AM_OK) {
            AlienViewReconciler.ShadowNode committed = reconciler.getCommittedNode(nodeId);
            if (reconciler.getCommittedViewEpoch() == originViewEpoch
                    && committed != null && committed.kind == AmProtocol.VIEW_TEXT_FIELD) {
                textMaxRevByNode.put(nodeId, Math.max(getMaxTextRev(nodeId), nextRev));
                if (committed.textRev <= nextRev) {
                    committedTextByNode.put(nodeId, textStr);
                    committed.text = textStr;
                    committed.textRev = nextRev;
                    backend.ackTextCommit(nodeId, textStr, nextRev);
                }
            }
        } else if (status < 0) {
            restoreWidgetText(nodeId);
        }
        return status;
    }

    public int sendTextSubmit(long nodeId, long handlerId, String text, long originViewEpoch) {
        int g = admit(AmProtocol.EV_TEXT_SUBMIT, nodeId, handlerId, originViewEpoch, 0L, 0L, 0L, 0L, 0L, null);
        if (g == AmProtocol.AM_ERR_STALE_EVENT) restoreWidgetText(nodeId);
        if (g != AmProtocol.AM_OK) return g;
        long tcHandler = ev[7]; /* the TEXT_CHANGE binding admit gathered for the submit */
        boolean hasTextChange = (tcHandler != 0L);
        if (hasTextChange) {
            int rc = sendTextChange(nodeId, tcHandler, text, originViewEpoch);
            if (rc != AmProtocol.AM_OK || closed) return rc;
        }
        if (handlerId != 0L) {
            int rc = sendTap(nodeId, handlerId, originViewEpoch);
            if (rc < 0 && !hasTextChange) restoreWidgetText(nodeId);
            return rc;
        }
        return AmProtocol.AM_OK;
    }

    public int sendToggle(long nodeId, long handlerId, boolean checked, long originViewEpoch) {
        int g = admit(AmProtocol.EV_TOGGLE, nodeId, handlerId, originViewEpoch, checked ? 1L : 0L, 0L, 0L, 0L, 0L,
            null);
        if (g == AmProtocol.AM_ERR_STALE_EVENT) restoreWidgetToggle(nodeId);
        if (g != AmProtocol.AM_OK) return g;
        int status = dispatchAdmitted(AmProtocol.EV_TOGGLE, null);
        if (closed) return status;
        if (status < 0) {
            restoreWidgetToggle(nodeId);
        } else if (status == AmProtocol.AM_OK && reconciler.getCommittedViewEpoch() == originViewEpoch) {
            AlienViewReconciler.ShadowNode committed = reconciler.getCommittedNode(nodeId);
            if (committed != null && committed.kind == AmProtocol.VIEW_TOGGLE && committed.checked != checked) {
                restoreWidgetToggle(nodeId);
            }
        }
        return status;
    }

    public int sendDismissModal(long nodeId, long handlerId, int resultingDepth, long originViewEpoch) {
        return sendEvent(AmProtocol.EV_DISMISS_MODAL, nodeId, handlerId, originViewEpoch, resultingDepth, 0L, 0L, 0L,
            0L, null);
    }

    public byte[] readEffectsRaw()                  { checkOwnerAndOpen(); return AlienJniBridge.nativeReadEffects(handle); }
    public AmProtocol.AmEffectPacket readEffects()  { return AmProtocol.decodeAmef(readEffectsRaw()); }
    public int ackEffects()                         { checkOwnerAndOpen(); return AlienJniBridge.nativeAckEffects(handle); }

    public int emitRecoveryReset() {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        turnInProgress = true;
        try { return recoverFromSnapshotInternal(); } finally { finishTurnCleanup(); }
    }

    public int runTurn(byte[] amev) {
        return runTurnAtScaleSlice(amev, (amev != null) ? amev.length : 0, committedScaleQ4, hostMeasureEnvGen);
    }

    private int runTurnAtScaleSlice(byte[] amev, int amevLen, int targetScaleQ4, long expectedMeasureEnvGen) {
        checkOwnerAndOpen();
        if (turnInProgress) return AmProtocol.AM_ERR_BUSY;
        turnInProgress = true;
        try {
            byte[] overflow = AlienJniBridge.nativeStepInto(
                handle, amev, amevLen, scratchMeta, scratchReceipts, scratchPayload);
            return finishTransactionScratch(adoptPayloadBuffer(overflow),
                (int) scratchMeta[AlienJniBridge.META_PAYLOAD_LEN], targetScaleQ4, expectedMeasureEnvGen);
        } finally {
            finishTurnCleanup();
        }
    }

    private byte[] adoptPayloadBuffer(byte[] overflow) {
        if (overflow == null) return scratchPayload;
        if (overflow.length > scratchPayload.length && overflow.length <= AmProtocol.AM_PATCH_BUF_BYTES) {
            scratchPayload = overflow;
        }
        return overflow;
    }

    private byte[] drainMeasureRounds(byte[] payloadBuf, int payloadLen, long expectedMeasureEnvGen) {
        int rounds = 0;
        /* Every MEASURE_PENDING round must validate measureEnvGen before replying to AMMQ. */
        while ((int) scratchMeta[AlienJniBridge.META_STATUS] == AmProtocol.AM_STATUS_MEASURE_PENDING) {
            long pendingToken = scratchMeta[AlienJniBridge.META_TOKEN];
            long measureEnvGen = scratchMeta[AlienJniBridge.META_MEASURE_ENV_GEN];
            int round = (int) scratchMeta[AlienJniBridge.META_ROUND];
            /* Validate measureEnvGen BEFORE replying to AMMQ. */
            if (measureEnvGen != expectedMeasureEnvGen || hostMeasureEnvGen > expectedMeasureEnvGen) {
                AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
                scratchMeta[AlienJniBridge.META_STATUS] = AmProtocol.AM_ERR_MEASURE_ENV;
                return null;
            }
            if (++rounds > 16) {
                AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
                scratchMeta[AlienJniBridge.META_STATUS] = AmProtocol.AM_ERR_INVALID;
                return null;
            }
            int ammrLen;
            try {
                ammrLen = fulfillMeasuresScratch(payloadBuf, payloadLen, pendingToken, round, expectedMeasureEnvGen);
            } catch (MeasureEnvMismatchException e) {
                AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
                scratchMeta[AlienJniBridge.META_STATUS] = AmProtocol.AM_ERR_MEASURE_ENV;
                return null;
            } catch (RuntimeException | Error e) {
                AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
                throw e;
            }
            if (closeRequested || hostMeasureEnvGen > expectedMeasureEnvGen) {
                AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
                scratchMeta[AlienJniBridge.META_STATUS] = closeRequested ? AmProtocol.AM_OK : AmProtocol.AM_ERR_MEASURE_ENV;
                return null;
            }
            byte[] overflow;
            try {
                overflow = AlienJniBridge.nativeProvideMeasuresInto(
                    handle, pendingToken, scratchAmmr, ammrLen, scratchMeta, scratchReceipts, scratchPayload);
            } catch (RuntimeException | Error e) {
                AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
                throw e;
            }
            if ((int) scratchMeta[AlienJniBridge.META_STATUS] < 0) {
                AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
                return null;
            }
            payloadBuf = adoptPayloadBuffer(overflow);
            payloadLen = (int) scratchMeta[AlienJniBridge.META_PAYLOAD_LEN];
        }
        return payloadBuf;
    }

    private int applyAndCommitPass2(AlienViewReconciler.ValidatedPatch validated, long pendingToken) {
        pass2Failure = null;
        int guard = AlienJniBridge.nativeSetApplyInProgress(handle, true);
        if (guard != AmProtocol.AM_OK) {
            AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
            return guard;
        }
        applyInProgress = true;
        boolean applyFinishedInCommit = false;
        int commitRes = AmProtocol.AM_OK;
        try {
            reconciler.applyValidated(validated, backend);
            applyInProgress = false;
            applyFinishedInCommit = true;
            commitRes = AlienJniBridge.nativeFinishApplyAndCommit(handle, pendingToken);
        } catch (RuntimeException | Error e) {
            pass2Failure = e;
            discardFailedApply(pendingToken, e);
        } finally {
            applyInProgress = false;
            if (!applyFinishedInCommit) AlienJniBridge.nativeSetApplyInProgress(handle, false);
        }
        return commitRes;
    }

    private int finishTransactionScratch(byte[] payloadBuf, int payloadLen,
                                         int targetScaleQ4, long expectedMeasureEnvGen) {
        payloadBuf = drainMeasureRounds(payloadBuf, payloadLen, expectedMeasureEnvGen);
        int status = (int) scratchMeta[AlienJniBridge.META_STATUS];
        if (status != AmProtocol.AM_STATUS_PATCH_PENDING) return status;

        payloadLen = (int) scratchMeta[AlienJniBridge.META_PAYLOAD_LEN];
        long pendingToken = scratchMeta[AlienJniBridge.META_TOKEN];
        long codeEpoch = scratchMeta[AlienJniBridge.META_CODE_EPOCH];
        long measureEnvGen = scratchMeta[AlienJniBridge.META_MEASURE_ENV_GEN];
        if (measureEnvGen != expectedMeasureEnvGen || hostMeasureEnvGen > expectedMeasureEnvGen) {
            AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
            return AmProtocol.AM_ERR_MEASURE_ENV;
        }
        AlienViewReconciler.ValidatedPatch validated;
        try {
            validated = reconciler.validatePatch(payloadBuf, payloadLen, targetScaleQ4);
        } catch (RuntimeException | Error e) {
            AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
            throw e;
        }
        int commitRes = applyAndCommitPass2(validated, pendingToken);
        Throwable failure = pass2Failure;
        pass2Failure = null;
        if (failure != null) {
            if (failure instanceof Error) throw (Error) failure;
            lastApplyError = (RuntimeException) failure;
            if (!closeRequested && autoRecoverOnApplyFailure && recoverFromSnapshotInternal() == AmProtocol.AM_OK) {
                recoveryCount++;
                return AmProtocol.AM_ERR_DISPATCH_FAILED;
            }
            throw (RuntimeException) failure;
        }
        if (closeRequested) return AmProtocol.AM_OK;
        if (commitRes < 0) {
            cleanupFailedDirectApply(null);
            if (!closeRequested && autoRecoverOnApplyFailure && recoverFromSnapshotInternal() == AmProtocol.AM_OK) {
                recoveryCount++;
            }
            return commitRes;
        }
        long prevCodeEpoch = activeCodeEpoch;
        activeCodeEpoch = codeEpoch;
        if (codeEpoch > 0L) {
            if (!deepLinkQueue.isMounted() && reconciler.getCommittedViewEpoch() > 0L) {
                deepLinkQueue.markFirstMountCommitted(codeEpoch);
            } else if (codeEpoch > prevCodeEpoch) {
                deepLinkQueue.onCodeEpochAdvanced(codeEpoch);
                insetsTracker.clearFaultedEnv();
            }
        }
        committedMeasureEnvGen = measureEnvGen;
        syncCommittedStateAfterCommitScratch(validated);
        backend.onCommitPublished(activeCodeEpoch, reconciler.getCommittedViewEpoch(), reconciler.getCommittedFrameSeq());
        return (commitRes > 0) ? deliverEffectsIfPending() : AmProtocol.AM_OK;
    }

    private int deliverEffectsIfPending() {
        scratchEffectLen[0] = 0;
        byte[] effOverflow = AlienJniBridge.nativeReadEffectsInto(handle, scratchPayload, scratchEffectLen);
        int effLen = scratchEffectLen[0];
        byte[] effBuf = adoptPayloadBuffer(effOverflow);
        if (effLen > 0) {
            AmProtocol.AmEffectPacket pkt = AmProtocol.decodeAmef(effBuf, effLen);
            lastEffects = pkt;
            if (effectHandler != null) effectHandler.onEffects(pkt);
            if (!closeRequested && autoAckEffects) {
                int ackRc = AlienJniBridge.nativeAckEffects(handle);
                if (ackRc != AmProtocol.AM_OK) return ackRc;
            }
        }
        return AmProtocol.AM_OK;
    }

    private void discardFailedApply(long pendingToken, Throwable failure) {
        try {
            try {
                backend.onCandidateAborted();
            } catch (RuntimeException | Error cleanup) {
                if (failure != null && cleanup != failure) failure.addSuppressed(cleanup);
            }
            try {
                backend.clearAll();
            } catch (RuntimeException | Error cleanup) {
                if (failure != null && cleanup != failure) failure.addSuppressed(cleanup);
            }
        } finally {
            AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_HOST_RESET);
            reconciler.resetShadow();
            clearTrackingTables();
        }
    }

    private int recoverFromSnapshotInternal() {
        byte[] payload = AlienJniBridge.nativeEmitRecoveryReset(handle, scratchMeta, scratchReceipts);
        int status = (int) scratchMeta[AlienJniBridge.META_STATUS];
        long pendingToken = scratchMeta[AlienJniBridge.META_TOKEN];
        long measureEnvGen = scratchMeta[AlienJniBridge.META_MEASURE_ENV_GEN];
        if (status != AmProtocol.AM_STATUS_PATCH_PENDING) return status;
        if (measureEnvGen != hostMeasureEnvGen) {
            AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
            return AmProtocol.AM_ERR_MEASURE_ENV;
        }
        AlienViewReconciler.ValidatedPatch validated;
        try {
            validated = reconciler.validatePatch(payload, (payload != null) ? payload.length : 0, committedScaleQ4);
        } catch (RuntimeException | Error e) {
            AlienJniBridge.nativeAbort(handle, pendingToken, AmProtocol.AM_ABORT_VALIDATION);
            if (e instanceof AlienViewReconciler.PatchValidationException) return AmProtocol.AM_ERR_INVALID;
            throw e;
        }
        int commitRc = applyAndCommitPass2(validated, pendingToken);
        Throwable failure = pass2Failure;
        pass2Failure = null;
        if (failure != null) {
            if (failure instanceof Error) throw (Error) failure;
            return AmProtocol.AM_ERR_DISPATCH_FAILED;
        }
        if (closeRequested) return AmProtocol.AM_OK;
        if (commitRc >= 0) {
            committedMeasureEnvGen = measureEnvGen;
            syncCommittedStateAfterCommitScratch(validated);
            backend.onCommitPublished(activeCodeEpoch, reconciler.getCommittedViewEpoch(), reconciler.getCommittedFrameSeq());
            return AmProtocol.AM_OK;
        }
        backend.onCandidateAborted();
        return commitRc;
    }

    private ScrollTrack getOrCreateTrack(long id) {
        ScrollTrack t = scrollTracks.get(id);
        if (t == null) { t = new ScrollTrack(); scrollTracks.put(id, t); }
        return t;
    }

    private void syncCommittedStateAfterCommitScratch(AlienViewReconciler.ValidatedPatch validated) {
        boolean isFullReset = validated.header.isFullReset();
        if (isFullReset) {
            clearTrackingTables();
        } else if (validated.destroyedIds != null && !validated.destroyedIds.isEmpty()) {
            for (int i = 0, cap = validated.destroyedIds.capacity(); i < cap; i++) {
                if (!validated.destroyedIds.isSlotOccupied(i)) continue;
                long deadId = validated.destroyedIds.keyAt(i);
                if (reconciler.getCommittedNode(deadId) == null) {
                    scrollTracks.remove(deadId);
                    textMaxRevByNode.remove(deadId);
                    committedTextByNode.remove(deadId);
                    committedCheckedByNode.remove(deadId);
                }
            }
        }
        AmProtocol.LongSet lazyIds = reconciler.getCommittedLazyListIds();
        for (int i = 0, cap = lazyIds.capacity(); !lazyIds.isEmpty() && i < cap; i++) {
            if (!lazyIds.isSlotOccupied(i)) continue;
            long id = lazyIds.keyAt(i);
            AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(id);
            if (n == null) continue;
            ScrollTrack t = getOrCreateTrack(id);
            t.listId = n.listId;
            t.bindIncarnation = backend.getScrollBindIncarnation(id);
            if (t.scrollGen != n.scrollGen) {
                t.scrollGen = n.scrollGen;
                t.lastSampleSeq = 0L;
                t.hasPendingScroll = false;
            }
            t.jumpSeq = n.jumpSeq;
            if (isFullReset || (validated.listWindowUpdated != null && validated.listWindowUpdated.contains(id))) {
                t.committedLogicalScrollYQ4 = n.restoreScrollYQ4;
                n.committedScrollYQ4 = n.restoreScrollYQ4;
            }
        }
        AmProtocol.LongSet scrollIds = reconciler.getCommittedScrollViewIds();
        for (int i = 0, cap = scrollIds.capacity(); !scrollIds.isEmpty() && i < cap; i++) {
            if (!scrollIds.isSlotOccupied(i)) continue;
            long id = scrollIds.keyAt(i);
            AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(id);
            if (n == null) continue;
            ScrollTrack t = getOrCreateTrack(id);
            t.listId = n.listId;
            t.bindIncarnation = backend.getScrollBindIncarnation(id);
            t.committedLogicalScrollYQ4 = n.committedScrollYQ4;
        }
        AmProtocol.LongSet tfIds = reconciler.getCommittedTextFieldIds();
        for (int i = 0, cap = tfIds.capacity(); !tfIds.isEmpty() && i < cap; i++) {
            if (!tfIds.isSlotOccupied(i)) continue;
            long id = tfIds.keyAt(i);
            AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(id);
            if (n != null && (!textMaxRevByNode.containsKey(id) || n.textRev >= textMaxRevByNode.getOrDefault(id, 0L))) {
                textMaxRevByNode.put(id, n.textRev);
                committedTextByNode.put(id, n.text);
            }
        }
        AmProtocol.LongSet tgIds = reconciler.getCommittedToggleIds();
        for (int i = 0, cap = tgIds.capacity(); !tgIds.isEmpty() && i < cap; i++) {
            if (!tgIds.isSlotOccupied(i)) continue;
            long id = tgIds.keyAt(i);
            AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(id);
            if (n != null) committedCheckedByNode.put(id, n.checked ? Boolean.TRUE : Boolean.FALSE);
        }
        consumeCoreReceipts(validated);
    }

    private void consumeCoreReceipts(AlienViewReconciler.ValidatedPatch validated) {
        int consumedCount = (int) scratchMeta[AlienJniBridge.META_CONSUMED_COUNT];
        int textRevCount = (int) scratchMeta[AlienJniBridge.META_TEXT_REV_COUNT];
        int scrollAckCount = (int) scratchMeta[AlienJniBridge.META_SCROLL_ACK_COUNT];
        int pos = Math.max(0, consumedCount) * 2;
        for (int i = 0; i < textRevCount && pos + 1 < scratchReceipts.length; i++) {
            long fieldId = scratchReceipts[pos] & 0xFFFFFFFFL;
            long rev = scratchReceipts[pos + 1] & 0xFFFFFFFFL;
            pos += 2;
            long nodeId = reconciler.findTextFieldNodeByFieldId(fieldId);
            if (nodeId != 0L && rev > getMaxTextRev(nodeId)) textMaxRevByNode.put(nodeId, rev);
        }
        for (int i = 0; i < scrollAckCount && pos + 2 < scratchReceipts.length; i++) {
            long listId = scratchReceipts[pos] & 0xFFFFFFFFL;
            long originScrollGen = scratchReceipts[pos + 1] & 0xFFFFFFFFL;
            long sampleSeq = scratchReceipts[pos + 2] & 0xFFFFFFFFL;
            pos += 3;
            long nodeId = reconciler.findLazyListNodeByListId(listId);
            ScrollTrack t = (nodeId != 0L) ? scrollTracks.get(nodeId) : null;
            if (t != null && t.listId == listId && t.scrollGen == originScrollGen
                    && t.hasPendingScroll && sampleSeq >= t.pendingSampleSeq) {
                t.hasPendingScroll = false;
                AlienViewReconciler.ShadowNode sn = reconciler.getCommittedNode(nodeId);
                long committedY = t.pendingLogicalScrollYQ4;
                if (sn != null) {
                    committedY = (validated.listWindowUpdated != null && validated.listWindowUpdated.contains(sn.id))
                        ? sn.restoreScrollYQ4
                        : AmProtocol.clampLong(committedY, 0L, Math.max(0L, sn.contentHQ4 - sn.hQ4));
                    sn.committedScrollYQ4 = committedY;
                }
                t.committedLogicalScrollYQ4 = committedY;
                backend.ackScroll(nodeId, originScrollGen, sampleSeq, committedY);
            }
        }
    }

    private void restoreWidgetText(long nodeId) {
        backend.restoreCommittedText(nodeId, getCommittedText(nodeId));
    }

    private void restoreWidgetToggle(long nodeId) {
        Boolean committed = committedCheckedByNode.get(nodeId);
        if (committed != null) { backend.restoreCommittedToggle(nodeId, committed.booleanValue()); return; }
        AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(nodeId);
        if (n != null) backend.restoreCommittedToggle(nodeId, n.checked);
        else backend.restoreCommittedToggle(nodeId);
    }

    private long getMaxTextRev(long nodeId) {
        if (textMaxRevByNode.containsKey(nodeId)) return textMaxRevByNode.getOrDefault(nodeId, 0L);
        AlienViewReconciler.ShadowNode n = reconciler.getCommittedNode(nodeId);
        return (n != null) ? n.textRev : 0L;
    }

    private static final class MeasureEnvMismatchException extends RuntimeException {
        private static final long serialVersionUID = 1L;
        MeasureEnvMismatchException(String msg) { super(msg); }
    }

    private int fulfillMeasuresScratch(byte[] ammq, int ammqLen, long expectedToken, int expectedRound,
                                       long expectedMeasureEnvGen) {
        if (ammq == null || ammqLen < AmProtocol.AM_AMMQ_HDR_SIZE || ammqLen > ammq.length) {
            throw new IllegalArgumentException("Truncated AMMQ header");
        }
        /* am_and_s_ammq validates the whole AMMQ (header, token/round, env gen, records, UTF-8, trailing bytes),
         * writes the AMMR header + req ids, and unpacks each record into 3 words of scratchMeasureRecs. */
        int n = AlienJniBridge.leafCall(AlienJniBridge.LEAF_AMMQ, ammq, ammqLen, scratchAmmr, scratchMeasureRecs,
            expectedToken, expectedRound, expectedMeasureEnvGen, hostMeasureEnvGen);
        if (n == -5) {
            throw new MeasureEnvMismatchException("AMMQ measureEnvGen mismatch (want " + expectedMeasureEnvGen + ")");
        }
        if (n < 0) throw new IllegalArgumentException("Malformed AMMQ payload (reason " + (-n) + ")");
        for (int i = 0; i < n; i++) {
            long a = scratchMeasureRecs[3 * i], b = scratchMeasureRecs[3 * i + 1], c = scratchMeasureRecs[3 * i + 2];
            int textOff = (int) (a >>> 32), textLen = (int) (b >>> 48);
            AlienViewBackend.MeasuredSize sz = backend.measureText((int) (b & 0xFFFF), (int) ((b >>> 16) & 0xFFFF),
                (int) c, (int) (c >>> 32), (int) ((b >>> 32) & 0xFFFF),
                new String(ammq, textOff, textLen, StandardCharsets.UTF_8));
            AmProtocol.wrI32(scratchAmmr, AmProtocol.AM_AMMR_HDR_SIZE + 12 * i + 4, Math.max(0, sz.wQ4));
            AmProtocol.wrI32(scratchAmmr, AmProtocol.AM_AMMR_HDR_SIZE + 12 * i + 8, Math.max(0, sz.hQ4));
        }
        return AmProtocol.AM_AMMR_HDR_SIZE + 12 * n;
    }

    public static byte[] encodeSingleEvent(long viewEpoch, long lastFrameSeq, int flags,
                                           int kind, long targetNodeId, long handlerId,
                                           long timestampMs, long arg0,
                                           int arg1, int arg2, int arg3, int arg4, long auxSeq) {
        return AmProtocol.encodeSingleEvent(viewEpoch, lastFrameSeq, flags, kind, targetNodeId,
            handlerId, timestampMs, arg0, arg1, arg2, arg3, arg4, auxSeq, null);
    }

    private void finishTurnCleanup() {
        turnInProgress = false;
        if (closeRequested && !closed) closeNow();
    }

    private void closeNow() {
        closed = true;
        deepLinkQueue.tearDown();
        AlienJniBridge.nativeDestroy(handle);
        handle = 0L;
        effectHandler = null;
        lastEffects = null;
        lastApplyError = null;
        try {
            clearBackendListeners();
        } finally {
            reconciler.resetShadow();
            clearTrackingTables();
            backend.clearAll();
        }
    }

    @Override
    public void close() {
        if (closed) return;
        checkOwner();
        /* Defer host teardown while a turn is active; notify nativeDestroy during applyInProgress for deferred slot cleanup. */
        if (turnInProgress) {
            closeRequested = true;
            if (applyInProgress) AlienJniBridge.nativeDestroy(handle);
            return;
        }
        closeNow();
    }

    public long startSpringAnimation(int nodeId, int propKind, int valueFormat, double pos, double vel,
                                     double target, double stiffness, double damping) {
        checkOwnerAndOpen();
        return AlienJniBridge.nativeAnimStartSpring(handle, nodeId, propKind, valueFormat, pos, vel, target, stiffness, damping);
    }

    public boolean retargetSpringAnimation(long animHandle, double newTarget) {
        checkOwnerAndOpen();
        return AlienJniBridge.nativeAnimRetargetSpring(handle, animHandle, newTarget);
    }

    public boolean cancelPhysicsAnimation(long animHandle) {
        checkOwnerAndOpen();
        return AlienJniBridge.nativeAnimCancel(handle, animHandle);
    }

    public int activePhysicsAnimations() {
        checkOwnerAndOpen();
        return AlienJniBridge.nativeAnimActiveCount(handle);
    }

    public int tickPhysics(int dtUs, PhysicsFrameListener listener) {
        checkOwnerAndOpen();
        if (animTickInProgress) throw new IllegalStateException("Re-entrant tickPhysics is not permitted");
        animTickInProgress = true;
        try {
            int n = Math.max(0, Math.min(AlienJniBridge.nativeAnimTick(handle, dtUs, animTickScratch), animTickScratch.length / 4));
            if (listener != null) {
                for (int i = 0; i < n; i++) {
                    int base = i * 4, flags = animTickScratch[base + 2];
                    listener.onPhysicsValue(animTickScratch[base], animTickScratch[base + 1],
                        flags & 0xFF, ((flags >>> 8) & 1) != 0, animTickScratch[base + 3]);
                }
            }
            return n;
        } finally {
            animTickInProgress = false;
        }
    }

    public static int computeSheetAnchor(int detent, int viewport, int keyboard, int peek, int top) {
        return AlienJniBridge.nativeSheetAnchor(detent, viewport, keyboard, peek, top);
    }

    /* Fail-closed cleanup: original apply Error > cleanup Error > cleanup RuntimeException. */
    private void cleanupFailedDirectApply(Throwable cause) {
        Throwable e1 = null, e2 = null;
        try {
            try { backend.onCandidateAborted(); } catch (RuntimeException | Error t1) { e1 = t1; }
            try { backend.clearAll(); }           catch (RuntimeException | Error t2) { e2 = t2; }
            Throwable primary = (cause instanceof Error) ? cause
                : (e1 instanceof Error) ? e1 : (e2 instanceof Error) ? e2 : (e1 != null) ? e1 : e2;
            if (primary != null) {
                if (cause != null && cause != primary) primary.addSuppressed(cause);
                if (e1 != null && e1 != primary) primary.addSuppressed(e1);
                if (e2 != null && e2 != primary) primary.addSuppressed(e2);
                if (primary instanceof Error) throw (Error) primary;
                throw (RuntimeException) primary;
            }
        } finally {
            reconciler.resetShadow();
            clearTrackingTables();
        }
    }

    private int applyDirectBuffer(byte[] bp, long[] epochSeq, boolean ambs) {
        AlienViewReconciler.ValidatedPatch validated;
        try {
            validated = reconciler.validatePatch(bp, bp.length, committedScaleQ4);
        } catch (RuntimeException e) {
            if (ambs) AlienJniBridge.nativeAmbsAbortInflight(handle);
            return AmProtocol.AM_ERR_INVALID;
        }
        turnInProgress = true;
        applyInProgress = true;
        try {
            try {
                reconciler.applyValidated(validated, backend);
            } catch (RuntimeException | Error e) {
                if (e instanceof RuntimeException) lastApplyError = (RuntimeException) e;
                applyInProgress = false;
                if (ambs) AlienJniBridge.nativeAmbsAbortInflight(handle);
                cleanupFailedDirectApply(e);
                return AmProtocol.AM_ERR_INVALID;
            }
            applyInProgress = false;
            if (closeRequested) return AmProtocol.AM_OK;
            int commitRc = ambs
                ? AlienJniBridge.nativeAmbsCommitCompleted(handle, epochSeq[0], epochSeq[1])
                : AlienJniBridge.nativeAmbsCommitDirect(handle, epochSeq[0], epochSeq[1]);
            if (commitRc < 0) {
                if (ambs) AlienJniBridge.nativeAmbsAbortInflight(handle);
                cleanupFailedDirectApply(null);
            }
            return commitRc;
        } finally {
            applyInProgress = false;
            finishTurnCleanup();
        }
    }

    public int applyDirectAmbpGated(byte[] ambp) {
        checkOwnerAndOpen();
        if (turnInProgress || applyInProgress) return AmProtocol.AM_ERR_BUSY;
        if (ambp == null || ambp.length < AmProtocol.AM_AMBP_HDR_SIZE) return AmProtocol.AM_ERR_INVALID;
        long[] epochSeq = new long[2];
        int rc = AlienJniBridge.nativeAmbsAdmitDirect(handle, ambp, epochSeq);
        return (rc != AmProtocol.AM_OK) ? rc : applyDirectBuffer(ambp, epochSeq, false);
    }

    public int applyAmbsChunk(byte[] chunk) {
        checkOwnerAndOpen();
        if (turnInProgress || applyInProgress) return AmProtocol.AM_ERR_BUSY;
        if (chunk == null || chunk.length == 0) return AmProtocol.AM_ERR_INVALID;
        long[] epochSeq = new long[2];
        int rc = AlienJniBridge.nativeAmbsFeedChunk(handle, chunk, epochSeq);
        if (rc != AmProtocol.AM_OK) return rc;
        byte[] bp = AlienJniBridge.nativeAmbsTakeCompleted(handle);
        if (bp == null) {
            AlienJniBridge.nativeAmbsAbortInflight(handle);
            return AmProtocol.AM_ERR_INVALID;
        }
        return applyDirectBuffer(bp, epochSeq, true);
    }

    public int varlistInit(int count, int defaultHeightQ4) {
        checkOwnerAndOpen();
        return AlienJniBridge.nativeVarListInit(handle, count, defaultHeightQ4);
    }

    public int varlistSetHeightAnchored(int itemIdx, int newHeightQ4, int anchorIdx,
                                        long oldScrollQ4, long viewportHQ4, long[] outDeltaScroll) {
        checkOwnerAndOpen();
        return AlienJniBridge.nativeVarListSetHeightAnchored(handle, itemIdx, newHeightQ4, anchorIdx, oldScrollQ4, viewportHQ4, outDeltaScroll);
    }

    public int varlistWindow(long scrollYQ4, long viewportHQ4, int overscan, long[] outWindow) {
        checkOwnerAndOpen();
        return AlienJniBridge.nativeVarListWindow(handle, scrollYQ4, viewportHQ4, overscan, outWindow);
    }

    public static int stickyHeader(long[] ids, long[] tops, long[] heights, long scrollYQ4, long[] outPinned) {
        return AlienJniBridge.nativeStickyHeader(ids, tops, heights, scrollYQ4, outPinned);
    }
    public static long pullStep(long state, int ev, long dragQ4) {
        return AlienJniBridge.nativePullStep(state, ev, dragQ4);
    }
    public static long sheetStep(long state, int ev, long yQ4, long velQ4, long vpHQ4, long kbQ4,
                                 long peekQ4, long topQ4, boolean dismiss) {
        return AlienJniBridge.nativeSheetStep(state, ev, yQ4, velQ4, vpHQ4, kbQ4, peekQ4, topQ4, dismiss);
    }
    public static long swipeStep(long state, int ev, long travelQ4, long rowWQ4, long actionWQ4) {
        return AlienJniBridge.nativeSwipeStep(state, ev, travelQ4, rowWQ4, actionWQ4);
    }

    private void checkOwner() {
        if (Thread.currentThread() != ownerThread) {
            throw new IllegalStateException("AlienTouchHost must be accessed on its owner UI thread");
        }
    }

    private void checkOwnerAndOpen() {
        checkOwner();
        if (closed || handle == 0L) throw new IllegalStateException("AlienTouchHost is closed");
    }
}
