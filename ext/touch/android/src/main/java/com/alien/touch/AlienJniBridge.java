package com.alien.touch;

/** Low-level JNI binding to ext/touch/android/am_jni_bridge.c + am_android_leaf_jni.c (libalien_touch_jni.so, or
 * libalientouch.so in an exported AAR). */
public final class AlienJniBridge {
    public static final int META_STATUS           = 0;
    public static final int META_TOKEN            = 1;
    public static final int META_CODE_EPOCH       = 2;
    public static final int META_MEASURE_ENV_GEN  = 3;
    public static final int META_ROUND            = 4;
    public static final int META_VIEW_EPOCH       = 5;
    public static final int META_CONSUMED_COUNT   = 6;
    public static final int META_TEXT_REV_COUNT   = 7;
    public static final int META_SCROLL_ACK_COUNT = 8;
    public static final int META_LEN              = 9;
    public static final int META_PAYLOAD_LEN      = 9;
    public static final int META_EXT_LEN          = 10;
    public static final int RECEIPTS_BUF_LEN      = 3072;

    public static final int SLAB_TIER_MAX         = 0;
    public static final int SLAB_TIER_COMPACT     = 1;
    public static final int SLAB_TIER_FEED        = 2;
    public static final int SLAB_TIER_WIDGET      = 3;

    private static final AsyncReceipt[] EMPTY_ASYNC = new AsyncReceipt[0];
    private static final TextRevReceipt[] EMPTY_TEXT_REV = new TextRevReceipt[0];
    private static final ScrollAckReceipt[] EMPTY_SCROLL_ACK = new ScrollAckReceipt[0];
    private static volatile boolean loaded;

    private AlienJniBridge() {}

    public static synchronized void loadLibrary() {
        if (!loaded) { System.loadLibrary("alien_touch_jni"); loaded = true; }
    }

    public static synchronized void loadLibraryPath(String absolutePath) {
        if (!loaded) { System.load(absolutePath); loaded = true; }
    }

    /** Bind the leaves on first use: probe a cheap leaf (the DSO may already be bound to this ClassLoader by any
     * load path), else load libalien_touch_jni (SDK / tests), falling back to the exported AAR's libalientouch.
     * A failed load throws, never poisons a class. */
    static void ensureLoaded() { if (!loaded) bindLeaves(); }
    static boolean isLoaded() { return loaded; }

    private static synchronized void bindLeaves() {
        if (loaded) return;
        try {
            nativeLeafScalar(LEAF_PROP_DEFAULT, 0L, 0L, 0L, 0L, 0L, 0L, 0L);
            loaded = true;
            return;
        } catch (UnsatisfiedLinkError ignored) {
            /* Not yet bound in this ClassLoader; fall through to the standard library lookup. */
        }
        try {
            System.loadLibrary("alien_touch_jni");
        } catch (UnsatisfiedLinkError e) {
            try { System.loadLibrary("alientouch"); } catch (UnsatisfiedLinkError e2) { e2.addSuppressed(e); throw e2; }
        }
        loaded = true;
    }

    public static final class AsyncReceipt {
        public final int kind;
        public final long id;
        public AsyncReceipt(int kind, long id) { this.kind = kind; this.id = id; }
    }

    public static final class TextRevReceipt {
        public final long fieldId, rev;
        public TextRevReceipt(long fieldId, long rev) { this.fieldId = fieldId; this.rev = rev; }
    }

    public static final class ScrollAckReceipt {
        public final long listId, originScrollGen, sampleSeq;
        public ScrollAckReceipt(long listId, long originScrollGen, long sampleSeq) {
            this.listId = listId; this.originScrollGen = originScrollGen; this.sampleSeq = sampleSeq;
        }
    }

    public static final class StepResponse {
        public final int status, round;
        public final long pendingToken, codeEpoch, measureEnvGen, viewEpoch;
        public final byte[] payload;
        public final AsyncReceipt[] consumedAsync;
        public final TextRevReceipt[] committedTextRevs;
        public final ScrollAckReceipt[] committedScrollAcks;

        public StepResponse(long[] meta, byte[] payload) { this(meta, payload, null); }

        public StepResponse(long[] meta, byte[] payload, int[] receipts) {
            if (meta == null || meta.length < META_LEN) throw new IllegalArgumentException("Missing step response metadata");
            this.status = (int) meta[META_STATUS];
            this.pendingToken = meta[META_TOKEN];
            this.codeEpoch = meta[META_CODE_EPOCH];
            this.measureEnvGen = meta[META_MEASURE_ENV_GEN];
            this.round = (int) meta[META_ROUND];
            this.viewEpoch = meta[META_VIEW_EPOCH];
            this.payload = payload;

            /* am_and_s_rcpt: snapshot counts once (no TOCTOU), validate [0, 1,024], sum <= 1,024 & buffer length. */
            long c0 = meta[META_CONSUMED_COUNT], c1 = meta[META_TEXT_REV_COUNT], c2 = meta[META_SCROLL_ACK_COUNT];
            long rc = leaf(LEAF_RCPT, c0, c1, c2, (receipts != null) ? receipts.length : -1L, 0L, 0L, 0L);
            if (rc != 0L) throw new IllegalArgumentException((rc == 1L) ? "Invalid receipt count"
                : "Invalid receipt counts or truncated receipt buffer");
            int consumedCount = (int) c0, textRevCount = (int) c1, scrollAckCount = (int) c2;
            this.consumedAsync = (consumedCount > 0) ? new AsyncReceipt[consumedCount] : EMPTY_ASYNC;
            this.committedTextRevs = (textRevCount > 0) ? new TextRevReceipt[textRevCount] : EMPTY_TEXT_REV;
            this.committedScrollAcks = (scrollAckCount > 0) ? new ScrollAckReceipt[scrollAckCount] : EMPTY_SCROLL_ACK;
            if (receipts != null) {
                int pos = 0;
                for (int i = 0; i < consumedCount; i++, pos += 2) {
                    consumedAsync[i] = new AsyncReceipt(receipts[pos], receipts[pos + 1] & 0xFFFFFFFFL);
                }
                for (int i = 0; i < textRevCount; i++, pos += 2) {
                    committedTextRevs[i] = new TextRevReceipt(receipts[pos] & 0xFFFFFFFFL, receipts[pos + 1] & 0xFFFFFFFFL);
                }
                for (int i = 0; i < scrollAckCount; i++, pos += 3) {
                    committedScrollAcks[i] = new ScrollAckReceipt(
                        receipts[pos] & 0xFFFFFFFFL, receipts[pos + 1] & 0xFFFFFFFFL, receipts[pos + 2] & 0xFFFFFFFFL);
                }
            }
        }
    }

    /* Roll back if Java cannot adopt a response that JNI already staged. */
    static StepResponse adoptResponse(long handle, long[] meta, byte[] payload, int[] receipts) {
        try {
            return new StepResponse(meta, payload, receipts);
        } catch (RuntimeException | Error e) {
            if (meta != null && meta.length > META_TOKEN
                    && (meta[META_STATUS] == AmProtocol.AM_STATUS_MEASURE_PENDING
                        || meta[META_STATUS] == AmProtocol.AM_STATUS_PATCH_PENDING)) {
                nativeAbort(handle, meta[META_TOKEN], AmProtocol.AM_ABORT_VALIDATION);
            }
            throw e;
        }
    }

    public static StepResponse step(long handle, byte[] amev) {
        long[] meta = new long[META_LEN]; int[] receipts = new int[RECEIPTS_BUF_LEN];
        return adoptResponse(handle, meta, nativeStep(handle, amev, meta, receipts), receipts);
    }

    public static StepResponse provideMeasures(long handle, long token, byte[] ammr) {
        long[] meta = new long[META_LEN]; int[] receipts = new int[RECEIPTS_BUF_LEN];
        return adoptResponse(handle, meta, nativeProvideMeasures(handle, token, ammr, meta, receipts), receipts);
    }

    public static StepResponse emitRecoveryReset(long handle) {
        long[] meta = new long[META_LEN]; int[] receipts = new int[RECEIPTS_BUF_LEN];
        return adoptResponse(handle, meta, nativeEmitRecoveryReset(handle, meta, receipts), receipts);
    }

    public static StepResponse hotReload(long handle, byte[] ambc, byte[] optViewportAmev) {
        long[] meta = new long[META_LEN]; int[] receipts = new int[RECEIPTS_BUF_LEN];
        return adoptResponse(handle, meta, nativeHotReload(handle, ambc, optViewportAmev, meta, receipts), receipts);
    }

    public static StepResponse hotReloadReplayTape(long handle, byte[] ambc, int flags) {
        long[] meta = new long[META_LEN]; int[] receipts = new int[RECEIPTS_BUF_LEN];
        return adoptResponse(handle, meta, nativeTapeReplayReload(handle, ambc, flags, meta, receipts), receipts);
    }

    public static int startGestureTape(long handle) { return nativeTapeStart(handle); }
    public static int stopGestureTape(long handle)  { return nativeTapeStop(handle); }
    public static int gestureTapeCount(long handle) { return nativeTapeCount(handle); }

    /* Native JNI exports */
    public static native long    nativeCreate(int hostPolicyMask);
    public static native long    nativeCreateWithTier(int hostPolicyMask, int tier);
    public static native long    nativeCreateWithTierProfile(int hostPolicyMask, int tier, int profile);
    public static native int     nativeLoadBytecode(long handle, byte[] ambc);
    public static native int     nativeRegisterAot(long handle, String moduleName);
    public static native int     nativeBindEmbeddedAot(long handle);
    public static native byte[]  nativeHotReload(long handle, byte[] ambc, byte[] optViewportAmev, long[] outMeta, int[] outReceipts);
    public static native byte[]  nativeHotReloadDiff(long handle, byte[] ambc, byte[] optViewportAmev, long[] outMeta, int[] outReceipts);
    public static native byte[]  nativeHotReloadLive(long handle, byte[] ambc, byte[] optViewportAmev, int flags, long[] outMeta, int[] outReceipts);
    public static native byte[]  nativeApplyDeltaAmdp(byte[] baseAmbc, byte[] amdp);
    public static native int     nativeTapeStart(long handle);
    public static native int     nativeTapeStop(long handle);
    public static native int     nativeTapeCount(long handle);
    public static native byte[]  nativeTapeReplayReload(long handle, byte[] ambc, int flags, long[] outMeta, int[] outReceipts);
    public static native byte[]  nativeStep(long handle, byte[] amev, long[] outMeta, int[] outReceipts);
    public static native byte[]  nativeProvideMeasures(long handle, long token, byte[] ammr, long[] outMeta, int[] outReceipts);
    public static native byte[]  nativeEmitRecoveryReset(long handle, long[] outMeta, int[] outReceipts);
    public static native int     nativeCommit(long handle, long token);
    public static native byte[]  nativeReadEffects(long handle);
    public static native byte[]  nativeReadEffectsInto(long handle, byte[] outBuf, int[] outLen);
    public static native int     nativeAckEffects(long handle);
    public static native int     nativeAbort(long handle, long token, int reason);
    public static native int     nativeDestroy(long handle);
    public static native byte[]  nativeStepInto(long handle, byte[] amev, int amevLen, long[] outMeta, int[] outReceipts, byte[] outPayload);
    public static native byte[]  nativeProvideMeasuresInto(long handle, long token, byte[] ammr, int ammrLen, long[] outMeta, int[] outReceipts, byte[] outPayload);
    public static native int     nativeFinishApplyAndCommit(long handle, long token);
    public static native int     nativeSetApplyInProgress(long handle, boolean inProgress);
    public static native long    nativeCommittedViewEpoch(long handle);
    public static native long    nativeCommittedFrameSeq(long handle);
    public static native long    nativeCommittedCodeEpoch(long handle);
    public static native int     nativeCommittedProfile(long handle);
    public static native boolean nativeIsReleaseBuild();
    public static native boolean nativeHasEmbeddedAot();
    public static native long    nativeAnimStartSpring(long handle, int nodeId, int propKind, int valueFormat, double pos, double vel, double target, double stiffness, double damping);
    public static native boolean nativeAnimRetargetSpring(long handle, long animHandle, double newTarget);
    public static native boolean nativeAnimCancel(long handle, long animHandle);
    public static native int     nativeAnimActiveCount(long handle);
    public static native int     nativeAnimTick(long handle, int dtUs, int[] outRecords);
    public static native int     nativeSheetAnchor(int detent, int viewport, int keyboard, int peek, int top);
    public static native int     nativeAmbsAdmitDirect(long handle, byte[] ambp, long[] outEpochSeq);
    public static native int     nativeAmbsCommitDirect(long handle, long epoch, long seq);
    public static native int     nativeAmbsFeedChunk(long handle, byte[] chunk, long[] outEpochSeq);
    public static native byte[]  nativeAmbsTakeCompleted(long handle);
    public static native int     nativeAmbsCommitCompleted(long handle, long epoch, long seq);
    public static native void    nativeAmbsAbortInflight(long handle);
    public static native int     nativeVarListInit(long handle, int count, int defaultHQ4);
    public static native int     nativeVarListSetHeightAnchored(long handle, int itemIdx, int newHQ4, int anchorIdx, long oldScrollQ4, long viewportHQ4, long[] outDeltaScroll);
    public static native int     nativeVarListWindow(long handle, long scrollYQ4, long viewportHQ4, int overscan, long[] outWindow);
    public static native int     nativeStickyHeader(long[] ids, long[] tops, long[] heights, long scrollYQ4, long[] outPinned);
    public static native long    nativePullStep(long state, int ev, long dragQ4);
    public static native long    nativeSheetStep(long state, int ev, long yQ4, long velQ4, long vpHQ4, long kbQ4, long peekQ4, long topQ4, boolean dismiss);
    public static native long    nativeSwipeStep(long state, int ev, long travelQ4, long rowWQ4, long actionWQ4);

    /* Typed Alien-S host leaves (ext/touch/android/am_android_leaf_s.aln) behind thin JNI wrappers. Scalar op codes
     * select am_and_s_scalar branches, array op codes am_and_s_call branches; the native wrapper derives each
     * operand's array class and element width from its own op table and fails closed (negative) on a mismatched
     * array type or a bad region. Natives stay private so every call goes through ensureLoaded(). */
    static final int LEAF_PROP_OK = 0, LEAF_PROP_DEFAULT = 1, LEAF_SAT_ADD = 2, LEAF_SAT_SUB = 3;
    static final int LEAF_LAZY_SPAN = 4, LEAF_LAZY_ROWS = 5, LEAF_LAZY_BASE = 6, LEAF_LAZY_COVERED = 7;
    static final int LEAF_MEASURE = 8, LEAF_SWIPE_DIR = 9, LEAF_SWIPE_OK = 10, LEAF_REFRESH_OK = 11;
    static final int LEAF_ADMIT = 12, LEAF_PX_Q4 = 13, LEAF_IME = 14, LEAF_IMG_SIDE = 15, LEAF_IMG_SRC_OK = 16;
    static final int LEAF_LAZY_CHECK = 17, LEAF_A11Y = 18, LEAF_W3_NODE = 19, LEAF_PT_Q4 = 20, LEAF_W3_PROP = 21;
    static final int LEAF_VP = 22, LEAF_RCPT = 23, LEAF_TURN = 24, LEAF_EPOCH = 25, LEAF_COMMIT = 26;
    static final int LEAF_UTF8 = 0, LEAF_AMEF = 1, LEAF_AMBP = 2, LEAF_GESTURE = 3, LEAF_AMMQ = 4;
    static final int LEAF_SVC_JSON = 5, LEAF_URL = 6, LEAF_URI = 7, LEAF_AMBP_HDR = 8, LEAF_IMG = 9;
    static final int LEAF_DRAW_RECT = 10, LEAF_NAV = 11, LEAF_INSETS = 12, LEAF_ENV = 13, LEAF_DEEP_LINK = 14;
    static final int LEAF_U16 = 15, LEAF_TBL = 16, LEAF_EV = 17;

    private static native long nativeLeafScalar(int op, long a, long b, long c, long d, long e, long f, long g);
    private static native long nativeLeafCall(int op, Object a, int aOff, int aLen, Object b, Object c,
                                              long s0, long s1, long s2, long s3, long s4, long s5);
    private static native long nativeLeafUri(String s, int mode);
    private static native int  nativeLeafAmev(int mode, byte[] dst, byte[] str, long viewEpoch, long lastFrameSeq,
                                              long flags, long f3, long f4, long f5, long f6, long f7, long f8,
                                              long f9, long f10, long f11, long f12);

    static long leaf(int op, long a, long b) { return leaf(op, a, b, 0L, 0L, 0L, 0L, 0L); }

    static long leaf(int op, long a, long b, long c, long d, long e, long f, long g) {
        ensureLoaded();
        return nativeLeafScalar(op, a, b, c, d, e, f, g);
    }

    static int leafCall(int op, Object a, int aLen, Object b, Object c, long s0, long s1, long s2, long s3) {
        return (int) leafCall(op, a, 0, aLen, b, c, s0, s1, s2, s3, 0L, 0L);
    }

    static long leafCall(int op, Object a, int aOff, int aLen, Object b, Object c,
                         long s0, long s1, long s2, long s3, long s4, long s5) {
        ensureLoaded();
        return nativeLeafCall(op, a, aOff, aLen, b, c, s0, s1, s2, s3, s4, s5);
    }

    static long leafUri(String s, int mode) {
        ensureLoaded();
        return nativeLeafUri(s, mode);
    }

    static int leafAmev(int mode, byte[] dst, byte[] str, long viewEpoch, long lastFrameSeq, long flags,
                        long f3, long f4, long f5, long f6, long f7, long f8, long f9, long f10, long f11, long f12) {
        ensureLoaded();
        return nativeLeafAmev(mode, dst, str, viewEpoch, lastFrameSeq, flags, f3, f4, f5, f6, f7, f8, f9, f10,
            f11, f12);
    }
}
