package com.alien.touch.sdk;

import android.animation.ValueAnimator;
import android.app.Activity;
import android.content.Context;
import android.content.res.ColorStateList;
import android.content.res.Configuration;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Paint;
import android.graphics.Typeface;
import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.text.Editable;
import android.text.Layout;
import android.text.StaticLayout;
import android.text.TextPaint;
import android.text.TextWatcher;
import android.util.DisplayMetrics;
import android.util.LruCache;
import android.util.TypedValue;
import android.view.Gravity;
import android.view.KeyEvent;
import android.view.View;
import android.view.ViewGroup;
import android.view.ViewOutlineProvider;
import android.view.Window;
import android.view.WindowInsetsController;
import android.view.accessibility.AccessibilityEvent;
import android.view.inputmethod.EditorInfo;
import android.widget.CompoundButton;
import android.widget.EditText;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.ProgressBar;
import android.widget.Switch;
import android.widget.TextView;

import com.alien.touch.AlienImageLruCache;
import com.alien.touch.AlienImageUriValidator;
import com.alien.touch.AlienNativeRegistries;
import com.alien.touch.AlienNavTransition;
import com.alien.touch.AlienViewBackend;
import com.alien.touch.AmProtocol;
import com.alien.touch.sdk.AndroidViewTypes.AlienScrollView;
import com.alien.touch.sdk.AndroidViewTypes.NodeRecord;
import com.alien.touch.sdk.AndroidViewTypes.PooledButton;
import com.alien.touch.sdk.AndroidViewTypes.TextFieldState;
import com.alien.touch.sdk.AndroidViewTypes.ToggleState;

import java.io.FileNotFoundException;
import java.io.IOException;
import java.io.InputStream;
import java.util.HashMap;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.ThreadFactory;
import java.util.concurrent.ThreadPoolExecutor;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;

/**
 * Full Android android.view backend for AlienTouch supporting exact q4
 * AlienLayoutViewGroup layout, virtualized rebased LAZY_LIST, SCROLL_VIEW,
 * TEXT_FIELD (with text_rev IME echo suppression & composing-safe updates),
 * TOGGLE (Switch), BUTTON, TEXT (with StaticLayout/TextPaint measurement),
 * IMAGE, PROGRESS (ProgressBar), SPACER, and synchronous PRESENT_STACK modal
 * overlays with back-button dismissal.
 *
 * Uses a single O(1) unboxed LongObjMap<NodeRecord> table to eliminate per-node
 * Long boxing and multi-map teardown leaks. Must be called exclusively on the
 * Android UI thread.
 */
public final class AndroidViewBackend implements AlienViewBackend {

    private boolean isDarkSurface = false;
    private boolean hasThemeInit = false;
    private boolean chromeDirty = false;
    private int applyBatchDepth = 0;
    private int dirtyImageCount = 0;

    private final AlienNativeRegistries.ViewRegistry<View> nativeViewRegistry =
        new AlienNativeRegistries.ViewRegistry<View>();
    private final AlienNativeRegistries.EffectRegistry nativeEffectRegistry =
        new AlienNativeRegistries.EffectRegistry();
    private long nextMountGen = 1L;
    private NativeEventListener nativeEventListener;

    public interface NativeEventListener {
        void onNativeEvent(long nodeId, long handlerId, int eventCode, int arg1U, int arg2,
                           String payload, long viewEpoch);
    }

    public AlienNativeRegistries.ViewRegistry<View> getNativeViewRegistry() {
        return nativeViewRegistry;
    }

    public AlienNativeRegistries.EffectRegistry getNativeEffectRegistry() {
        return nativeEffectRegistry;
    }

    public void setNativeEventListener(NativeEventListener listener) {
        this.nativeEventListener = listener;
    }

    private static final int DEFAULT_FONT_SIZE_Q4 = 14 * 16;
    private static final AtomicLong NEXT_BACKEND_INSTANCE_GEN = new AtomicLong(1L);

    private static final int ASSET_CACHE_MAX_BYTES = 24 * 1024 * 1024;
    private static final int ASSET_PREFETCH_LOOKAHEAD = 6;
    private static final int ASSET_NEGATIVE_CACHE_CAP = 512;
    private static final String[] ASSET_EXTS = new String[] { ".jpg", ".png", ".webp" };

    /** Immutable byte-size wrapper so LruCache.sizeOf() stays invariant even if a Bitmap is recycled. */
    private static final class CachedBitmap {
        final Bitmap bitmap;
        final int byteCount;
        CachedBitmap(Bitmap bitmap) {
            this.bitmap = bitmap;
            this.byteCount = Math.max(1, bitmap.getAllocationByteCount());
        }
    }

    /** Static thread factory (never captures Activity Context) for idle-timed-out asset prefetchers. */
    private static final class PrefetchThreadFactory implements ThreadFactory {
        private static final AtomicInteger NEXT_ID = new AtomicInteger(1);
        @Override
        public Thread newThread(Runnable r) {
            Thread t = new Thread(r, "alien-asset-prefetch-" + NEXT_ID.getAndIncrement());
            t.setDaemon(true);
            t.setPriority(Thread.NORM_PRIORITY - 1);
            return t;
        }
    }

    private final long instanceGen;
    private final Context context;
    private final Context appContext;
    private final FrameLayout rootContainer;
    private final FrameLayout mainLayer;
    private final AndroidViewModalPresenter modalPresenter;
    private final java.util.IdentityHashMap<View, NodeRecord> viewToNode =
        new java.util.IdentityHashMap<View, NodeRecord>();
    private final java.util.HashMap<AlienImageLruCache.Key, Integer> committedImageRefCounts =
        new java.util.HashMap<AlienImageLruCache.Key, Integer>();
    private final Object assetCacheLock = new Object();
    private static int computeAssetCacheBytes() {
        return (int) TextMeasureCache.colorMathOp(2, Runtime.getRuntime().maxMemory(), 0);
    }

    /** Byte-bounded bitmap cache (up to 24 MiB, scaled to process heap) capping scroll PSS cleanly. */
    private final LruCache<String, CachedBitmap> assetBitmapCache =
        new LruCache<String, CachedBitmap>(computeAssetCacheBytes()) {
            @Override
            protected int sizeOf(String key, CachedBitmap value) {
                return (value != null) ? value.byteCount : 1;
            }
        };
    private final ConcurrentHashMap<String, Boolean> inFlightAssetPrefetch = new ConcurrentHashMap<String, Boolean>();
    private final ConcurrentHashMap<String, Boolean> missingAssetCache = new ConcurrentHashMap<String, Boolean>();
    private ThreadPoolExecutor assetDecodeExecutor;
    private ThreadPoolExecutor assetPrefetchExecutor;
    private volatile boolean backendDestroyed = false;
    private final Thread uiThread;
    private final Handler uiHandler;
    private final AndroidWave3ImageLoader imageLoader;
    private int profile = AmProtocol.PROFILE_LEGACY_V1;
    private long liveCodeEpoch = 1L;
    private long liveViewEpoch = 0L;
    private final TextPaint measurePaint = new TextPaint(TextPaint.ANTI_ALIAS_FLAG);
    private final Paint.FontMetricsInt cachedFm = new Paint.FontMetricsInt();
    private int cachedFmFontSizeQ4 = -1;
    private boolean cachedFmBold = false;
    private float cachedFmScaledDensity = -1f;
    private int cachedSingleLineHeightPx = 0;

    private final AndroidViewTypes.ViewPool viewPool = new AndroidViewTypes.ViewPool();
    private final TextMeasureCache measureTextCache = new TextMeasureCache();
    private static final int MAX_DRAWABLE_ID_CACHE = 1024;
    private final HashMap<String, Integer> drawableIdCache = new HashMap<String, Integer>(64);
    private final AmProtocol.LongSet tintedChromeNodes = new AmProtocol.LongSet(8);
    private final AmProtocol.LongSet dirtyBackgroundNodes = new AmProtocol.LongSet(16);
    private final AmProtocol.LongSet pendingAssetNodes = new AmProtocol.LongSet(16);
    private final long[] propOut = new long[2];

    private float density = 1.0f;
    private float fontScale = 1.0f;
    private float scaledDensity;
    private long nextScrollBindIncarnation = 0L;

    private TapListener tapListener;
    private ScrollListener scrollListener;
    private TextChangeListener textChangeListener;
    private TextSubmitListener textSubmitListener;
    private ToggleListener toggleListener;
    private DismissModalListener dismissModalListener;
    private LongPressListener longPressListener;
    private SwipeListener swipeListener;
    private RefreshListener refreshListener;

    private final AmProtocol.LongObjMap<NodeRecord> nodes = new AmProtocol.LongObjMap<NodeRecord>(32);
    private long activeRootId = 0L;

    private final AndroidViewTypes.ScrollHost scrollHost = new AndroidViewTypes.ScrollHost() {
        @Override
        public float density() { return density; }
        @Override
        public ScrollListener scrollListener() { return scrollListener; }
    };

    private final AndroidViewChromeStyle.ThemeSyncCallback themeSyncCallback =
        new AndroidViewChromeStyle.ThemeSyncCallback() {
            @Override
            public void onRootTheme(boolean dark) { syncSystemBarsForTheme(dark); }
        };

    private final AndroidViewChromeStyle.GestureHost gestureHost =
        new AndroidViewChromeStyle.GestureHost() {
            @Override
            public int pxToQ4(int px) { return AndroidViewBackend.this.pxToQ4(px); }
            @Override
            public Handler uiHandler() { return uiHandler; }
            @Override
            public AmProtocol.LongObjMap<NodeRecord> nodes() { return nodes; }
            @Override
            public LongPressListener longPressListener() { return longPressListener; }
            @Override
            public SwipeListener swipeListener() { return swipeListener; }
            @Override
            public RefreshListener refreshListener() { return refreshListener; }
        };

    private void checkUiThread() {
        if (Thread.currentThread() != uiThread) {
            throw new IllegalStateException("AndroidViewBackend must be accessed on the Android main UI thread");
        }
    }

    public AndroidViewBackend(Context context, FrameLayout rootContainer) {
        Looper main = Looper.getMainLooper();
        this.uiThread = (main != null) ? main.getThread() : null;
        checkUiThread();
        this.uiHandler = new Handler(main);
        this.instanceGen = NEXT_BACKEND_INSTANCE_GEN.getAndIncrement();
        this.context = context;
        this.appContext = (context.getApplicationContext() != null) ? context.getApplicationContext() : context;
        this.rootContainer = rootContainer;
        this.imageLoader = new AndroidWave3ImageLoader(context, this.instanceGen);
        /* Positive DisplayMetrics density (else 1f) and fontScale, planned like a configuration change. */
        refreshConfiguration(null);

        this.mainLayer = new FrameLayout(context);
        FrameLayout modalLayer = new FrameLayout(context);
        modalLayer.setVisibility(View.GONE);
        FrameLayout transitionOverlayLayer = new FrameLayout(context);
        transitionOverlayLayer.setVisibility(View.GONE);
        transitionOverlayLayer.setClickable(false);
        transitionOverlayLayer.setFocusable(false);
        transitionOverlayLayer.setImportantForAccessibility(
            View.IMPORTANT_FOR_ACCESSIBILITY_NO_HIDE_DESCENDANTS);

        rootContainer.removeAllViews();
        rootContainer.addView(mainLayer, new FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        rootContainer.addView(modalLayer, new FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        rootContainer.addView(transitionOverlayLayer, new FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        this.modalPresenter = new AndroidViewModalPresenter(
            context, rootContainer, mainLayer, modalLayer, transitionOverlayLayer,
            new AndroidViewModalPresenter.Host() {
                @Override
                public int q4ToPx(int q4) { return AndroidViewBackend.this.q4ToPx(q4); }
                @Override
                public int profile() { return profile; }
                @Override
                public long activeRootId() { return activeRootId; }
                @Override
                public AmProtocol.LongObjMap<NodeRecord> nodes() { return nodes; }
                @Override
                public DismissModalListener dismissModalListener() { return dismissModalListener; }
            });
    }

    /** Refresh density and Configuration.fontScale / scaledDensity; returns true if changed. */
    public boolean refreshConfiguration(Configuration newConfig) {
        checkUiThread();
        DisplayMetrics dm = context.getResources().getDisplayMetrics();
        Configuration cfg = (newConfig != null) ? newConfig : context.getResources().getConfiguration();
        /* densityDpi / 160f when defined, else a positive DisplayMetrics.density, else the current density. */
        float newDensity = Float.intBitsToFloat((int) TextMeasureCache.scalarPlan(7,
            (newConfig != null) ? newConfig.densityDpi : 0, Float.floatToRawIntBits(dm.density), this.density));
        float newFontScale = (cfg != null && cfg.fontScale > 0f) ? cfg.fontScale : 1.0f;
        boolean changed = (Float.compare(newDensity, this.density) != 0)
            || (Float.compare(newFontScale, this.fontScale) != 0);
        this.density = newDensity;
        this.fontScale = newFontScale;
        this.scaledDensity = newDensity * newFontScale;
        if (changed) {
            measureTextCache.clear();
        }
        drawableIdCache.clear();
        return changed;
    }

    /**
     * Resolve a drawable resource ID with an O(1) cache (misses cached as 0); an "icon:<name>" asset ID (icon)
     * maps to ic_<name> without per-bind String normalization on cache hits.
     */
    private int resolveDrawableId(String key, boolean icon) {
        if (key == null || key.isEmpty()) {
            return 0;
        }
        Integer cached = drawableIdCache.get(key);
        if (cached != null) {
            return cached.intValue();
        }
        String resName = icon ? "ic_" + key.substring(5).replace('.', '_') : key;
        int resId = context.getResources().getIdentifier(resName, "drawable", context.getPackageName());
        if (drawableIdCache.size() >= MAX_DRAWABLE_ID_CACHE) {
            drawableIdCache.clear();
        }
        drawableIdCache.put(key, Integer.valueOf(resId));
        return resId;
    }

    public float getDensity() {
        checkUiThread();
        return density;
    }

    public float getFontScale() {
        checkUiThread();
        return fontScale;
    }

    public float getScaledDensity() {
        checkUiThread();
        return scaledDensity;
    }

    public float fontQ4ToPx(int fontSizeQ4) {
        return AndroidViewTypes.fontQ4ToPx(fontSizeQ4, scaledDensity);
    }

    @Override
    public void setTapListener(TapListener listener) {
        checkUiThread();
        this.tapListener = listener;
    }

    @Override
    public void setScrollListener(ScrollListener listener) {
        checkUiThread();
        this.scrollListener = listener;
    }

    @Override
    public void setTextChangeListener(TextChangeListener listener) {
        checkUiThread();
        this.textChangeListener = listener;
    }

    @Override
    public void setTextSubmitListener(TextSubmitListener listener) {
        checkUiThread();
        this.textSubmitListener = listener;
    }

    @Override
    public void setToggleListener(ToggleListener listener) {
        checkUiThread();
        this.toggleListener = listener;
    }

    @Override
    public void setDismissModalListener(DismissModalListener listener) {
        checkUiThread();
        this.dismissModalListener = listener;
    }

    @Override
    public void setLongPressListener(LongPressListener listener) {
        checkUiThread();
        this.longPressListener = listener;
    }

    @Override
    public void setSwipeListener(SwipeListener listener) {
        checkUiThread();
        this.swipeListener = listener;
    }

    @Override
    public void setRefreshListener(RefreshListener listener) {
        checkUiThread();
        this.refreshListener = listener;
    }

    @Override
    public void setProfile(int profile) {
        checkUiThread();
        this.profile = profile;
    }

    /** Configure immutable HTTPS host/exact-path allowlist for Wave 3 IMAGE views. */
    public void setImageHttpsAllowlist(Set<String> hosts, Set<String> exactPaths) {
        checkUiThread();
        imageLoader.setHttpsAllowlist(hosts, exactPaths);
    }

    /** Cancel and free any active post-commit navigation transition overlay (resize/background/teardown). */
    public void cancelNavTransitionOverlay() {
        checkUiThread();
        modalPresenter.cancelNavTransitionOverlay();
    }

    /** Trim cached bitmaps, pooled views, and measure caches in response to onTrimMemory(level). */
    public void onTrimMemory(int level) {
        checkUiThread();
        synchronized (assetCacheLock) {
            if (level >= 40) {
                assetBitmapCache.evictAll();
            } else if (level >= 15) {
                assetBitmapCache.trimToSize(assetBitmapCache.maxSize() / 2);
            }
        }
        if (level >= 40) {
            clearViewPools();
        } else if (level >= 15) {
            viewPool.trimHalf();
            measureTextCache.clear();
        }
    }

    /** Shut down background image workers and release all resources on Activity destroy. */
    public void destroy() {
        checkUiThread();
        ThreadPoolExecutor decodeExec;
        ThreadPoolExecutor prefetchExec;
        synchronized (assetCacheLock) {
            backendDestroyed = true;
            decodeExec = assetDecodeExecutor;
            assetDecodeExecutor = null;
            prefetchExec = assetPrefetchExecutor;
            assetPrefetchExecutor = null;
            inFlightAssetPrefetch.clear();
            missingAssetCache.clear();
            assetBitmapCache.evictAll();
        }
        if (decodeExec != null) {
            decodeExec.shutdownNow();
        }
        if (prefetchExec != null) {
            prefetchExec.shutdownNow();
        }
        pendingAssetNodes.clear();
        tintedChromeNodes.clear();
        clearViewPools();
        modalPresenter.cancelNavTransitionOverlay();
        imageLoader.tearDown();
    }

    public int q4ToPx(int q4) {
        return Math.round((q4 / 16.0f) * density);
    }

    public int q4ToPxLong(long q4) {
        return q4ToPx((int) TextMeasureCache.colorMathOp(4, q4, 0));
    }

    public int pxToQ4(int px) {
        return Math.round((px / density) * 16.0f);
    }

    public int scaleQ4() {
        return (int) TextMeasureCache.colorMathOp(6, Math.round(density * 16.0f), 0);
    }

    /** Read-only inspection. The Android ID and View instance may be reused after unmount. */
    public View getMountedView(long nodeId) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        return (rec != null) ? rec.view : null;
    }

    public int getMountedViewCount() {
        checkUiThread();
        return nodes.size();
    }

    /**
     * Handle Android hardware/gesture Back press: if a PRESENT_STACK overlay is
     * mounted, dispatches EV_DISMISS_MODAL for the topmost entry and returns true;
     * otherwise returns false so the Activity can perform default back handling.
     */
    public boolean handleBackPressed() {
        checkUiThread();
        return modalPresenter.handleBackPressed();
    }

    private boolean hasTintedChromeAncestor(View view) {
        if (view == null || tintedChromeNodes.isEmpty()) {
            return false;
        }
        android.view.ViewParent p = view.getParent();
        while (p instanceof View && p != rootContainer) {
            View pv = (View) p;
            NodeRecord r = viewToNode.get(pv);
            if (r != null && AndroidViewTypes.isTintedChromeRole(r.chromeRole)) {
                return true;
            }
            p = pv.getParent();
        }
        return false;
    }

    /** True when `rec` is (or sits under) tinted chrome while any tinted chrome node is mounted. */
    private boolean inTintedChrome(NodeRecord rec) {
        return !tintedChromeNodes.isEmpty()
            && (AndroidViewTypes.isTintedChromeRole(rec.chromeRole) || hasTintedChromeAncestor(rec.view));
    }

    private void markBackgroundDirty(long nodeId, NodeRecord rec) {
        if (applyBatchDepth > 0) {
            if (!rec.hasFlag(TextMeasureCache.NF_BG_DIRTY)) {
                rec.setFlag(TextMeasureCache.NF_BG_DIRTY, true);
                dirtyBackgroundNodes.add(nodeId);
            }
            return;
        }
        AndroidViewChromeStyle.applyBackground(rec, viewPool);
    }

    private void flushDirtyBackgrounds() {
        if (dirtyBackgroundNodes.isEmpty()) {
            return;
        }
        int cap = dirtyBackgroundNodes.capacity();
        for (int i = 0; i < cap; i++) {
            if (!dirtyBackgroundNodes.isSlotOccupied(i)) continue;
            NodeRecord rec = nodes.get(dirtyBackgroundNodes.keyAt(i));
            if (rec != null && rec.hasFlag(TextMeasureCache.NF_BG_DIRTY)) {
                AndroidViewChromeStyle.applyBackground(rec, viewPool);
            }
        }
        dirtyBackgroundNodes.clear();
    }

    @Override
    public void beginApplyBatch() {
        checkUiThread();
        applyBatchDepth++;
    }

    private void flushPendingAssetLoads() {
        if (pendingAssetNodes.isEmpty()) {
            return;
        }
        int cap = pendingAssetNodes.capacity();
        for (int i = 0; i < cap; i++) {
            if (!pendingAssetNodes.isSlotOccupied(i)) continue;
            long nodeId = pendingAssetNodes.keyAt(i);
            NodeRecord rec = nodes.get(nodeId);
            /* Asset ops 2..4 set NF_HAS_BUNDLED_ASSET only for a non-empty, non-icon asset id on an ImageView. */
            if (rec != null && rec.hasFlag(TextMeasureCache.NF_HAS_BUNDLED_ASSET)) {
                loadBundledAssetAsync(nodeId, rec, rec.assetId);
            }
        }
        pendingAssetNodes.clear();
    }

    @Override
    public void endApplyBatch() {
        checkUiThread();
        if (applyBatchDepth > 0) {
            applyBatchDepth--;
        }
        if (applyBatchDepth == 0) {
            flushDirtyBackgrounds();
            flushPendingAssetLoads();
        }
    }

    private void applyChromeRole(long nodeId, NodeRecord rec, String role) {
        String oldRole = rec.chromeRole;
        int oldId = TextMeasureCache.chromeRoleId(oldRole);
        int newId = (role != null && role.startsWith("chrome:")) ? TextMeasureCache.chromeRoleId(role) : 0;
        int otherTinted = (tintedChromeNodes.size() > (tintedChromeNodes.contains(nodeId) ? 1 : 0)) ? 1 : 0;
        int tr = TextMeasureCache.chromeTransition(oldId, newId, otherTinted);
        if ((tr & 1) != 0) {
            AndroidViewChromeStyle.clearM3ChildTints(rec.view, viewToNode);
        }
        if ((tr & 2) != 0) {
            AndroidViewChromeStyle.restoreAppChromeProps(rec, oldRole);
        }
        if ((tr & 4) != 0) {
            tintedChromeNodes.add(nodeId);
        }
        if ((tr & 8) != 0) {
            tintedChromeNodes.remove(nodeId);
        }
        if ((tr & 16) != 0) {
            chromeDirty = true;
        }
        boolean flush = (tr & 32) != 0;
        if ((tr & 64) != 0) {
            flush |= AndroidViewChromeStyle.applyChromeRole(
                rec, role, isDarkSurface, density, themeSyncCallback, viewToNode);
        } else {
            rec.chromeRole = null;
            rec.state[TextMeasureCache.NS_CHROME_ROLE] = 0L;
        }
        if (flush) {
            markBackgroundDirty(nodeId, rec);
        }
    }

    private void syncSystemBarsForTheme(boolean dark) {
        boolean changed = (!hasThemeInit || isDarkSurface != dark);
        hasThemeInit = true;
        isDarkSurface = dark;
        if (!changed) {
            return;
        }
        int navColor = dark ? 0xFF1D1B20 : 0xFFF3EDF7;
        rootContainer.setBackgroundColor(navColor);
        if (context instanceof Activity && Build.VERSION.SDK_INT >= 30) {
            Window win = ((Activity) context).getWindow();
            if (win != null && win.getDecorView() != null) {
                WindowInsetsController ctrl = win.getDecorView().getWindowInsetsController();
                if (ctrl != null) {
                    int mask = WindowInsetsController.APPEARANCE_LIGHT_STATUS_BARS
                        | WindowInsetsController.APPEARANCE_LIGHT_NAVIGATION_BARS;
                    ctrl.setSystemBarsAppearance(dark ? 0 : mask, mask);
                }
            }
        }
        chromeDirty = true;
        int cap = nodes.capacity();
        for (int i = 0; i < cap; i++) {
            if (!nodes.isSlotOccupied(i)) continue;
            long nid = nodes.keyAt(i);
            NodeRecord r = nodes.valueAt(i);
            if (r != null && r.chromeRole != null && !"chrome:root".equals(r.chromeRole)) {
                applyChromeRole(nid, r, r.chromeRole);
            }
        }
    }

    private void clearViewPools() {
        viewPool.clear();
        measureTextCache.clear();
        drawableIdCache.clear();
    }

    @Override
    public void createView(final long id, int kind) {
        checkUiThread();
        View v;
        AlienScrollView svRef = null;
        TextFieldState tfRef = null;
        ToggleState tgRef = null;

        switch (kind) {
            case AmProtocol.VIEW_TEXT_FIELD: {
                final EditText et = new EditText(context);
                et.setSingleLine(true);
                et.setTextSize(TypedValue.COMPLEX_UNIT_PX, fontQ4ToPx(224));
                et.setImeOptions(EditorInfo.IME_ACTION_DONE);
                et.setFilters(new android.text.InputFilter[] {
                    new android.text.InputFilter() {
                        @Override
                        public CharSequence filter(CharSequence source, int start, int end,
                                                   android.text.Spanned dest, int dstart, int dend) {
                            return AmProtocol.utf8EditExceeds(dest, dstart, dend, source, start, end,
                                    AmProtocol.AM_STR_MAX_BYTES)
                                ? dest.subSequence(dstart, dend) : null;
                        }
                    }
                });
                final TextFieldState st = new TextFieldState();
                tfRef = st;
                et.addTextChangedListener(new TextWatcher() {
                    @Override
                    public void beforeTextChanged(CharSequence s, int start, int count, int after) {}

                    @Override
                    public void onTextChanged(CharSequence s, int start, int before, int count) {}

                    @Override
                    public void afterTextChanged(Editable s) {
                        if (st.suppressCallback || st.rev[3] == 0L || textChangeListener == null) {
                            return;
                        }
                        textChangeListener.onTextChange(id, st.rev[3], s.toString(), st.rev[4]);
                    }
                });
                et.setOnEditorActionListener(new TextView.OnEditorActionListener() {
                    @Override
                    public boolean onEditorAction(TextView tv, int actionId, KeyEvent event) {
                        /* DONE / GO / SEARCH / SEND or an ENTER key up submits (am_sdk_s_text_rev_op 5). */
                        if (textSubmitListener != null && TextMeasureCache.textRevOp(st.rev, 5, actionId,
                                event != null ? event.getKeyCode() : -1, event != null ? event.getAction() : -1) == 1) {
                            long ep = (st.rev[5] != 0L) ? st.rev[6] : st.rev[4];
                            textSubmitListener.onTextSubmit(id, st.rev[5], tv.getText().toString(), ep);
                            return true;
                        }
                        return false;
                    }
                });
                v = et;
                break;
            }
            case AmProtocol.VIEW_TOGGLE: {
                Switch sw = new Switch(context);
                final ToggleState ts = new ToggleState();
                tgRef = ts;
                sw.setOnCheckedChangeListener(new CompoundButton.OnCheckedChangeListener() {
                    @Override
                    public void onCheckedChanged(CompoundButton buttonView, boolean isChecked) {
                        if (ts.suppressCallback || ts.handlerId == 0L || toggleListener == null) {
                            return;
                        }
                        toggleListener.onToggle(id, ts.handlerId, isChecked, ts.viewEpoch);
                    }
                });
                v = sw;
                break;
            }
            case AmProtocol.VIEW_SCROLL_VIEW:
            case AmProtocol.VIEW_LAZY_LIST: {
                FrameLayout host = new FrameLayout(context);
                host.setClipChildren(true);
                host.setClipToPadding(true);
                host.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_NO);
                AlienScrollView sv = new AlienScrollView(
                    context, scrollHost, id, kind == AmProtocol.VIEW_LAZY_LIST, ++nextScrollBindIncarnation);
                host.addView(sv, new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
                svRef = sv;
                v = host;
                break;
            }
            case AmProtocol.VIEW_NATIVE: {
                FrameLayout host = new FrameLayout(context);
                host.setClipChildren(true);
                v = host;
                break;
            }
            default: {
                /* BUTTON, TEXT, IMAGE, SPACER, and the box kinds (BOX / VSTACK / HSTACK / ZSTACK, and any unknown
                 * kind) come from the view pool am_sdk_s_pool_typo_op 5 maps them to. */
                v = viewPool.obtainView(context, kind, DEFAULT_FONT_SIZE_Q4, scaledDensity);
                break;
            }
        }
        if (nodes.get(id) != null) {
            destroyView(id);
        }
        if (v.getId() == View.NO_ID) v.setId(View.generateViewId());
        NodeRecord rec = viewPool.obtainRecord(v, kind);
        rec.scrollView = svRef;
        rec.textField = tfRef;
        rec.toggle = tgRef;
        nodes.put(id, rec);
        viewToNode.put(v, rec);
    }

    @Override
    public void destroyView(long id) {
        checkUiThread();
        NodeRecord rec = nodes.remove(id);
        if (rec == null) {
            return;
        }
        viewToNode.remove(rec.view);
        tintedChromeNodes.remove(id);
        pendingAssetNodes.remove(id);
        if (rec.hasFlag(TextMeasureCache.NF_BG_DIRTY)) {
            rec.setFlag(TextMeasureCache.NF_BG_DIRTY, false);
            dirtyBackgroundNodes.remove(id);
        }
        if (rec.kind == AmProtocol.VIEW_IMAGE) {
            AndroidViewTypes.clearNodeImage(rec);
        }
        retireNode(rec);
        if (rec.refreshSpinner != null) {
            AndroidViewTypes.detach(rec.refreshSpinner);
            rec.refreshSpinner = null;
        }
        AndroidViewTypes.detach(rec.view);
        boolean viewRecycled = rec.view.getParent() == null && viewPool.recycleView(rec);
        if (!viewRecycled) {
            viewPool.releaseUnpooledDecorations(rec);
        }
        viewPool.recycleRecord(rec);
    }

    /** Stop the native host, image job, callbacks, animations, scroll fling, and input echo bound to `rec`. */
    private void retireNode(NodeRecord rec) {
        if (rec.kind == AmProtocol.VIEW_NATIVE) {
            destroyNativeHostedView(rec);
        }
        if (rec.kind == AmProtocol.VIEW_IMAGE) {
            cancelAndUnpinNodeImage(rec);
        }
        AndroidViewChromeStyle.cancelLongPress(uiHandler, rec);
        View target = AndroidViewTypes.semanticView(rec);
        if (rec.gestureListener != null) {
            rec.gestureListener = null;
            target.setOnTouchListener(null);
        }
        if (rec.hasFlag(TextMeasureCache.NF_HAS_BOUND_TAP)) target.setOnClickListener(null);
        if ((rec.dirtyFlags & AndroidViewTypes.DIRTY_A11Y_DELEGATE) != 0) target.setAccessibilityDelegate(null);
        AndroidViewChromeStyle.cancelTransformAnimation(rec);
        AndroidViewChromeStyle.cancelAlphaAnimation(rec);
        if (rec.scrollView != null) AndroidViewTypes.retireScrollView(rec.scrollView);
        if (rec.textField != null) {
            rec.textField.suppressCallback = true;
            rec.textField.desiredFocused = false;
            if (rec.view instanceof EditText) {
                ((EditText) rec.view).clearComposingText();
            }
        }
        if (rec.toggle != null) {
            rec.toggle.suppressCallback = true;
        }
        if (rec.view.hasFocus()) {
            rec.view.clearFocus();
        }
    }

    @Override
    public void setRoot(long id) {
        checkUiThread();
        activeRootId = id;
        mainLayer.removeAllViews();
        NodeRecord rec = nodes.get(id);
        if (rec != null) {
            AndroidViewTypes.detach(rec.view);
            mainLayer.addView(rec.view);
        }
    }

    @Override
    public void presentStackWithTransition(PresentationEntry[] entries,
                                           AlienNavTransition.TransitionPlan transition) {
        checkUiThread();
        modalPresenter.presentStackWithTransition(entries, transition);
    }

    @Override
    public void presentStackEntries(PresentationEntry[] entries) {
        checkUiThread();
        modalPresenter.presentStackEntries(entries);
    }

    @Override
    public void onCandidateAborted() {
        checkUiThread();
        applyBatchDepth = 0;
        pendingAssetNodes.clear();
        /* Flush any staged background writes so View state stays consistent with NodeRecord fields
         * even if a caller aborts without calling clearAll(). */
        flushDirtyBackgrounds();
        modalPresenter.onCandidateAborted();
        if (dirtyImageCount > 0) {
            int cap = nodes.capacity();
            for (int i = 0; i < cap; i++) {
                if (!nodes.isSlotOccupied(i)) continue;
                NodeRecord rec = nodes.valueAt(i);
                rec.pendingImageKey = null;
                rec.setFlag(TextMeasureCache.NF_IMAGE_DIRTY, false);
            }
            dirtyImageCount = 0;
        }
    }

    @Override
    public void onCommitPublished(final long codeEpoch, final long viewEpoch, final long frameSeq) {
        checkUiThread();
        applyBatchDepth = 0;
        flushDirtyBackgrounds();
        flushPendingAssetLoads();
        if (chromeDirty) {
            chromeDirty = false;
            if (!tintedChromeNodes.isEmpty()) {
                final int tint = isDarkSurface ? 0xFFE8DEF8 : 0xFF1D192B;
                final ColorStateList tintList = isDarkSurface
                    ? AndroidViewTypes.M3_TINT_DARK : AndroidViewTypes.M3_TINT_LIGHT;
                final java.util.IdentityHashMap<View, Boolean> visited =
                    new java.util.IdentityHashMap<View, Boolean>();
                final int tcap = tintedChromeNodes.capacity();
                for (int i = 0; i < tcap; i++) {
                    if (!tintedChromeNodes.isSlotOccupied(i)) continue;
                    NodeRecord r = nodes.get(tintedChromeNodes.keyAt(i));
                    if (r != null && AndroidViewTypes.isTintedChromeRole(r.chromeRole)) {
                        AndroidViewChromeStyle.tintM3Children(r.view, tint, tintList, viewToNode, visited);
                    }
                }
            }
        }
        this.liveCodeEpoch = codeEpoch;
        this.liveViewEpoch = viewEpoch;
        modalPresenter.launchPendingNavTransitionOverlay();
        modalPresenter.onCommitPublished();
        long focusRootId = modalPresenter.consumePendingFocusRootId();
        if (focusRootId != 0L) {
            NodeRecord target = nodes.get(focusRootId);
            if (target != null) {
                AndroidViewTypes.semanticView(target).sendAccessibilityEvent(AccessibilityEvent.TYPE_VIEW_FOCUSED);
            }
        }
        if (profile != AmProtocol.PROFILE_WAVE3_V1 || dirtyImageCount <= 0) return;
        dirtyImageCount = 0;
        int cap = nodes.capacity();
        /* Phase 1: commit new keys and immediately pin cache hits before releasing old keys,
         * so sibling swaps in one commit never spuriously cancel or evict a shared key. Asset op 9 turns
         * NF_IMAGE_DIRTY into the per-node phase 2 (release, was pinned) and phase 3 (fetch) marks. */
        for (int i = 0; i < cap; i++) {
            if (!nodes.isSlotOccupied(i)) continue;
            final NodeRecord rec = nodes.valueAt(i);
            if (rec.kind != AmProtocol.VIEW_IMAGE || !rec.hasFlag(TextMeasureCache.NF_IMAGE_DIRTY)) continue;
            TextMeasureCache.assetOp(rec.state, 9, 0, 0, 0f);
            AlienImageLruCache.Key newKey = rec.pendingImageKey;
            rec.retiredImageKey = rec.committedImageKey;
            rec.pendingImageKey = null;
            rec.committedImageKey = newKey;
            decCommittedImageRef(rec.retiredImageKey);
            incCommittedImageRef(newKey);
            if (newKey != null) {
                rec.imageRequestGen = imageLoader.nextRequestGen();
                Bitmap cached = imageLoader.lookupPinned(newKey);
                if (cached != null && rec.view instanceof ImageView) {
                    /* Asset op 10: the cache hit is pinned and skips phase 3. */
                    TextMeasureCache.assetOp(rec.state, 10, 0, 0, 0f);
                    AndroidViewTypes.setNodeImageBitmap(rec, cached);
                }
            }
        }
        /* Phase 2: release old keys now that all committedImageKeys are updated (draining waiting queue). */
        for (int i = 0; i < cap; i++) {
            if (!nodes.isSlotOccupied(i)) continue;
            NodeRecord rec = nodes.valueAt(i);
            int was = rec.hasFlag(TextMeasureCache.NF_IMAGE_RELEASE)
                ? TextMeasureCache.assetOp(rec.state, 11, 0, 0, 0f) : 0;
            if (was > 0) {
                releaseImageKey(rec.retiredImageKey, (was & 2) != 0);
                rec.retiredImageKey = null;
            }
        }
        /* Phase 3: apply placeholders and enqueue cache misses off-Looper (asset op 12 pops the fetch mark). */
        for (int i = 0; i < cap; i++) {
            if (!nodes.isSlotOccupied(i)) continue;
            final long nodeId = nodes.keyAt(i);
            final NodeRecord rec = nodes.valueAt(i);
            if (!rec.hasFlag(TextMeasureCache.NF_IMAGE_FETCH)
                    || TextMeasureCache.assetOp(rec.state, 12, 0, 0, 0f) <= 0) continue;
            applyImagePlaceholderIfReady(rec);
            final AlienImageLruCache.Key newKey = rec.committedImageKey;
            if (newKey == null) continue;
            final long reqGen = rec.imageRequestGen;
            imageLoader.enqueuePostCommit(codeEpoch, viewEpoch, nodeId, reqGen, newKey,
                new AndroidWave3ImageLoader.PublishCallback() {
                    @Override
                    public void onBitmapReady(long ig, long ce, long ve, long nid, long rg,
                                              AlienImageLruCache.Key k, Bitmap bitmap) {
                        if (ig != instanceGen || ce != liveCodeEpoch || ve != liveViewEpoch) {
                            return;
                        }
                        NodeRecord cur = nodes.get(nid);
                        if (cur == null || cur.kind != AmProtocol.VIEW_IMAGE
                                || cur.imageRequestGen != rg
                                || cur.committedImageKey == null
                                || !cur.committedImageKey.equals(k)) {
                            return;
                        }
                        if (bitmap != null && !bitmap.isRecycled() && cur.view instanceof ImageView) {
                            cur.setFlag(TextMeasureCache.NF_IMAGE_PINNED, imageLoader.pinIfResident(k));
                            AndroidViewTypes.setNodeImageBitmap(cur, bitmap);
                        }
                    }
                });
        }
    }

    private void incCommittedImageRef(AlienImageLruCache.Key key) {
        if (key != null) committedImageRefCounts.merge(key, 1, Integer::sum);
    }

    private void decCommittedImageRef(AlienImageLruCache.Key key) {
        if (key != null) committedImageRefCounts.computeIfPresent(key, (k, n) -> (n <= 1) ? null : n - 1);
    }

    /** Unpin `oldKey` if this node pinned it; cancel its job once no committed node references it. */
    private void releaseImageKey(AlienImageLruCache.Key oldKey, boolean unpin) {
        if (oldKey != null) {
            imageLoader.release(oldKey, !committedImageRefCounts.containsKey(oldKey), unpin);
        }
    }

    private void cancelAndUnpinNodeImage(NodeRecord rec) {
        if (rec == null) {
            return;
        }
        rec.imageRequestGen = imageLoader.nextRequestGen();
        /* Asset op 7 drops the pending bucket, clears bundled / pinned / dirty: b0 = was pinned, b1 = was dirty. */
        int was = TextMeasureCache.assetOp(rec.state, 7, 0, 0, 0f);
        AlienImageLruCache.Key oldKey = rec.committedImageKey;
        rec.committedImageKey = null;
        decCommittedImageRef(oldKey);
        releaseImageKey(oldKey, was > 0 && (was & 1) != 0);
        rec.pendingImageKey = null;
        if (was > 0 && (was & 2) != 0) {
            dirtyImageCount--;
        }
    }

    private void applyImagePlaceholderIfReady(NodeRecord rec) {
        if (!(rec.view instanceof ImageView)) return;
        if (rec.imagePlaceholder != null && !rec.imagePlaceholder.isEmpty()
                && AlienImageUriValidator.isValidAssetId(rec.imagePlaceholder)) {
            int resId = resolveDrawableId(rec.imagePlaceholder, false);
            if (resId != 0) {
                AndroidViewTypes.setNodeImageResource(rec, resId);
                return;
            }
        }
        AndroidViewTypes.clearNodeImage(rec);
    }

    private void stageNodeImageCandidate(NodeRecord rec) {
        if (profile != AmProtocol.PROFILE_WAVE3_V1 || rec == null || rec.kind != AmProtocol.VIEW_IMAGE) {
            return;
        }
        String canonical = null;
        if (!rec.imageUri.isEmpty()) {
            canonical = AlienImageUriValidator.canonicalImageCacheKey(rec.imageUri);
        } else if (!rec.assetId.isEmpty()) {
            canonical = AlienImageUriValidator.canonicalBundleAssetKey(rec.assetId);
        }
        int targetLong = AlienImageLruCache.targetLongSide(
            (int) rec.state[TextMeasureCache.NS_FRAME_W],
            (int) rec.state[TextMeasureCache.NS_FRAME_H], scaleQ4());
        AlienImageLruCache.Key nextKey = (canonical != null && targetLong > 0)
            ? new AlienImageLruCache.Key(canonical, targetLong, imageLoader.getPolicyGeneration())
            : null;
        boolean changed = (nextKey == null)
            ? (rec.committedImageKey != null)
            : !nextKey.equals(rec.committedImageKey);
        if (changed) {
            /* Pass 2 prepares candidate and clears old image without launching any background job. */
            applyImagePlaceholderIfReady(rec);
            rec.pendingImageKey = nextKey;
            /* Asset op 8 sets NF_IMAGE_DIRTY and returns 1 only on a clean -> dirty transition. */
            if (TextMeasureCache.assetOp(rec.state, 8, 0, 0, 0f) == 1) dirtyImageCount++;
        }
    }

    private ViewGroup resolveChildHost(long parentId) {
        NodeRecord rec = nodes.get(parentId);
        if (rec == null) {
            return null;
        }
        if (rec.scrollView != null) {
            return rec.scrollView.surface;
        }
        return (rec.view instanceof ViewGroup) ? (ViewGroup) rec.view : null;
    }

    @Override
    public void insertChild(long parentId, long childId, int index) {
        checkUiThread();
        NodeRecord parentRec = nodes.get(parentId);
        if (parentRec != null && inTintedChrome(parentRec)) {
            chromeDirty = true;
        }
        ViewGroup vg = resolveChildHost(parentId);
        NodeRecord childRec = nodes.get(childId);
        if (vg == null || childRec == null) {
            return;
        }
        View childView = childRec.view;
        AndroidViewTypes.detach(childView);
        /* removeView can reenter: attach only if both bindings still hold and child is still unparented. */
        if (nodes.get(childId) != childRec || childRec.view != childView || childView.getParent() != null
            || (parentId != 0L && nodes.get(parentId) != parentRec) || resolveChildHost(parentId) != vg) return;
        vg.addView(childView, Math.max(0, Math.min(index, vg.getChildCount())));
    }

    @Override
    public void removeChild(long parentId, long childId) {
        checkUiThread();
        NodeRecord parentRec = nodes.get(parentId);
        ViewGroup vg = resolveChildHost(parentId);
        NodeRecord childRec = nodes.get(childId);
        if (vg != null && childRec != null) {
            boolean wasInTintedChrome = !AndroidViewTypes.isTintedChromeRole(childRec.chromeRole)
                && parentRec != null && inTintedChrome(parentRec);
            vg.removeView(childRec.view);
            if (wasInTintedChrome) {
                AndroidViewChromeStyle.clearM3ChildTints(childRec.view, viewToNode);
            }
        }
    }

    @Override
    public void moveChild(long parentId, long childId, int toIndex) {
        checkUiThread();
        removeChild(parentId, childId);
        insertChild(parentId, childId, toIndex);
    }

    @Override
    public void setFrame(long id, int xQ4, int yQ4, int wQ4, int hQ4) {
        checkUiThread();
        NodeRecord rec = nodes.get(id);
        if (rec == null) {
            return;
        }
        View v = rec.view;
        int xPx = q4ToPx(xQ4);
        int yPx = q4ToPx(yQ4);
        int wPx = Math.max(0, q4ToPx(wQ4));
        int hPx = Math.max(0, q4ToPx(hQ4));
        /* ALIEN-UI-DESIGN Sec. 2.2.B: lazy centered pivot -- Android's implicit pivot
         * is already centered after layout; only pin an explicit RenderNode pivot
         * when a non-identity scale/rotate transform is active or already pinned. */
        int fAct = TextMeasureCache.xformOp(
            rec.state, 3, wQ4, hQ4, Float.floatToRawIntBits(density), rec.dirtyFlags, 0, null);
        if ((fAct & 2) != 0) {
            v.setPivotX(wPx * 0.5f);
            v.setPivotY(hPx * 0.5f);
            rec.dirtyFlags |= AndroidViewTypes.DIRTY_PIVOT;
        }
        if (rec.kind == AmProtocol.VIEW_IMAGE) {
            stageNodeImageCandidate(rec);
            if (profile != AmProtocol.PROFILE_WAVE3_V1 && !pendingAssetNodes.contains(id)
                    && rec.hasFlag(TextMeasureCache.NF_HAS_BUNDLED_ASSET)
                    && TextMeasureCache.assetOp(rec.state, 6, 0, 0, density) == 1) {
                /* Bundled (a non-empty, non-icon asset id) and the frame's density bucket exceeds max(loaded,
                 * pending) (am_sdk_s_asset_op 6). */
                if (applyBatchDepth > 0) {
                    pendingAssetNodes.add(id);
                } else {
                    loadBundledAssetAsync(id, rec, rec.assetId);
                }
            }
        }

        /* Scroll content surface, or a LAZY_LIST window surface whose container width changed (Sol M-2). */
        if (rec.scrollView != null && rec.scrollView.hostOp(3, hQ4, wPx, 0L) == 1) {
            rec.scrollView.applySurfaceBounds();
        }

        if (v.getParent() instanceof AlienLayoutViewGroup) {
            AlienLayoutViewGroup.setChildFrame(v, xPx, yPx, wPx, hPx);
            return;
        }
        /* Reuse existing FrameLayout params; reassign (and relayout) only when a field actually changed. */
        ViewGroup.LayoutParams existing = v.getLayoutParams();
        FrameLayout.LayoutParams lp = (existing instanceof FrameLayout.LayoutParams)
            ? (FrameLayout.LayoutParams) existing : new FrameLayout.LayoutParams(wPx, hPx);
        int gravity = Gravity.TOP | Gravity.LEFT;
        if (lp != existing || lp.width != wPx || lp.height != hPx || lp.leftMargin != xPx || lp.topMargin != yPx
                || lp.gravity != gravity) {
            lp.width = wPx;
            lp.height = hPx;
            lp.leftMargin = xPx;
            lp.topMargin = yPx;
            lp.gravity = gravity;
            v.setLayoutParams(lp);
        }
    }

    @Override
    public void setListWindow(long nodeId, long listId, long totalItems, int itemHQ4,
                              long firstIdx, long endIdx, long logicalBaseYQ4,
                              long windowOriginYQ4, long restoreScrollYQ4,
                              long scrollGen, long jumpSeq) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        AlienScrollView sv = (rec != null) ? rec.scrollView : null;
        if (sv == null) {
            return;
        }
        /* Saturating content height, surface bounds, scrollGen/jumpSeq watermarks, and the physical offset
         * (restoreScrollYQ4 - logicalBaseYQ4) are planned and installed in am_sdk_s_list_window_op. */
        int physPx = TextMeasureCache.scrollHostOp(sv.ss, 5, totalItems, itemHQ4, logicalBaseYQ4, windowOriginYQ4,
            restoreScrollYQ4, scrollGen, jumpSeq, AmProtocol.lazyPhysSurfaceQ4(scaleQ4()), sv.getWidth(), density,
            sv.scrollOut);
        if (physPx >= -1) {
            /* Install surface bounds and reposition under callback suppression BEFORE row reprojection. */
            sv.scrollPhysicalSuppressed(physPx, true, true);
        }
    }

    @Override
    public void scrollTo(long nodeId, long targetYQ4, long jumpSeq) {
        scrollToLogical(nodeId, targetYQ4, jumpSeq, 0);
    }

    @Override
    public void scrollRestore(long nodeId, long restoreYQ4, long jumpSeq) {
        scrollToLogical(nodeId, restoreYQ4, jumpSeq, 1);
    }

    /** Commit a logical offset (mode 0 = jumpSeq-gated, 1 = restore, 2 = committed restore) and scroll to it. */
    private void scrollToLogical(long nodeId, long yQ4, long jumpSeq, int mode) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        AlienScrollView sv = (rec != null) ? rec.scrollView : null;
        int physPx = (sv != null) ? sv.hostOp(0, yQ4, jumpSeq, mode) : -1;
        if (sv != null && physPx >= 0) {
            sv.scrollPhysicalSuppressed(physPx, true, false);
        }
    }

    @Override
    public long getScrollBindIncarnation(long nodeId) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        return (rec != null && rec.scrollView != null) ? rec.scrollView.bindIncarnation : 0L;
    }

    @Override
    public void ackScroll(long nodeId, long scrollGen, long sampleSeq, long committedLogicalYQ4) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        if (rec != null && rec.scrollView != null) {
            rec.scrollView.hostOp(6, scrollGen, committedLogicalYQ4, 0L);
        }
    }

    /** Programmatically align mounted ScrollView with a logical offset under callback suppression. */
    public boolean syncScrollViewPosition(long nodeId, long logicalYQ4) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        AlienScrollView sv = (rec != null) ? rec.scrollView : null;
        if (sv == null) {
            return false;
        }
        int physPx = sv.hostOp(0, logicalYQ4, 0L, 3);
        if (physPx >= 0) {
            sv.scrollPhysicalSuppressed(physPx, false, false);
        }
        return true;
    }

    @Override
    public void ackTextCommit(long nodeId, String committedText, long committedRev) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        TextFieldState st = (rec != null) ? rec.textField : null;
        if (st != null) {
            st.committedText = (committedText != null) ? committedText : "";
            TextMeasureCache.textRevOp(st.rev, 2, committedRev, 0L, 0L);
        }
    }

    @Override
    public void restoreCommittedText(long nodeId, String committedText) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        if (rec != null && rec.view instanceof EditText && rec.textField != null) {
            TextFieldState st = rec.textField;
            String target = (committedText != null) ? committedText : st.committedText;
            st.committedText = target;
            AndroidViewChromeStyle.applyEditTextValueSuppressed((EditText) rec.view, st, target);
        }
    }

    @Override
    public void restoreCommittedToggle(long nodeId, boolean committedChecked) {
        checkUiThread();
        setCommittedToggle(nodes.get(nodeId), committedChecked, false);
    }

    /* force (PROP_CHECKED) always calls setChecked so an in-flight Android 15 Switch thumb animation retargets. */
    private static void setCommittedToggle(NodeRecord rec, boolean checked, boolean force) {
        if (rec != null && rec.view instanceof Switch && rec.toggle != null) {
            ToggleState ts = rec.toggle;
            ts.committedChecked = checked;
            Switch sw = (Switch) rec.view;
            if (force || sw.isChecked() != checked) {
                ts.suppressCallback = true;
                try {
                    sw.setChecked(checked);
                } finally {
                    ts.suppressCallback = false;
                }
            }
        }
    }

    @Override
    public void restoreCommittedToggle(long nodeId) {
        checkUiThread();
        NodeRecord rec = nodes.get(nodeId);
        if (rec != null && rec.toggle != null) {
            restoreCommittedToggle(nodeId, rec.toggle.committedChecked);
        }
    }

    @Override
    public void restoreCommittedScroll(long nodeId, long committedLogicalScrollYQ4) {
        scrollToLogical(nodeId, committedLogicalScrollYQ4, 0L, 2);
    }

    /**
     * Lazily create the idle-timed-out 2-thread asset pool: the visible-image decode pool has an unbounded queue
     * (on-screen rows are never dropped by speculative prefetch traffic, and stale tasks exit immediately via
     * volatile NodeRecord.imageRequestGen checks before reading disk); the prefetch pool rejects beyond 32 queued.
     */
    private ThreadPoolExecutor ensureAssetExecutor(boolean prefetch) {
        synchronized (assetCacheLock) {
            if (backendDestroyed) return null;
            ThreadPoolExecutor exec = prefetch ? assetPrefetchExecutor : assetDecodeExecutor;
            if (exec == null) {
                exec = new ThreadPoolExecutor(2, 2, 15L, TimeUnit.SECONDS,
                    new LinkedBlockingQueue<Runnable>(prefetch ? 32 : Integer.MAX_VALUE), new PrefetchThreadFactory(),
                    new ThreadPoolExecutor.AbortPolicy());
                exec.allowCoreThreadTimeOut(true);
                if (prefetch) assetPrefetchExecutor = exec; else assetDecodeExecutor = exec;
            }
            return exec;
        }
    }

    private Bitmap getCachedAssetBitmap(String assetId) {
        synchronized (assetCacheLock) {
            CachedBitmap entry = assetBitmapCache.get(assetId);
            if (entry != null && entry.bitmap != null && !entry.bitmap.isRecycled()) {
                return entry.bitmap;
            }
            if (entry != null) {
                assetBitmapCache.remove(assetId);
            }
            return null;
        }
    }

    private int computeAssetBucketPx(NodeRecord rec) {
        return (int) TextMeasureCache.scalarPlan(5, rec.state[TextMeasureCache.NS_FRAME_W],
            rec.state[TextMeasureCache.NS_FRAME_H], density);
    }

    private static String assetCacheKey(String assetId, int bucketPx) {
        return assetId + "#" + bucketPx;
    }

    private Bitmap decodeAndCacheBundledAsset(String assetId, int bucketPx, NodeRecord rec, long reqGen) {
        final String cacheKey = assetCacheKey(assetId, bucketPx);
        boolean allNotFound = true;
        for (int i = 0; i < ASSET_EXTS.length; i++) {
            if (backendDestroyed || (rec != null && rec.imageRequestGen != reqGen)) return null;
            String ext = ASSET_EXTS[i];
            int sample = 1;
            try (InputStream probe = appContext.getAssets().open(assetId + ext)) {
                allNotFound = false;
                BitmapFactory.Options bounds = new BitmapFactory.Options();
                bounds.inJustDecodeBounds = true;
                BitmapFactory.decodeStream(probe, null, bounds);
                if (bounds.outWidth <= 0 || bounds.outHeight <= 0) {
                    continue;
                }
                sample = TextMeasureCache.imgAssetOp(null, 1, bounds.outWidth, bounds.outHeight, bucketPx, null);
            } catch (FileNotFoundException ignored) {
                continue;
            } catch (IOException ignored) {
                allNotFound = false;
                continue;
            }
            if (backendDestroyed || (rec != null && rec.imageRequestGen != reqGen)) return null;
            try (InputStream is = appContext.getAssets().open(assetId + ext)) {
                allNotFound = false;
                BitmapFactory.Options opts = new BitmapFactory.Options();
                opts.inSampleSize = sample;
                /* Opaque JPEG photos decode ~2x faster and consume half the RAM in RGB_565. */
                if (i == 0) {
                    opts.inPreferredConfig = Bitmap.Config.RGB_565;
                }
                Bitmap bmp = BitmapFactory.decodeStream(is, null, opts);
                if (bmp != null) {
                    if (backendDestroyed || (rec != null && rec.imageRequestGen != reqGen)) {
                        bmp.recycle();
                        return null;
                    }
                    bmp.prepareToDraw();
                    synchronized (assetCacheLock) {
                        if (backendDestroyed) {
                            bmp.recycle();
                            return null;
                        }
                        CachedBitmap existing = assetBitmapCache.get(cacheKey);
                        if (existing != null && !existing.bitmap.isRecycled()) {
                            bmp.recycle();
                            return existing.bitmap;
                        }
                        assetBitmapCache.put(cacheKey, new CachedBitmap(bmp));
                        return bmp;
                    }
                }
            } catch (FileNotFoundException ignored) {
                /* try next extension */
            } catch (IOException ignored) {
                allNotFound = false;
            } catch (OutOfMemoryError oom) {
                /* Trim cached bitmaps on speculative lookahead or low-RAM decode OOM without crashing the app. */
                allNotFound = false;
                synchronized (assetCacheLock) {
                    assetBitmapCache.trimToSize(assetBitmapCache.maxSize() / 2);
                }
                return null;
            }
        }
        /* Only negative-cache definitive FileNotFound across all extensions (never transient I/O or OOM). */
        if (allNotFound) {
            synchronized (assetCacheLock) {
                if (!backendDestroyed && missingAssetCache.size() < ASSET_NEGATIVE_CACHE_CAP) {
                    missingAssetCache.put(assetId, Boolean.TRUE);
                }
            }
        }
        return null;
    }

    /** Asynchronously pre-decode and GPU-warm upcoming indexed sibling photos (e.g. photo_N+1..N+6). */
    private void prefetchSiblingAssets(String assetId, final int bucketPx) {
        if (backendDestroyed || assetId == null) {
            return;
        }
        long[] parsed = new long[2];
        if (TextMeasureCache.imgAssetOp(TextMeasureCache.utf8(assetId), 5, 0, 0, 0, parsed) == 0) {
            return;
        }
        /* The leaf matched "_<ASCII digits>" after >= 1 leading byte, so the UTF-16 index of '_' is > 0. */
        int underChar = assetId.length() - 1 - (int) parsed[0];
        int baseIdx = (int) parsed[1];
        ThreadPoolExecutor exec = ensureAssetExecutor(true);
        if (exec == null) {
            return;
        }
        String prefix = assetId.substring(0, underChar + 1);
        for (int delta = 1; delta <= ASSET_PREFETCH_LOOKAHEAD; delta++) {
            final String nextId = prefix + (baseIdx + delta);
            final String nextKey = assetCacheKey(nextId, bucketPx);
            if (getCachedAssetBitmap(nextKey) != null || missingAssetCache.containsKey(nextId)) {
                continue;
            }
            if (inFlightAssetPrefetch.putIfAbsent(nextKey, Boolean.TRUE) != null) {
                continue;
            }
            try {
                exec.execute(new Runnable() {
                    @Override
                    public void run() {
                        android.os.Process.setThreadPriority(android.os.Process.THREAD_PRIORITY_BACKGROUND);
                        try {
                            if (!backendDestroyed && getCachedAssetBitmap(nextKey) == null
                                    && !missingAssetCache.containsKey(nextId)) {
                                decodeAndCacheBundledAsset(nextId, bucketPx, null, 0L);
                            }
                        } finally {
                            inFlightAssetPrefetch.remove(nextKey);
                        }
                    }
                });
            } catch (RuntimeException rejected) {
                inFlightAssetPrefetch.remove(nextKey);
                return;
            }
        }
    }

    /** Drop a deferred or in-flight bundled-asset load for `id` and forget its buckets and loaded id (asset op 0). */
    private void resetBundledAsset(long id, NodeRecord rec) {
        pendingAssetNodes.remove(id);
        rec.imageRequestGen = imageLoader.nextRequestGen();
        TextMeasureCache.assetOp(rec.state, 0, 0, 0, 0f);
        rec.loadedAssetId = "";
    }

    private void loadBundledAssetAsync(final long nodeId, final NodeRecord rec, final String assetId) {
        final long reqGen = imageLoader.nextRequestGen();
        rec.imageRequestGen = reqGen;
        final boolean valid = assetId != null
            && TextMeasureCache.imgAssetOp(TextMeasureCache.utf8(assetId), 4, 0, 0, 0, null) != 0;
        final int bucketPx = valid ? computeAssetBucketPx(rec) : 0;
        final String cacheKey = valid ? assetCacheKey(assetId, bucketPx) : null;
        Bitmap cached = valid ? getCachedAssetBitmap(cacheKey) : null;
        if (cached != null) {
            TextMeasureCache.assetOp(rec.state, 2, bucketPx, 1, 0f);
            rec.loadedAssetId = assetId;
            AndroidViewTypes.setNodeImageBitmap(rec, cached);
            prefetchSiblingAssets(assetId, bucketPx);
            return;
        }
        /* Invalid or known-missing ids reset (op 0); otherwise keep the displayed lower-resolution bitmap during a
         * frame-growth bucket upgrade of the same id (op 4, avoiding visible flicker on rotation/lightbox). */
        boolean reset = !valid || missingAssetCache.containsKey(assetId);
        int same = (!reset && assetId.equals(rec.loadedAssetId)) ? 1 : 0;
        if (TextMeasureCache.assetOp(rec.state, reset ? 0 : 4, same, 0, 0f) > 0) {
            rec.loadedAssetId = "";
            applyImagePlaceholderIfReady(rec);
        }
        if (reset) return;
        ThreadPoolExecutor exec = ensureAssetExecutor(false);
        if (exec == null) {
            TextMeasureCache.assetOp(rec.state, 1, 0, 0, 0f);
            return;
        }
        TextMeasureCache.assetOp(rec.state, 5, bucketPx, 0, 0f);
        try {
            exec.execute(new Runnable() {
                @Override
                public void run() {
                    android.os.Process.setThreadPriority(android.os.Process.THREAD_PRIORITY_BACKGROUND);
                    if (backendDestroyed || rec.imageRequestGen != reqGen) return;
                    Bitmap ready = getCachedAssetBitmap(cacheKey);
                    if (ready == null) {
                        ready = decodeAndCacheBundledAsset(assetId, bucketPx, rec, reqGen);
                    }
                    if (backendDestroyed || rec.imageRequestGen != reqGen) return;
                    final Bitmap decoded = ready;
                    uiHandler.post(new Runnable() {
                        @Override
                        public void run() {
                            if (backendDestroyed) return;
                            NodeRecord cur = nodes.get(nodeId);
                            if (cur != rec || cur == null || cur.kind != AmProtocol.VIEW_IMAGE
                                    || cur.imageRequestGen != reqGen
                                    || !assetId.equals(cur.assetId)) {
                                return;
                            }
                            if (decoded == null || decoded.isRecycled()) {
                                /* Drop the pending bucket; a definitive miss also clears NF_HAS_BUNDLED_ASSET. */
                                TextMeasureCache.assetOp(cur.state, 1, missingAssetCache.containsKey(assetId) ? 1 : 0,
                                    0, 0f);
                                return;
                            }
                            TextMeasureCache.assetOp(cur.state, 2, bucketPx, 0, 0f);
                            cur.loadedAssetId = assetId;
                            AndroidViewTypes.setNodeImageBitmap(cur, decoded);
                            prefetchSiblingAssets(assetId, bucketPx);
                        }
                    });
                }
            });
        } catch (RuntimeException ignored) {
            /* Executor shutting down during backend destroy(). */
            TextMeasureCache.assetOp(rec.state, 1, 0, 0, 0f);
        }
    }

    private void destroyNativeHostedView(NodeRecord rec) {
        rec.mountGen = ++nextMountGen;
        rec.bindGen += 1L;
        if (rec.nativeHostedView != null) {
            AlienNativeRegistries.NativeViewFactory<View> f = nativeViewRegistry.get(rec.nativeKind);
            View hv = rec.nativeHostedView;
            rec.nativeHostedView = null;
            rec.setFlag(TextMeasureCache.NF_NATIVE_MOUNTED, false);
            if (f != null) {
                try { f.destroy(hv); } catch (RuntimeException ignored) {}
            }
            if (rec.view instanceof ViewGroup) {
                ((ViewGroup) rec.view).removeView(hv);
            }
        }
    }

    private void mountNativeHostedViewIfReady(final long id, final NodeRecord rec) {
        if (rec.kind != AmProtocol.VIEW_NATIVE || rec.hasFlag(TextMeasureCache.NF_NATIVE_MOUNTED)
                || rec.nativeKind == null) {
            return;
        }
        rec.setFlag(TextMeasureCache.NF_NATIVE_MOUNTED, true);
        final AlienNativeRegistries.NativeViewFactory<View> f = nativeViewRegistry.get(rec.nativeKind);
        if (f == null) return; /* Unregistered kind mounts inert empty FrameLayout placeholder. */
        final long capturedMountGen = rec.mountGen;
        AlienNativeRegistries.NativeEventEmitter emitter = new AlienNativeRegistries.NativeEventEmitter() {
            @Override
            public void emit(int eventCode, long arg1U, int arg2, String payload) {
                NodeRecord cur = nodes.get(id);
                if (cur == null || cur.mountGen != capturedMountGen) return;
                long handlerId = cur.binds[TextMeasureCache.B_DISMISS];
                if (nativeEventListener != null && handlerId != 0L) {
                    long ep = (liveViewEpoch != 0L) ? liveViewEpoch : cur.binds[TextMeasureCache.B_DISMISS + 1];
                    nativeEventListener.onNativeEvent(id, handlerId, eventCode,
                        (int) arg1U, arg2, (payload != null) ? payload : "", ep);
                }
            }
        };
        try {
            View hv = f.create(rec.nativeKind, rec.nativeConfig, emitter);
            if (hv != null && rec.view instanceof ViewGroup) {
                ((ViewGroup) rec.view).addView(hv, new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
                rec.nativeHostedView = hv;
            }
        } catch (RuntimeException ignored) {
            destroyNativeHostedView(rec);
        }
    }

    @Override
    public void setPropInt(long id, int propId, int value) {
        checkUiThread();
        NodeRecord rec = nodes.get(id);
        if (rec == null) return;
        View v = rec.view;
        switch (propId) {
            case AmProtocol.PROP_BG_RGBA:
            case AmProtocol.PROP_RADIUS_Q4:
            case AmProtocol.PROP_BORDER_W_Q4:
            case AmProtocol.PROP_BORDER_RGBA: {
                int extra = (propId == AmProtocol.PROP_RADIUS_Q4)
                    ? Float.floatToRawIntBits((float) q4ToPx(value))
                    : ((propId == AmProtocol.PROP_BORDER_W_Q4) ? q4ToPx(value) : 0);
                long[] pOut = (propId == AmProtocol.PROP_BG_RGBA) ? this.propOut : null;
                int act = TextMeasureCache.propIntOp(rec.state, propId, value, extra, pOut);
                boolean darkSurface = (pOut != null && pOut[1] != 0L);
                if ((act & 2) != 0) {
                    syncSystemBarsForTheme(darkSurface);
                }
                if ((act & 1) != 0) {
                    markBackgroundDirty(id, rec);
                }
                break;
            }
            case AmProtocol.PROP_FG_RGBA: {
                int fgArgb = (int) TextMeasureCache.colorMathOp(0, value, 0);
                rec.hasFgColor = true;
                rec.fgColorArgb = fgArgb;
                if (v instanceof TextView) {
                    /* Pooled views dedup against their live color (also updated by tintM3Children); a stateful
                     * theme list whose current color happens to match is still replaced. */
                    AndroidViewTypes.applyTypo(v, 12, fgArgb, scaledDensity);
                } else if (v instanceof ImageView && rec.isIcon) {
                    ImageView iv = (ImageView) v;
                    boolean hadFilter = (iv.getColorFilter() != null);
                    if (hadFilter) iv.clearColorFilter();
                    ColorStateList curTint = iv.getImageTintList();
                    if (hadFilter || curTint == null || curTint.isStateful()
                            || curTint.getDefaultColor() != fgArgb) {
                        AndroidViewTypes.setNodeImageTint(rec, ColorStateList.valueOf(fgArgb));
                    }
                }
                if (inTintedChrome(rec)) {
                    chromeDirty = true;
                }
                break;
            }
            case AmProtocol.PROP_FONT_SIZE_Q4:
                AndroidViewTypes.applyTypo(v, 11, value, scaledDensity);
                break;
            case AmProtocol.PROP_FONT_WEIGHT:
                AndroidViewTypes.applyTypo(v, 13, (int) TextMeasureCache.colorMathOp(7, value, 0), scaledDensity);
                break;
            case AmProtocol.PROP_OPACITY_Q8: {
                final float targetA = Math.max(0f, Math.min(1f, value / 255.0f));
                /* Skip / immediate / animate plan, the clamped duration (propOut[0]), and DIRTY_ALPHA run in
                 * am_sdk_s_alpha_plan: b0 = cancel the pending fade, b1 = set now, b2 = animate; bits 3.. = dirty. */
                int ap = TextMeasureCache.alphaPlan(rec.state, targetA, v.getAlpha(),
                    (rec.alphaEndAction != null ? 1 : 0) | (ValueAnimator.areAnimatorsEnabled() ? 2 : 0),
                    rec.dirtyFlags, propOut);
                if ((ap & 1) != 0) AndroidViewChromeStyle.cancelAlphaAnimation(rec);
                if (nodes.get(id) != rec || rec.view != v) break;
                if ((ap & 2) != 0) v.setAlpha(targetA);
                if ((ap & 4) != 0) {
                    Runnable endAction = new Runnable() {
                        @Override
                        public void run() {
                            if (rec.alphaEndAction != this) return;
                            rec.alphaEndAction = null;
                            rec.setDirty(AndroidViewTypes.DIRTY_ALPHA, targetA != 1f);
                        }
                    };
                    rec.alphaEndAction = endAction;
                    v.animate().alpha(targetA).setDuration(propOut[0]).withEndAction(endAction).start();
                }
                if (nodes.get(id) == rec && rec.view == v) {
                    rec.setDirty(AndroidViewTypes.DIRTY_ALPHA, ((ap >>> 3) & AndroidViewTypes.DIRTY_ALPHA) != 0);
                }
                break;
            }
            case AmProtocol.PROP_Z_INDEX:
                TextMeasureCache.propIntOp(rec.state, propId, value, 0, null);
                if (v.getZ() != (float) value) {
                    v.setZ(value);
                }
                AndroidViewChromeStyle.updateZDirty(rec);
                break;
            case AmProtocol.PROP_CHECKED:
                setCommittedToggle(rec, value != 0, true);
                break;
            case AmProtocol.PROP_ENABLED:
                TextMeasureCache.propIntOp(rec.state, propId, value, 0, null);
                if (rec.textField != null) {
                    v.setEnabled(TextMeasureCache.textRevOp(rec.textField.rev, 4, value, 0L, 0L) == 1);
                } else {
                    v.setEnabled(value != 0);
                    rec.setDirty(AndroidViewTypes.DIRTY_ENABLED, value == 0);
                    if (rec.scrollView != null) {
                        rec.scrollView.setEnabled(value != 0);
                    }
                }
                AndroidViewChromeStyle.applyWave3Accessibility(profile, rec);
                break;
            case AmProtocol.PROP_CLIP:
                if (rec.scrollView != null) {
                    rec.scrollView.pinViewportClip();
                } else if (v instanceof ViewGroup) {
                    boolean clip = (value != 0);
                    ((ViewGroup) v).setClipChildren(clip);
                    ((ViewGroup) v).setClipToPadding(clip);
                    rec.setDirty(AndroidViewTypes.DIRTY_GROUP_CLIP, clip);
                    /* Skip when a rounded chrome clip or an applied clip radius already owns the outline. */
                    int ca = TextMeasureCache.clipPlan(rec.state, value,
                        (rec.dirtyFlags & AndroidViewTypes.DIRTY_OUTLINE) != 0 ? 1 : 0);
                    if (ca == 1) {
                        v.setOutlineProvider(ViewOutlineProvider.BOUNDS);
                        v.setClipToOutline(true);
                        rec.dirtyFlags |= AndroidViewTypes.DIRTY_OUTLINE;
                    } else if (ca == 2) {
                        // Disabling clipping leaves the outline in place for shadows until recycle.
                        v.setClipToOutline(false);
                    }
                }
                break;
            case AmProtocol.PROP_TEXT_REV:
                /* Stage pendingRev and flush once paired with pendingText. */
                if (rec.textField != null && v instanceof EditText) {
                    AndroidViewChromeStyle.stageTextPair((EditText) v, rec.textField, 0, value);
                }
                break;
            case AmProtocol.PROP_MAX_LINES:
                AndroidViewTypes.applyTypo(v, 14, (int) TextMeasureCache.colorMathOp(8, value, 0), scaledDensity);
                break;
            case AmProtocol.PROP_TEXT_ALIGN:
                AndroidViewTypes.applyTypo(v, 15, (int) TextMeasureCache.colorMathOp(9, value, 0), scaledDensity);
                break;
            case AmProtocol.PROP_SCROLL_CONTENT_H:
                if (rec.scrollView != null && rec.scrollView.hostOp(4, value, rec.scrollView.getWidth(), 0L) == 1) {
                    rec.scrollView.applySurfaceBounds();
                }
                break;
            case AmProtocol.PROP_IMAGE_FIT: {
                TextMeasureCache.propIntOp(rec.state, propId, value, 0, propOut);
                if (v instanceof ImageView && !rec.isIcon) {
                    int stCode = (int) propOut[0];
                    ((ImageView) v).setScaleType(stCode == 1 ? ImageView.ScaleType.CENTER_CROP
                        : (stCode == 2 ? ImageView.ScaleType.FIT_XY : ImageView.ScaleType.FIT_CENTER));
                }
                break;
            }
            case AmProtocol.PROP_IMAGE_ASPECT_Q4:
            case AmProtocol.PROP_REFRESHING:
            case AmProtocol.PROP_NAV_TRANSITION:
            case AmProtocol.PROP_A11Y_TRAITS:
            case AmProtocol.PROP_SCALE_Q8:
            case AmProtocol.PROP_TRANSLATE_X_Q4:
            case AmProtocol.PROP_TRANSLATE_Y_Q4:
            case AmProtocol.PROP_ROTATE_Q4:
            case AmProtocol.PROP_ANIM_DURATION_MS:
            case AmProtocol.PROP_ANIM_CURVE:
            case AmProtocol.PROP_SHEET_DETENT: {
                int act = TextMeasureCache.propIntOp(rec.state, propId, value, 0, null);
                if ((act & 64) != 0) {
                    AndroidViewChromeStyle.updateRefreshSpinner(context, rec, q4ToPx(24 * 16));
                }
                if ((act & 8) != 0) {
                    AndroidViewChromeStyle.applyWave3Accessibility(profile, rec);
                }
                if ((act & 4) != 0) {
                    AndroidViewChromeStyle.applyCompositorTransform(rec, density);
                }
                break;
            }
            case AmProtocol.PROP_INPUT_TYPE:
                if (v instanceof EditText) {
                    EditText et = (EditText) v;
                    TextMeasureCache.propIntOp(rec.state, propId, value, et.getInputType(), propOut);
                    int it = (int) propOut[0];
                    if (et.getInputType() != it) {
                        int s0 = et.getSelectionStart();
                        int s1 = et.getSelectionEnd();
                        TextFieldState st = rec.textField;
                        boolean prevSup = st != null && st.suppressCallback;
                        if (st != null) {
                            st.suppressCallback = true;
                        }
                        try {
                            et.setInputType(it);
                        } finally {
                            if (st != null) {
                                st.suppressCallback = prevSup;
                            }
                        }
                        int n = et.getText().length();
                        if (s0 >= 0 && s1 >= 0) {
                            et.setSelection(Math.min(s0, n), Math.min(s1, n));
                        }
                    }
                }
                break;
            case AmProtocol.PROP_RETURN_KEY:
                if (v instanceof EditText) {
                    TextMeasureCache.propIntOp(rec.state, propId, value, 0, propOut);
                    ((EditText) v).setImeOptions((int) propOut[0]);
                }
                break;
            case AmProtocol.PROP_FOCUSED:
                if (v instanceof EditText) {
                    final TextFieldState st = rec.textField;
                    if (st != null) st.desiredFocused = (value != 0);
                    if (value != 0) {
                        if (v.isAttachedToWindow()) {
                            if (!v.isFocused()) v.requestFocus();
                        } else {
                            v.post(() -> {
                                if ((st == null || st.desiredFocused) && v.isAttachedToWindow() && !v.isFocused()) {
                                    v.requestFocus();
                                }
                            });
                        }
                    } else if (v.isFocused()) {
                        v.clearFocus();
                    }
                }
                break;
            default:
                break;
        }
    }

    @Override
    public void setPropString(long id, int propId, String value) {
        checkUiThread();
        NodeRecord rec = nodes.get(id);
        if (rec == null) {
            return;
        }
        View v = rec.view;
        String text = (value != null) ? value : "";
        switch (propId) {
            case AmProtocol.PROP_TEXT:
                if (v instanceof EditText) {
                    EditText et = (EditText) v;
                    if (rec.textField != null) {
                        /* Sol H-7: stage pendingText and flush once paired with pendingRev. */
                        rec.textField.pendingText = text;
                        AndroidViewChromeStyle.stageTextPair(et, rec.textField, 1, 0L);
                    } else {
                        et.setText(text);
                    }
                } else if (v instanceof TextView) {
                    AndroidViewTypes.applyTextDeduplicated((TextView) v, text);
                }
                break;
            case AmProtocol.PROP_PLACEHOLDER:
                if (v instanceof EditText) {
                    ((EditText) v).setHint(text);
                }
                break;
            case AmProtocol.PROP_ASSET_ID:
                rec.assetId = text;
                if (v instanceof ImageView && text.startsWith("icon:")) {
                    ImageView iv = (ImageView) v;
                    resetBundledAsset(id, rec);
                    rec.isIcon = true;
                    int resId = resolveDrawableId(text, true);
                    iv.setScaleType(ImageView.ScaleType.FIT_CENTER);
                    if (resId != 0) AndroidViewTypes.setNodeImageResource(rec, resId);
                    if (rec.hasFgColor) AndroidViewTypes.setNodeImageTint(rec, ColorStateList.valueOf(rec.fgColorArgb));
                    if (inTintedChrome(rec)) {
                        chromeDirty = true;
                    }
                } else if (profile == AmProtocol.PROFILE_WAVE3_V1 && rec.kind == AmProtocol.VIEW_IMAGE) {
                    pendingAssetNodes.remove(id);
                    TextMeasureCache.assetOp(rec.state, 1, 1, 0, 0f);
                    rec.isIcon = false;
                    AndroidViewTypes.setNodeImageTint(rec, null);
                    stageNodeImageCandidate(rec);
                } else if (v instanceof ImageView) {
                    ImageView iv = (ImageView) v;
                    rec.isIcon = false;
                    AndroidViewTypes.setNodeImageTint(rec, null);
                    if (!rec.hasFlag(TextMeasureCache.NF_HAS_IMAGE_FIT)) {
                        iv.setScaleType(ImageView.ScaleType.CENTER_CROP);
                    }
                    if (text.isEmpty()) {
                        resetBundledAsset(id, rec);
                        AndroidViewTypes.clearNodeImage(rec);
                    } else {
                        /* Preserve deterministic drawable-resource-first precedence; drawableIdCache
                         * caches misses as 0 in O(1) (1024 entries), avoiding repeated JNI scans. */
                        int resId = resolveDrawableId(text, false);
                        if (resId != 0) {
                            resetBundledAsset(id, rec);
                            AndroidViewTypes.setNodeImageResource(rec, resId);
                        } else if (applyBatchDepth > 0) {
                            /* Defer until endApplyBatch() so OP_SET_FRAME populates true view bounds
                             * before computeAssetBucketPx() chooses the downsampling bucket. */
                            rec.imageRequestGen = imageLoader.nextRequestGen();
                            int same = text.equals(rec.loadedAssetId) ? 1 : 0;
                            if (TextMeasureCache.assetOp(rec.state, 3, same, 0, 0f) > 0) rec.loadedAssetId = "";
                            pendingAssetNodes.add(id);
                        } else {
                            loadBundledAssetAsync(id, rec, text);
                        }
                    }
                    if (applyBatchDepth > 0) markBackgroundDirty(id, rec);
                    else AndroidViewChromeStyle.applyRoundedClip(rec, viewPool);
                }
                break;
            case AmProtocol.PROP_IMAGE_URI:
                rec.imageUri = text;
                stageNodeImageCandidate(rec);
                break;
            case AmProtocol.PROP_IMAGE_PLACEHOLDER:
                rec.imagePlaceholder = text;
                if (rec.committedImageKey == null && !rec.isIcon
                        && (rec.loadedAssetId == null || rec.loadedAssetId.isEmpty())) {
                    applyImagePlaceholderIfReady(rec);
                }
                break;
            case AmProtocol.PROP_A11Y_LABEL:
                rec.a11yLabel = text;
                if (profile == AmProtocol.PROFILE_WAVE3_V1) {
                    AndroidViewChromeStyle.applyWave3Accessibility(profile, rec);
                } else {
                    AndroidViewTypes.semanticView(rec).setContentDescription(text);
                    rec.dirtyFlags |= AndroidViewTypes.DIRTY_DESCRIPTION;
                }
                break;
            case AmProtocol.PROP_A11Y_ROLE:
                rec.a11yRole = text;
                applyChromeRole(id, rec, text);
                if (!text.startsWith("chrome:")) {
                    if (profile == AmProtocol.PROFILE_WAVE3_V1) {
                        AndroidViewChromeStyle.applyWave3Accessibility(profile, rec);
                    } else if (("progress".equalsIgnoreCase(text) || "progressbar".equalsIgnoreCase(text))
                            && v instanceof AlienLayoutViewGroup) {
                        AlienLayoutViewGroup box = (AlienLayoutViewGroup) v;
                        if (box.getChildCount() == 0) {
                            ProgressBar pb = new ProgressBar(context, null, android.R.attr.progressBarStyleHorizontal);
                            pb.setIndeterminate(true);
                            box.addView(pb, new ViewGroup.LayoutParams(
                                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
                            rec.setFlag(TextMeasureCache.NF_HAS_SYNTH_CHILD, true);
                        }
                    }
                }
                break;
            case AmProtocol.PROP_TEST_ID:
                AndroidViewTypes.semanticView(rec).setTag(text);
                rec.dirtyFlags |= AndroidViewTypes.DIRTY_TAG;
                break;
            case AmProtocol.PROP_NATIVE_KIND:
                if (rec.kind == AmProtocol.VIEW_NATIVE) {
                    rec.nativeKind = text;
                    rec.mountGen = ++nextMountGen;
                    mountNativeHostedViewIfReady(id, rec);
                }
                break;
            case AmProtocol.PROP_NATIVE_CONFIG:
                if (rec.kind == AmProtocol.VIEW_NATIVE) {
                    rec.nativeConfig = text;
                    if (rec.hasFlag(TextMeasureCache.NF_NATIVE_MOUNTED) && rec.nativeHostedView != null) {
                        AlienNativeRegistries.NativeViewFactory<View> f = nativeViewRegistry.get(rec.nativeKind);
                        if (f != null) {
                            try { f.updateConfig(rec.nativeHostedView, text); }
                            catch (RuntimeException ignored) { destroyNativeHostedView(rec); }
                        }
                    }
                }
                break;
            default:
                break;
        }
    }

    @Override
    public void unsetProp(long id, int propId) {
        checkUiThread();
        NodeRecord rec = nodes.get(id);
        if (rec == null) return;
        /* 1 = styled scalar (BG/BORDER/RADIUS/Z/NAV_TRANSITION), 2 = string prop, 0 = other. */
        long propClass = TextMeasureCache.colorMathOp(10, propId, 0);
        if (propClass == 1L) {
            int act = TextMeasureCache.propIntOp(rec.state, -propId, 0, 0, propOut);
            boolean resetElev = propOut[1] != 0L;
            if ((act & 1) != 0) {
                markBackgroundDirty(id, rec);
            }
            if ((act & 32) != 0) {
                View v = rec.view;
                PooledButton pb = (v instanceof PooledButton) ? (PooledButton) v : null;
                v.setTranslationZ(pb != null ? pb.defaultTranslationZ : 0f);
                if (resetElev) {
                    v.setElevation(pb != null ? pb.defaultElevation : 0f);
                }
                AndroidViewChromeStyle.updateZDirty(rec);
            }
        } else if (AmProtocol.isProfileI32Prop(profile, propId)) {
            setPropInt(id, propId, AmProtocol.i32PropDefault(propId));
        } else if (propClass == 2L) {
            setPropString(id, propId, "");
        } else if (propId == AmProtocol.PROP_TEST_ID && (rec.dirtyFlags & AndroidViewTypes.DIRTY_TAG) != 0) {
            AndroidViewTypes.semanticView(rec).setTag(null);
            rec.dirtyFlags &= ~AndroidViewTypes.DIRTY_TAG;
        }
    }

    @Override
    public void bindEvent(final long id, int eventKind, final long handlerId, final long viewEpoch) {
        checkUiThread();
        NodeRecord rec = nodes.get(id);
        if (rec == null) return;
        View v = rec.view;
        switch (eventKind) {
            case AmProtocol.EV_TAP: {
                View tapTarget = AndroidViewTypes.semanticView(rec);
                rec.setFlag(TextMeasureCache.NF_HAS_BOUND_TAP, handlerId != 0L);
                if (handlerId != 0L) {
                    final long boundIncarnation = rec.incarnation;
                    final View boundView = rec.view;
                    tapTarget.setOnClickListener(new View.OnClickListener() {
                        @Override
                        public void onClick(View view) {
                            if (tapListener != null) {
                                tapListener.onTap(id, handlerId, viewEpoch);
                            }
                            NodeRecord cur = nodes.get(id);
                            if (cur == rec && cur.incarnation == boundIncarnation
                                    && cur.view == boundView && ValueAnimator.areAnimatorsEnabled()
                                    && TextMeasureCache.xformOp(cur.state, 2,
                                        cur.transformAnimator != null ? 1 : 0, 0, 0, 0, 0, null) != 0) {
                                AndroidViewChromeStyle.startFeedbackScale(cur, 0.94f, 180L);
                            }
                        }
                    });
                } else {
                    tapTarget.setOnClickListener(null);
                    tapTarget.setClickable(false);
                }
                rec.setDirty(AndroidViewTypes.DIRTY_TAP, handlerId != 0L
                    || (tapTarget instanceof PooledButton && ((PooledButton) tapTarget).defaultClickable));
                if (rec.textField != null) {
                    TextMeasureCache.textRevOp(rec.textField.rev, 3, 1, handlerId, viewEpoch);
                }
                AndroidViewChromeStyle.applyWave3Accessibility(profile, rec);
                break;
            }
            case AmProtocol.EV_LONG_PRESS:
            case AmProtocol.EV_SWIPE:
            case AmProtocol.EV_REFRESH:
            case AmProtocol.EV_DISMISS_MODAL: {
                /* am_sdk_s_gesture_op 1: 2 = dismiss stored, else 1 iff any gesture handler is still bound. */
                int bound = TextMeasureCache.gestureOp(rec.binds, 1, eventKind, handlerId, viewEpoch, 0L, 0L, null);
                if (bound == 0 || bound == 1) {
                    AndroidViewChromeStyle.updateWave3GestureTouchListener(id, rec, bound == 1, gestureHost);
                }
                break;
            }
            case AmProtocol.EV_SCROLL: {
                AlienScrollView sv = rec.scrollView;
                if (sv != null) {
                    sv.scrollHandlerId = handlerId;
                    sv.scrollViewEpoch = viewEpoch;
                    sv.bindIncarnation = ++nextScrollBindIncarnation;
                }
                break;
            }
            case AmProtocol.EV_TEXT_CHANGE: {
                /* Stores the change binding; the field is enabled iff PROP_ENABLED and a handler is bound. */
                int enabled = (rec.textField != null)
                    ? TextMeasureCache.textRevOp(rec.textField.rev, 3, 0, handlerId, viewEpoch) : -1;
                if (enabled >= 0 && v instanceof EditText) {
                    v.setEnabled(enabled == 1);
                }
                break;
            }
            case AmProtocol.EV_TOGGLE: {
                rec.setFlag(TextMeasureCache.NF_HAS_BOUND_TOGGLE, handlerId != 0L);
                ToggleState ts = rec.toggle;
                if (ts != null) {
                    ts.handlerId = handlerId;
                    ts.viewEpoch = viewEpoch;
                }
                AndroidViewChromeStyle.applyWave3Accessibility(profile, rec);
                break;
            }
            default:
                break;
        }
    }

    /**
     * Measures text using Android StaticLayout + TextPaint metrics scaled by
     * Configuration.fontScale / scaledDensity matching TextView/Button rendering.
     * Reports non-negative width and height in q4 dp clamped to AM_Q4_COORD_MAX.
     */
    @Override
    public MeasuredSize measureText(int fontId, int fontWeight, int fontSizeQ4,
                                    int maxWidthQ4, int maxLines, String text) {
        checkUiThread();
        int fs = (fontSizeQ4 > 0) ? fontSizeQ4 : DEFAULT_FONT_SIZE_Q4;
        boolean bold = (fontWeight >= 600);
        String s = (text != null) ? text : "";
        int sizeAndWeight = (fs << 1) | (bold ? 1 : 0);
        boolean cacheable = s.length() <= 160 && fs < (1 << 30);
        int hash = 0;
        if (cacheable) {
            hash = TextMeasureCache.hash(fontId, sizeAndWeight, maxWidthQ4, maxLines, s);
            MeasuredSize hit = measureTextCache.get(hash, fontId, sizeAndWeight, maxWidthQ4, maxLines, s);
            if (hit != null) return hit;
        }
        MeasuredSize result = measureTextUncached(fs, bold, maxWidthQ4, maxLines, s);
        if (cacheable) measureTextCache.put(hash, fontId, sizeAndWeight, maxWidthQ4, maxLines, s, result);
        return result;
    }

    private MeasuredSize measureTextUncached(int fs, boolean bold, int maxWidthQ4, int maxLines, String s) {
        TextPaint paint = measurePaint;
        if (fs != cachedFmFontSizeQ4 || bold != cachedFmBold
                || Float.compare(scaledDensity, cachedFmScaledDensity) != 0) {
            paint.setTextSize(fontQ4ToPx(fs));
            paint.setTypeface(bold ? Typeface.DEFAULT_BOLD : Typeface.DEFAULT);
            paint.getFontMetricsInt(cachedFm);
            cachedSingleLineHeightPx = Math.max(0, cachedFm.bottom - cachedFm.top);
            cachedFmFontSizeQ4 = fs;
            cachedFmBold = bold;
            cachedFmScaledDensity = scaledDensity;
        }
        int maxPx = (maxWidthQ4 > 0) ? Math.max(1, q4ToPx(maxWidthQ4)) : Integer.MAX_VALUE;
        if (s.isEmpty()) {
            return measuredQ4(0, cachedSingleLineHeightPx, 0);
        }
        if (TextMeasureCache.isSimpleSingleLineLtr(s)) {
            int desiredPx = (int) Math.ceil(paint.measureText(s));
            if (desiredPx <= maxPx) {
                return measuredQ4(Math.max(1, desiredPx), cachedSingleLineHeightPx, maxWidthQ4);
            }
        }
        int desiredPx = (int) Math.ceil(Layout.getDesiredWidth(s, paint));
        int layoutWidthPx = Math.min(maxPx, Math.max(1, desiredPx));
        StaticLayout layout = StaticLayout.Builder
            .obtain(s, 0, s.length(), paint, layoutWidthPx)
            .setAlignment(Layout.Alignment.ALIGN_NORMAL)
            .setIncludePad(true)
            .setMaxLines(maxLines == 0 ? Integer.MAX_VALUE : maxLines)
            .build();
        return measuredQ4(layoutWidthPx, layout.getHeight(), maxWidthQ4);
    }

    /** Width (capped at maxWidthQ4 when positive) and height px -> clamped q4 in one am_sdk_s_measured_q4 call. */
    private MeasuredSize measuredQ4(int wPx, int hPx, int maxWidthQ4) {
        long p = TextMeasureCache.scalarOp(7, wPx, hPx, maxWidthQ4, Float.floatToRawIntBits(density), 0);
        return new MeasuredSize((int) p, (int) (p >>> 32));
    }

    @Override
    public void clearAll() {
        checkUiThread();
        /* Match original teardown order: cancel nav overlay and clear pending focus BEFORE
         * retiring nodes or removing views from mainLayer (which can trigger detach callbacks). */
        modalPresenter.onCandidateAborted();
        int cap = nodes.capacity();
        for (int i = 0; i < cap; i++) {
            if (!nodes.isSlotOccupied(i)) continue;
            retireNode(nodes.valueAt(i));
        }
        dirtyImageCount = 0;
        applyBatchDepth = 0;
        dirtyBackgroundNodes.clear();
        pendingAssetNodes.clear();
        tintedChromeNodes.clear();
        mainLayer.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_AUTO);
        mainLayer.removeAllViews();
        modalPresenter.clearModalStack();
        nodes.clear();
        viewToNode.clear();
        committedImageRefCounts.clear();
        clearViewPools();
        activeRootId = 0L;
    }

    public long getActiveRootId() {
        return activeRootId;
    }

    public int getCurrentModalDepth() {
        return modalPresenter.getCurrentModalDepth();
    }
}
