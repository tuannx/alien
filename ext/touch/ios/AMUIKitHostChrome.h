/* AMUIKitHostChrome.h -- SF Symbols, image cache, semantic chrome & frame helpers.
 * Internal implementation fragment included only by AMUIKitHost.m. */

/* AMUIKitNode.chromeBits layout produced by the Typed Alien-S am_uikit_s_chrome_bits leaf. */
enum { AMC_ID_MASK = 0xFF, AMC_OWNS_BG = 0x100, AMC_OWNS_BORDER = 0x200, AMC_TINTED = 0x400,
       AMC_NO_CLIP = 0x800, AMC_TAP_POP = 0x1000 };
/* Role ids: chrome:root, chrome:nav, chrome:tabbar, chrome:glass_pill, chrome:tab_active, chrome:chip,
 * chrome:chip_active, chrome:action_btn, chrome:fab, chrome:card, chrome:heart_burst. */
enum { AMC_ROOT = 1, AMC_NAV, AMC_TABBAR, AMC_GLASS_PILL, AMC_TAB_ACTIVE, AMC_CHIP, AMC_CHIP_ACTIVE,
       AMC_ACTION_BTN, AMC_FAB, AMC_CARD, AMC_HEART_BURST };
/* am_uikit_s_chrome_style flags above the bg / border / shadow color codes (bits 0, 3, 6) and blur style (bit 9). */
enum { AMS_BORDER_W = 0x800, AMS_SHADOW = 0x1000, AMS_RADIUS = 0x2000, AMS_CONTINUOUS = 0x4000, AMS_NO_CLIP = 0x8000,
       AMS_SYNC = 0x10000 };
#define CHROME_ID(n) ((n).chromeBits & AMC_ID_MASK)
_Static_assert(AMC_NAV == 2 && AMC_TABBAR == 3, "am_uikit_s_chrome_frame role ids");

/* Cached (font, attributes) bag for one (fid, fw, fs) tuple, keyed (fid << 48) | ((u16)fw << 32) | (u32)fs with zero
 * collisions. Main-thread only (ui_measure, applyFont); Dynamic Type flushes the NSCache, a nil cache still builds. */
static NSDictionary<NSAttributedStringKey, id> *measureAttrsFor(AMUIKitViewController *vc, uint16_t fid, int32_t fw,
                                                                 int32_t fs) {
  NSNumber *key = @(((uint64_t)fid << 48) | ((uint64_t)(uint16_t)fw << 32) | (uint32_t)fs);
  NSDictionary<NSAttributedStringKey, id> *attrs = [vc.measureAttrCache objectForKey:key];
  if (attrs) return attrs;
  CGFloat scaled = [[UIFontMetrics defaultMetrics] scaledValueForValue:pt(fs)];
  attrs = @{NSFontAttributeName : [UIFont systemFontOfSize:scaled weight:weight(fw)]};
  [vc.measureAttrCache setObject:attrs forKey:key];
  return attrs;
}

static void applyFont(AMUIKitViewController *vc, AMUIKitNode *n) {
  UIFont *f = measureAttrsFor(vc, 0, PS_VAL(n, AM_PROP_FONT_WEIGHT),
                              PS_VAL(n, AM_PROP_FONT_SIZE_Q4))[NSFontAttributeName];
  int64_t s = am_uikit_s_view_slot(n.kind, 0, 3); /* Typed Alien-S: 1 button title label, 2 label, 3 text field */
  UILabel *lb = s == 2 ? (UILabel *)n.view : s == 1 ? ((UIButton *)n.view).titleLabel : nil;
  UITextField *tf = s == 3 ? (UITextField *)n.view : nil;
  if (lb && lb.font != f)
    lb.font = f;
  if (tf && tf.font != f)
    tf.font = f;
}

static NSCache<NSString *, UIImage *> *photoAssetCache(void) {
  static NSCache<NSString *, UIImage *> *cache = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    cache = [NSCache new];
    cache.countLimit = 256;
    cache.totalCostLimit = 64 * 1024 * 1024;
  });
  return cache;
}

/* Template SF Symbol of an AlienTouch `icon:` name via the Typed Alien-S am_uikit_s_sf_symbol AM_SF_TAB (20 / 68 pt
 * burst, Semibold `.fill` else Medium; unknown names pass through, over-long or unencodable ones resolve to nil),
 * cached under "sf:<symbol>:<pt>:<weight>" in a main-thread cache disjoint from photoAssetCache() bundle asset IDs. */
static UIImage *sfTemplate(NSString *icon, BOOL burst) {
  static NSCache<NSString *, UIImage *> *sfCache = nil;
  if (!sfCache) {
    sfCache = [[NSCache alloc] init];
    sfCache.countLimit = 64;
  }
  NSData *d = [icon dataUsingEncoding:NSUTF8StringEncoding];
  uint8_t kb[160];
  int64_t r = d ? am_uikit_s_sf_symbol(d.bytes, (int64_t)d.length, burst ? 1 : 0, kb, (int64_t)sizeof kb) : -1;
  NSString *key = r > 0 ? [[NSString alloc] initWithBytes:kb length:(NSUInteger)(r & 255) encoding:NSUTF8StringEncoding]
                        : nil;
  UIImage *tmpl = key ? [sfCache objectForKey:key] : nil;
  if (tmpl || !key) return tmpl;
  NSString *sf = [[NSString alloc] initWithBytes:kb + 3 length:(NSUInteger)((r >> 8) & 255)
                                        encoding:NSUTF8StringEncoding];
  UIImageSymbolConfiguration *cfg =
      [UIImageSymbolConfiguration configurationWithPointSize:(CGFloat)(r >> 24)
                                                      weight:(UIImageSymbolWeight)((r >> 16) & 255)];
  tmpl = [[UIImage systemImageNamed:sf withConfiguration:cfg]
      imageWithRenderingMode:UIImageRenderingModeAlwaysTemplate];
  if (tmpl) [sfCache setObject:tmpl forKey:key];
  return tmpl;
}

static NSOperationQueue *photoDecodeQueue(void) {
  static NSOperationQueue *q = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    q = [NSOperationQueue new];
    q.name = @"com.alien.touch.photo_decode";
    q.qualityOfService = NSQualityOfServiceUserInitiated;
    q.maxConcurrentOperationCount = 4;
  });
  return q;
}

/* photoAssetCache() insert costed by the Typed Alien-S decoded-bitmap size (w * h * scale^2 * 4 B, >= 1). */
static void cachePhoto(UIImage *img, NSString *key) {
  int64_t cost = am_uikit_s_img_cost(img.size.width, img.size.height, img.scale);
  [photoAssetCache() setObject:img forKey:key cost:(NSUInteger)cost];
}

/* iOS 15+ pre-decoded display bitmap off the main thread (falls back to the raw image). */
static UIImage *preparedForDisplay(UIImage *raw) {
  if (@available(iOS 15.0, *)) {
    UIImage *prep = [raw imageByPreparingForDisplay];
    if (prep) return prep;
  }
  return raw;
}

static dispatch_queue_t photoPrefetchQueue(void) {
  static dispatch_queue_t q = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    dispatch_queue_attr_t attr = dispatch_queue_attr_make_with_qos_class(
        DISPATCH_QUEUE_SERIAL, QOS_CLASS_UTILITY, 0);
    q = dispatch_queue_create("com.alien.touch.photo_prefetch", attr);
  });
  return q;
}

/* Pre-decode upcoming bundled photo_NNN assets off the main thread on image transitions/cache misses
 * so 120 Hz LazyList scroll turns hit warm decoded bitmaps in photoAssetCache(). Coalesces repeated
 * calls for the same base index and remembers only missing bundle keys so evicted valid photos can
 * always be re-prefetched cleanly. */
static void prefetchBundledPhotoSiblings(NSString *assetId) {
  if (assetId.length < 7 || assetId.length > 15 || ![assetId hasPrefix:@"photo_"]) return; /* O(1), 0 alloc */
  NSData *ad = [assetId dataUsingEncoding:NSUTF8StringEncoding];
  int64_t pk = am_uikit_s_photo_key(ad.bytes, (int64_t)ad.length); /* photo_<1..9 digits> */
  if (pk < 0) return;
  NSInteger baseIdx = (NSInteger)(pk & 0xFFFFFFFF);
  static NSInteger lastPrefetchedBase = -1;
  if (baseIdx == lastPrefetchedBase) return;
  lastPrefetchedBase = baseIdx;
  NSCache<NSString *, UIImage *> *cache = photoAssetCache();
  static NSMutableSet<NSString *> *missingKeys = nil;
  dispatch_async(photoPrefetchQueue(), ^{
    if (!missingKeys) missingKeys = [NSMutableSet setWithCapacity:16];
    for (int64_t off = 1; off <= 3; ++off) {
      uint8_t kb[24]; /* Typed Alien-S: photo_<base + off>, keeping the zero-padded digit count of assetId */
      int64_t kl = am_uikit_s_photo_next(pk, off, kb, (int64_t)sizeof(kb));
      NSString *key = kl > 0 ? [[NSString alloc] initWithBytes:kb length:(NSUInteger)kl encoding:NSASCIIStringEncoding]
                             : nil;
      if (!key || [cache objectForKey:key] || [missingKeys containsObject:key]) continue;
      NSString *bp = [[NSBundle mainBundle] pathForResource:key ofType:@"jpg"];
      if (!bp) bp = [[NSBundle mainBundle] pathForResource:key ofType:@"png"];
      UIImage *raw = bp ? [UIImage imageWithContentsOfFile:bp] : nil;
      if (!raw) {
        if (missingKeys.count < 256) [missingKeys addObject:key];
        continue;
      }
      cachePhoto(preparedForDisplay(raw), key);
    }
  });
}

/* Tint of a tinted (AMC_TINTED) chrome role: systemBlue for AMC_TAB_ACTIVE, white for AMC_CHIP_ACTIVE, else nil. */
static UIColor *chromeTintFor(AMUIKitNode *n) {
  return CHROME_ID(n) == AMC_TAB_ACTIVE ? UIColor.systemBlueColor
         : CHROME_ID(n) == AMC_CHIP_ACTIVE ? UIColor.whiteColor : nil;
}

static UIColor *activeTintedChromeColorForNode(AMUIKitNode *n) {
  AMUIKitNode *cur = n;
  while (cur != nil && !(cur.chromeBits & AMC_TINTED)) cur = cur.parent;
  return chromeTintFor(cur);
}

static void tintIOSDescendants(AMUIKitViewController *vc, UIView *v, UIColor *c);

/* Writes c (mode 0 AM_PROP_FG_RGBA: tinted chrome color ?: fgColor, walked for slots 1, 2, 4 only; 1 tint; 2
 * restore) to n's am_uikit_s_view_slot: 1 button title, 2 label, 3 field fgColor, 4 / 5 icon tint c / nil; -> slot. */
static int64_t setNodeFg(AMUIKitNode *n, UIColor *c, int64_t mode) {
  int64_t s = am_uikit_s_view_slot(n.kind, n.isIcon, mode);
  c = mode == 0 && (s == 1 || s == 2 || s == 4) ? activeTintedChromeColorForNode(n) ?: n.fgColor : c;
  if (s == 1)
    [(UIButton *)n.view setTitleColor:c forState:UIControlStateNormal];
  else if (s == 2)
    ((UILabel *)n.view).textColor = c;
  else if (s == 3)
    ((UITextField *)n.view).textColor = n.fgColor;
  else if (s == 4 || s == 5)
    ((UIImageView *)n.view).tintColor = s == 4 ? c : nil;
  return s;
}

/* Tinted chrome color on n itself (images: icons only), else on its subview tree. */
static void applyTintedChromeColor(AMUIKitViewController *vc, AMUIKitNode *n, UIColor *c) {
  if (setNodeFg(n, c, 1) == 0)
    tintIOSDescendants(vc, n.view, c);
}

static void syncChromeLayout(AMUIKitViewController *vc, AMUIKitNode *n) {
  if (!n.chromeTinted && (n.chromeBits & AMC_TINTED)) {
    applyTintedChromeColor(vc, n, chromeTintFor(n));
    n.chromeTinted = YES;
  }
  if (!n.blurView)
    return;
  CGRect b = n.view.bounds;
  UIEdgeInsets sa = vc.viewIfLoaded ? vc.view.safeAreaInsets : UIEdgeInsetsZero;
  /* Typed Alien-S: nav grows under the safe top; tabbar is an iOS 26 Liquid Glass floating capsule when tall
   * enough (3, io[4] = radius), else full safe-bottom chrome. */
  double io[6] = {b.origin.x, b.origin.y, b.size.width, b.size.height, sa.top, sa.bottom};
  if (am_uikit_s_chrome_frame(CHROME_ID(n), io) == 3) {
    n.blurView.layer.cornerRadius = io[4];
    if (@available(iOS 13.0, *))
      n.blurView.layer.cornerCurve = kCACornerCurveContinuous;
    n.blurView.clipsToBounds = YES;
    n.blurView.layer.borderWidth = 0.5;
    n.blurView.layer.borderColor = [[UIColor separatorColor] colorWithAlphaComponent:0.35].CGColor;
  }
  n.blurView.frame = CGRectMake(io[0], io[1], io[2], io[3]);
  if (CHROME_ID(n) == AMC_GLASS_PILL) {
    n.blurView.layer.cornerRadius = n.view.layer.cornerRadius;
    n.blurView.clipsToBounds = YES;
  }
}


static void tintIOSDescendants(AMUIKitViewController *vc, UIView *v, UIColor *c) {
  for (UIView *sub in v.subviews) {
    AMUIKitNode *cn = nodeForView(vc, sub);
    if (cn && (cn.chromeBits & AMC_TINTED))
      continue;
    if ([sub isKindOfClass:[UIButton class]]) {
      [(UIButton *)sub setTitleColor:c forState:UIControlStateNormal];
      continue;
    }
    if ([sub isKindOfClass:[UIImageView class]] && (!cn || cn.isIcon)) {
      sub.tintColor = c;
    } else if ([sub isKindOfClass:[UILabel class]]) {
      ((UILabel *)sub).textColor = c;
    }
    tintIOSDescendants(vc, sub, c);
  }
}

/* Restore n's own committed fg color (button title, label text, icon tint); NO for non-colored kinds. */
static BOOL restoreNodeColor(AMUIKitNode *n) {
  return setNodeFg(n, PS_HAS(n, AM_PROP_FG_RGBA) ? n.fgColor : UIColor.labelColor, 2) != 0;
}

static void restoreIOSDescendantColors(AMUIKitViewController *vc, UIView *v) {
  for (UIView *sub in v.subviews) {
    AMUIKitNode *cn = nodeForView(vc, sub);
    if (cn && ((cn.chromeBits & AMC_TINTED) || (restoreNodeColor(cn) && cn.kind == AM_VIEW_BUTTON)))
      continue;
    restoreIOSDescendantColors(vc, sub);
  }
}

/* am_uikit_s_chrome_style color codes: 1 clear, 2 systemBlue, 3 secondarySystemFill, 4 white, 5 separator, 6 black. */
static UIColor *chromeColor(int64_t code, double alpha) {
  UIColor *c = code == 1 ? UIColor.clearColor : code == 2 ? UIColor.systemBlueColor
               : code == 3 ? UIColor.secondarySystemFillColor : code == 4 ? UIColor.whiteColor
               : code == 5 ? UIColor.separatorColor : UIColor.blackColor;
  return alpha < 1.0 ? [c colorWithAlphaComponent:alpha] : c;
}

/* Typed Alien-S semantic style of n's chrome role (dark picks the card variant): blur views are created once,
 * tinted roles recolor their own subtree and blur-backed roles resync their layout last. */
static void applyChromeStyle(AMUIKitViewController *vc, AMUIKitNode *n, BOOL dark) {
  double s[7];
  int64_t f = am_uikit_s_chrome_style(CHROME_ID(n), dark ? 1 : 0, s);
  if (f < 0) return;
  UIView *v = n.view;
  CALayer *ly = v.layer;
  if (f & AMS_NO_CLIP) v.clipsToBounds = NO;
  if (f & 7) v.backgroundColor = chromeColor(f & 7, s[0]);
  if (f & AMS_BORDER_W) ly.borderWidth = s[1];
  if ((f >> 3) & 7) ly.borderColor = chromeColor((f >> 3) & 7, s[2]).CGColor;
  if ((f >> 6) & 7) {
    ly.shadowColor = chromeColor((f >> 6) & 7, 1.0).CGColor;
    ly.shadowRadius = s[4];
    ly.shadowOffset = CGSizeMake(0, s[5]);
  }
  if (f & AMS_SHADOW) ly.shadowOpacity = (float)s[3];
  if (f & AMS_RADIUS) ly.cornerRadius = s[6];
  if (@available(iOS 13.0, *)) {
    if (f & AMS_CONTINUOUS) ly.cornerCurve = kCACornerCurveContinuous;
  }
  if (((f >> 9) & 3) && !n.blurView) {
    const UIBlurEffectStyle bs[3] = {UIBlurEffectStyleSystemMaterial, UIBlurEffectStyleSystemChromeMaterial,
                                     UIBlurEffectStyleSystemUltraThinMaterialDark};
    UIBlurEffect *fx = [UIBlurEffect effectWithStyle:bs[((f >> 9) & 3) - 1]];
    UIVisualEffectView *bv = [[UIVisualEffectView alloc] initWithEffect:fx];
    bv.userInteractionEnabled = NO;
    [v insertSubview:bv atIndex:0];
    n.blurView = bv;
  }
  if (n.chromeBits & AMC_TINTED) {
    applyTintedChromeColor(vc, n, chromeTintFor(n));
    n.chromeTinted = NO;
  }
  if (f & AMS_SYNC) syncChromeLayout(vc, n);
}

static void applyChromeRootTheme(AMUIKitViewController *vc, AMUIKitNode *n, BOOL dark) {
  UIUserInterfaceStyle st = dark ? UIUserInterfaceStyleDark : UIUserInterfaceStyleLight;
  BOOL styleChanged = (vc.overrideUserInterfaceStyle != st);
  UIColor *canvas = dark ? UIColor.blackColor : UIColor.systemGroupedBackgroundColor;
  [CATransaction begin];
  [CATransaction setDisableActions:YES];
  if (styleChanged) {
    vc.themeSwitching = YES;
    vc.overrideUserInterfaceStyle = st;
    __weak AMUIKitViewController *wvc = vc;
    dispatch_async(dispatch_get_main_queue(), ^{
      AMUIKitViewController *svc = wvc;
      if (svc) {
        svc.themeSwitching = NO;
        [svc setNeedsStatusBarAppearanceUpdate];
      }
    });
  }
  vc.view.backgroundColor = canvas;
  n.view.backgroundColor = canvas;
  if (styleChanged) {
    AMUIKitNode *other;
    for (uint32_t i = 0; (other = node_map_next(&vc->_nodes, &i));) {
      if (other != n && CHROME_ID(other) == AMC_CARD) {
        applyChromeStyle(vc, other, dark);
      }
    }
  }
  [CATransaction commit];
}

static void restoreTintedChromeSubtree(AMUIKitViewController *vc, AMUIKitNode *n) {
  if (!restoreNodeColor(n)) restoreIOSDescendantColors(vc, n.view);
}

static void clearChromeRole(AMUIKitViewController *vc, AMUIKitNode *n) {
  NSString *oldRole = n.chromeRole;
  int64_t oldBits = n.chromeBits;
  if (n.blurView) {
    [n.blurView removeFromSuperview];
    n.blurView = nil;
  }
  n.chromeRole = nil;
  n.chromeBits = 0;
  n.chromeTinted = NO;
  if (!oldRole.length) return;
  UIView *v = n.view;
  v.backgroundColor = PS_HAS(n, AM_PROP_BG_RGBA) ? color(PS_VAL(n, AM_PROP_BG_RGBA)) : nil;
  v.layer.cornerRadius = PS_HAS(n, AM_PROP_RADIUS_Q4) ? pt(PS_VAL(n, AM_PROP_RADIUS_Q4)) : 0.0;
  v.layer.borderWidth = PS_HAS(n, AM_PROP_BORDER_W_Q4) ? pt(PS_VAL(n, AM_PROP_BORDER_W_Q4)) : 0.0;
  v.layer.borderColor = PS_HAS(n, AM_PROP_BORDER_RGBA) ? color(PS_VAL(n, AM_PROP_BORDER_RGBA)).CGColor : NULL;
  v.layer.shadowOpacity = 0.0f;
  v.layer.shadowRadius = 0.0;
  v.layer.shadowOffset = CGSizeZero;
  if (oldBits & AMC_TINTED) {
    UIColor *ancTint = activeTintedChromeColorForNode(n.parent);
    if (ancTint) {
      applyTintedChromeColor(vc, n, ancTint);
    } else {
      restoreTintedChromeSubtree(vc, n);
    }
  }
}

static void applyChromeRole(AMUIKitViewController *vc, AMUIKitNode *n, NSString *role) {
  BOOL sameRole = (n.chromeRole && [n.chromeRole isEqualToString:role]);
  if (!sameRole && n.chromeRole.length) {
    clearChromeRole(vc, n);
  }
  n.chromeRole = role;
  if (!sameRole) {
    /* O(1) gate before UTF-8: valid chrome:* roles are ASCII, 8..23 B (the leaf rejects anything else). */
    NSData *rd = role.length >= 8 && role.length <= 23 ? [role dataUsingEncoding:NSUTF8StringEncoding] : nil;
    n.chromeBits = am_uikit_s_chrome_bits(rd.bytes, (int64_t)rd.length);
    n.chromeTinted = NO;
  }
  applyChromeStyle(vc, n, vc.overrideUserInterfaceStyle == UIUserInterfaceStyleDark);
  if (CHROME_ID(n) == AMC_ROOT && PS_HAS(n, AM_PROP_BG_RGBA))
    applyChromeRootTheme(vc, n, am_uikit_s_rgba_dark(PS_VAL(n, AM_PROP_BG_RGBA)) != 0);
  if (CHROME_ID(n) == AMC_HEART_BURST && n.kind == AM_VIEW_IMAGE)
    ((UIImageView *)n.view).image = sfTemplate(@"heart.fill", YES); /* 68 pt Semibold template */
}

/* Normative bounds + center frame application (NEVER view.frame, ALIEN-UI-DESIGN §2.2.B). */
static void applyFrame(AMUIKitViewController *vc, AMUIKitNode *n) {
  CGRect f = n.layoutFrame;
  UIScrollView *body = n.presentationContent;
  BOOL presented = body && n.view.superview == body;
  /* Typed Alien-S: g = {bounds w, h, center x, y, body extent w, h}; presented roots shift up by the Q4 safe top. */
  double g[6] = {f.origin.x, f.origin.y, f.size.width, f.size.height, presented ? vc.view.safeAreaInsets.top : 0.0};
  (void)am_uikit_s_frame_geom(g);
  CGRect targetBounds = CGRectMake(0, 0, g[0], g[1]);
  CGPoint targetCenter = CGPointMake(g[2], g[3]);
  if (!CGRectEqualToRect(n.view.bounds, targetBounds))
    n.view.bounds = targetBounds;
  if (!CGPointEqualToPoint(n.view.center, targetCenter))
    n.view.center = targetCenter;
  syncChromeLayout(vc, n);
  if (n.kind == AM_VIEW_NATIVE && n.nativeHostedView)
    n.nativeHostedView.frame = n.view.bounds;
  n.hasAppliedInitialFrame = YES;
  if (presented && !CGSizeEqualToSize(body.contentSize, CGSizeMake(g[4], g[5])))
    body.contentSize = CGSizeMake(g[4], g[5]);
}
