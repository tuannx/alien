/* AMUIKitHostPresent.h -- Presentation stack, LazyList windowing, scroll & text measurement ops.
 * Internal implementation fragment included only by AMUIKitHost.m. */

/* Dismiss / Back / backdrop control of entry `depth`: dismissPresentation: checks the live slot (screen id, overlay
 * ancestry) and sends the committed view epoch. */
static AMUIKitDismissControl *dismissControl(AMUIKitViewController *vc, const AmIosPresentation *entry, uint32_t depth,
                                             NSString *title) {
  AMUIKitDismissControl *button = [[AMUIKitDismissControl alloc] initWithFrame:CGRectZero];
  [button setTitleColor:vc.view.tintColor forState:UIControlStateNormal];
  button.screenId = entry->screen_id;
  button.resultingDepth = depth;
  [button setTitle:title forState:UIControlStateNormal];
  [button addTarget:vc action:@selector(dismissPresentation:) forControlEvents:UIControlEventTouchUpInside];
  return button;
}

/* Keep chrome outside the clipped body. The outer scroll view exposes
 * overflow without changing the engine's viewport for any nested list. */
static UIScrollView *attachPresentedBody(AMUIKitViewController *vc, AMUIKitNode *n, UIView *card, CGRect frame) {
  UIScrollView *body = [[UIScrollView alloc] initWithFrame:frame];
  body.contentInsetAdjustmentBehavior = UIScrollViewContentInsetAdjustmentNever;
  body.scrollsToTop = NO;
  body.autoresizingMask = UIViewAutoresizingFlexibleWidth | UIViewAutoresizingFlexibleHeight;
  body.clipsToBounds = YES;
  [card addSubview:body];
  n.presentationContent = body;
  [body addSubview:n.view];
  applyFrame(vc, n);
  return body;
}

/* chrome:nav on a nav root n (never nil) or one of its children, which replaces the default nav bar. */
static BOOL nodeHasChromeNav(AMUIKitNode *n) {
  if (CHROME_ID(n) == AMC_NAV) return YES;
  for (AMUIKitNode *c in n.children) {
    if (CHROME_ID(c) == AMC_NAV) return YES;
  }
  return NO;
}

/* Typed Alien-S AM_PRES_NAV transition plan (tx 0 none, 1 fade, else slide): a push (flags 0) moves v in, a pop
 * (flags 1, | 2 while host animations are off) moves a snapshot of v out over host, and the underlay parallax-shifts
 * then springs back; a pop without an animation or a snapshot just resets the underlay to identity. */
static void animateNav(UIView *host, UIView *v, UIView *underlay, uint8_t tx, CGFloat width, int64_t flags) {
  double o[11]; /* {alpha from, to, x from, to, underlay x from, to, duration, damping, shadow opacity, radius, dx} */
  int64_t a = am_uikit_s_nav_anim(flags | (UIAccessibilityIsReduceMotionEnabled() ? 4 : 0), tx, width, o);
  UIView *m = a <= 0 ? nil : !(flags & 1) ? v : host ? [v snapshotViewAfterScreenUpdates:NO] : nil;
  if (!m) {
    if ((flags & 1) && underlay) underlay.transform = CGAffineTransformIdentity;
    return;
  }
  if (flags & 1) {
    m.frame = v.frame;
    m.userInteractionEnabled = NO;
    m.accessibilityElementsHidden = YES;
    [host addSubview:m];
  }
  if (a & 2) m.alpha = o[0];
  if (a & 4) m.transform = CGAffineTransformMakeTranslation(o[2], 0);
  if (a & 8) {
    m.layer.shadowColor = UIColor.blackColor.CGColor;
    m.layer.shadowOpacity = (float)o[8];
    m.layer.shadowRadius = o[9];
    m.layer.shadowOffset = CGSizeMake(o[10], 0);
  }
  if ((a & 16) && underlay) underlay.transform = CGAffineTransformMakeTranslation(o[4], 0);
  CGFloat alpha1 = o[1];
  CGFloat x1 = o[3];
  CGFloat u1 = o[5];
  void (^go)(void) = ^{
    if (a & 32) m.alpha = alpha1;
    if (a & 64) m.transform = CGAffineTransformMakeTranslation(x1, 0); /* push: x1 == 0, identity */
    if ((a & 128) && underlay) underlay.transform = CGAffineTransformMakeTranslation(u1, 0);
  };
  if (a & 256) {
    [UIView animateWithDuration:o[6] delay:0 options:UIViewAnimationOptionCurveEaseOut animations:go completion:nil];
    return;
  }
  UISpringTimingParameters *tp = [[UISpringTimingParameters alloc] initWithDampingRatio:o[7]
                                                                        initialVelocity:CGVectorMake(0, 0)];
  UIViewPropertyAnimator *anim = [[UIViewPropertyAnimator alloc] initWithDuration:o[6] timingParameters:tp];
  [anim addAnimations:go];
  [anim addCompletion:^(UIViewAnimatingPosition pos) {
    (void)pos;
    if (flags & 1) [m removeFromSuperview];
    else m.layer.shadowOpacity = 0.0f;
  }];
  [anim startAnimation];
}
/* Nav bar (n nil: default title + Back bar for AM_PRES_NAV screens without a chrome:nav node) or sheet / alert card
 * (backdrop, title, Dismiss and the presented body of n beneath them), all framed by the Typed Alien-S
 * am_uikit_s_pres_layout spec L of the overlay; added to overlay and returned. */
static UIView *addPresChrome(AMUIKitViewController *vc, UIView *overlay, AMUIKitNode *n, const AmIosPresentation *e,
                             uint32_t i, double L[12]) {
  int64_t kind = n ? e->pres_kind : 1;
  L[0] = overlay.bounds.size.width;
  L[1] = overlay.bounds.size.height;
  int64_t masks = am_uikit_s_pres_layout(kind, L);
  if (n) {
    overlay.backgroundColor = [UIColor colorWithWhite:0 alpha:L[4]];
    AMUIKitDismissControl *backdrop = dismissControl(vc, e, i, @"");
    backdrop.frame = overlay.bounds;
    backdrop.autoresizingMask = UIViewAutoresizingFlexibleWidth | UIViewAutoresizingFlexibleHeight;
    [overlay addSubview:backdrop];
  }
  UIView *card = [[UIView alloc] initWithFrame:CGRectMake(L[0], L[1], L[2], L[3])];
  card.autoresizingMask = (UIViewAutoresizing)(masks & 255);
  card.backgroundColor = n ? UIColor.systemBackgroundColor : UIColor.secondarySystemBackgroundColor;
  card.layer.cornerRadius = L[5];
  double K[12] = {card.bounds.size.width, card.bounds.size.height, L[10]};
  (void)am_uikit_s_pres_layout(kind | 16, K);
  UILabel *label = [[UILabel alloc] initWithFrame:CGRectMake(K[0], K[1], K[2], K[3])];
  label.autoresizingMask = (UIViewAutoresizing)((masks >> 8) & 255);
  if (masks >> 24) label.textAlignment = NSTextAlignmentCenter;
  label.text = S(e->title_utf8, e->title_len);
  AMUIKitDismissControl *dismiss = dismissControl(vc, e, i, n ? @"Dismiss" : @"Back");
  dismiss.frame = CGRectMake(K[4], K[5], K[6], K[7]);
  dismiss.autoresizingMask = (UIViewAutoresizing)((masks >> 16) & 255);
  if (n) attachPresentedBody(vc, n, card, CGRectMake(K[8], K[9], K[10], K[11]));
  [card addSubview:label];
  [card addSubview:dismiss];
  [overlay addSubview:card];
  return card;
}

/* Push one AM_PRES_NAV overlay for root n (a default title + Back bar unless n carries chrome:nav). */
static void pushNavOverlay(AMUIKitViewController *vc, AMUIKitNode *n, const AmIosPresentation *e, uint32_t i,
                           BOOL animate) {
  id underObj = vc.modalViews.lastObject;
  UIView *underlay = [underObj isKindOfClass:UIView.class] ? (UIView *)underObj : vc.rootNodeView;
  UIView *overlay = [[UIView alloc] initWithFrame:vc.view.bounds];
  overlay.autoresizingMask = UIViewAutoresizingFlexibleWidth | UIViewAutoresizingFlexibleHeight;
  overlay.backgroundColor = UIColor.systemBackgroundColor;
  uint8_t tx = (uint8_t)PS_VAL(n, AM_PROP_NAV_TRANSITION); /* Typed Alien-S prop state: unset = 2, push slide */
  overlay.tag = tx;
  [overlay addSubview:n.view];
  applyFrame(vc, n);
  if (!nodeHasChromeNav(n))
    (void)addPresChrome(vc, overlay, nil, e, i, (double[12]){0}); /* default nav bar */
  [vc.view addSubview:overlay];
  [vc.modalViews addObject:overlay];
  if (animate) {
    [overlay layoutIfNeeded];
    animateNav(nil, overlay, underlay, tx, vc.view.bounds.size.width, 0);
  }
}

/* Overlay sheet (pre-iOS-16 / detached AM_PRES_SHEET) or alert card: frames, masks, backdrop alpha, radius and the
 * entry spring all come from the Typed Alien-S am_uikit_s_pres_layout spec for e->pres_kind. */
static void pushCardOverlay(AMUIKitViewController *vc, AMUIKitNode *n, const AmIosPresentation *e, uint32_t i,
                            BOOL animate) {
  UIView *overlay = [[UIView alloc] initWithFrame:vc.view.bounds];
  overlay.autoresizingMask = UIViewAutoresizingFlexibleWidth | UIViewAutoresizingFlexibleHeight;
  double L[12] = {0}; /* am_uikit_s_pres_layout card spec: frame, backdrop alpha, radius, entry spring */
  UIView *card = addPresChrome(vc, overlay, n, e, i, L);
  [vc.view addSubview:overlay];
  [vc.modalViews addObject:overlay];
  if (animate) {
    [overlay layoutIfNeeded];
    overlay.alpha = 0.0;
    card.transform = CGAffineTransformMake(L[8], 0, 0, L[8], 0, L[9]); /* sheet: slide up by H; alert: 1.08x */
    UISpringTimingParameters *tp = [[UISpringTimingParameters alloc] initWithDampingRatio:L[6]
                                                                          initialVelocity:CGVectorMake(0, 0)];
    UIViewPropertyAnimator *anim = [[UIViewPropertyAnimator alloc] initWithDuration:L[7] timingParameters:tp];
    [anim addAnimations:^{
      overlay.alpha = 1.0;
      card.transform = CGAffineTransformIdentity;
    }];
    [anim startAnimation];
  }
}

/* iOS 16+ native UISheetPresentationController (custom large detent + dismiss guard) for an AM_PRES_SHEET entry; NO
 * before iOS 16, where the caller falls back to the overlay card. */
static BOOL presentNativeSheet(AMUIKitViewController *vc, AMUIKitNode *n, uint32_t i, uint32_t ep) {
  if (@available(iOS 16.0, *)) {
    AMUIKitSheetController *sc = [[AMUIKitSheetController alloc] init];
    sc.hostVC = vc;
    sc.viewEpoch = ep;
    sc.resultingDepth = i;
    sc.modalPresentationStyle = UIModalPresentationPageSheet;
    sc.modalInPresentation = YES;
    sc.view.backgroundColor = UIColor.systemBackgroundColor;
    attachPresentedBody(vc, n, sc.view, sc.view.bounds).scrollsToTop = YES; /* unlike overlay cards' bodies */
    UISheetPresentationController *sp = sc.sheetPresentationController;
    if (sp) {
      sp.delegate = sc;
      CGFloat largeH = MAX(120.0, n.layoutFrame.size.height);
      UISheetPresentationControllerDetent *largeDetent = [UISheetPresentationControllerDetent
          customDetentWithIdentifier:@"alien.sheet.large"
                            resolver:^CGFloat(id<UISheetPresentationControllerDetentResolutionContext> ctx) {
                              return MIN(largeH, ctx.maximumDetentValue);
                            }];
      UISheetPresentationControllerDetent *medDetent = [UISheetPresentationControllerDetent mediumDetent];
      int64_t dm = am_uikit_s_ui_enum(6, PS_VAL(n, AM_PROP_SHEET_DETENT)); /* 1 medium | 2 large | 4 select medium */
      sp.detents = dm == 1 ? @[medDetent] : dm == 2 ? @[largeDetent] : @[medDetent, largeDetent];
      if (dm & 4)
        sp.selectedDetentIdentifier = UISheetPresentationControllerDetentIdentifierMedium;
      sp.prefersGrabberVisible = YES;
    }
    UIViewController *presenter = vc;
    while (presenter.presentedViewController)
      presenter = presenter.presentedViewController;
    [presenter presentViewController:sc animated:YES completion:nil];
    [vc.presentedSheets addObject:sc];
    [vc.modalViews addObject:[NSNull null]];
    return YES;
  }
  return NO;
}

/* Typed Alien-S am_uikit_s_pres_plan: an append-only AM_PRES_NAV push keeps (and retags) every entry, a strict prefix
 * pop slides the departing top out over the kept ones, anything else drops every entry and resets the root first;
 * route[keep..depth) then pushes in order (only the full stack's top stays accessibility-modal). */
static int ui_present(void *c, const AmIosPresentation *es, uint8_t depth, uint32_t ep) {
  AMUIKitViewController *vc = VC(c);
  BOOL anim = !vc.suppressAnimations && !am_ios_host_is_bulk_update(vc.alienHost) &&
              !am_ios_host_is_full_reset(vc.alienHost);
  id last = vc.modalViews.lastObject;
  UIView *top = [last isKindOfClass:UIView.class] ? (UIView *)last : nil;
  uint8_t route[AM_IOS_MAX_PRESENT_DEPTH];
  int64_t f = (anim ? 1 : 0) | (vc.uiProfile == AM_PROFILE_UI_V1 && vc.viewIfLoaded.window ? 2 : 0) |
              (vc.presentedSheets.count ? 4 : 0); /* 1 animate, 2 native sheets eligible, 4 native sheets shown */
  int64_t pl = am_uikit_s_pres_plan((const uint32_t *)(const void *)es, depth, vc->_presIds,
                                    (int64_t)vc.modalViews.count, f, route);
  if (pl < 0)
    return AM_ERR_INVALID;
  NSUInteger keep = (NSUInteger)(pl & 255);
  if (pl & 0x200) {
    id under = keep ? vc.modalViews[keep - 1] : nil;
    animateNav(vc.view, top, [under isKindOfClass:UIView.class] ? (UIView *)under : vc.rootNodeView, (uint8_t)top.tag,
               vc.view.bounds.size.width, anim ? 1 : 3);
  }
  dropModals(vc, keep);
  if (pl & 0x400)
    vc.rootNodeView.transform = CGAffineTransformIdentity;
  for (NSUInteger i = 0; (pl & 0x100) && i < keep; i++) {
    AMUIKitNode *rn = N(vc, es[i].root_node_id);
    if (rn && [vc.modalViews[i] isKindOfClass:UIView.class])
      ((UIView *)vc.modalViews[i]).tag = (uint8_t)PS_VAL(rn, AM_PROP_NAV_TRANSITION);
  }
  for (uint32_t i = (uint32_t)keep; i < depth; i++) {
    AMUIKitNode *n = N(vc, es[i].root_node_id);
    int64_t r = route[i] & 3; /* 1 nav, 2 native sheet (else card), 3 card, 0 invalid kind; route[i] & 4 animates */
    if (!n || r == 0)
      return AM_ERR_INVALID;
    vc->_presIds[i] = es[i].screen_id;
    if (r == 1)
      pushNavOverlay(vc, n, &es[i], i, (route[i] & 4) != 0);
    else if (r == 3 || !presentNativeSheet(vc, n, i, ep))
      pushCardOverlay(vc, n, &es[i], i, (route[i] & 4) && !UIAccessibilityIsReduceMotionEnabled());
  }
  for (NSUInteger i = 0; i < vc.modalViews.count; i++) {
    id mv = vc.modalViews[i];
    if ([mv isKindOfClass:UIView.class])
      ((UIView *)mv).accessibilityViewIsModal = i + 1U == vc.modalViews.count;
  }
  return AM_OK;
}
/* Only discontinuities may stop native motion. Cancel while delegate
 * callbacks are suppressed, then change the physical projection. */
static void stopNativeScroll(UIScrollView *s) {
#if __IPHONE_OS_VERSION_MAX_ALLOWED >= 170400
  if (@available(iOS 17.4, *)) {
    [s stopScrollingAndZooming];
    return;
  }
#endif
  if (s.scrollEnabled) {
    s.scrollEnabled = NO;
    s.scrollEnabled = YES;
  }
}

static CGPoint physicalOffset(AMUIKitNode *n, UIScrollView *s, int64_t y) {
  return CGPointMake(0, am_uikit_s_scroll_offset(y, n->_ls[AML_BASE], n->_ls[AML_PARKED],
                                                 s.contentSize.height, s.bounds.size.height));
}

static int ui_window(void *c, uint32_t id, const AmIosListWindow *w) {
  AMUIKitViewController *vc = VC(c);
  AMUIKitNode *n = N(vc, id);
  if (!n || !w || n.kind != AM_VIEW_LAZY_LIST)
    return AM_ERR_INVALID;
  UIScrollView *s = (UIScrollView *)n.view;
  /* Typed Alien-S window plan at validation's display scale (even for detached presentation roots): io[2..3] <- the
   * surface-clamped content size; coverage of the Q4 native offset decides the re-anchor and w lands in n->_ls. */
  double io[6] = {s.bounds.size.width, s.bounds.size.height, s.contentSize.width, s.contentSize.height,
                  s.contentOffset.x, s.contentOffset.y};
  int64_t wp = am_uikit_s_list_window(n->_ls, (const int64_t *)(const void *)w, vc.displayScaleQ4, io);
  CGSize size = CGSizeMake(io[2], io[3]);
  if (wp > 0 && (wp & 1)) { /* 1 re-anchor | 2 parked */
    BOOL wasSuppressed = vc.suppressCallbacks;
    vc.suppressCallbacks = YES;
    stopNativeScroll(s);
    if (!CGSizeEqualToSize(s.contentSize, size))
      s.contentSize = size;
    [s setContentOffset:physicalOffset(n, s, n->_ls[AML_COMMITTED]) animated:NO];
    vc.suppressCallbacks = wasSuppressed;
  }
  if (wp & 2)
    return AM_OK;
  __weak AMUIKitViewController *weakVC = vc;
  __weak AMUIKitNode *weakNode = n;
  dispatch_async(dispatch_get_main_queue(), ^{
    [weakVC retryPendingScrollForNode:weakNode];
  });
  return AM_OK;
}
static int ui_scroll(void *c, uint32_t id, int64_t y, uint32_t seq,
                     uint64_t incarnation, bool restore) {
  (void)restore;
  AMUIKitViewController *vc = VC(c);
  AMUIKitNode *n = N(vc, id);
  if (!n || ![n.view isKindOfClass:UIScrollView.class])
    return AM_ERR_INVALID;
  UIScrollView *s = (UIScrollView *)n.view;
  BOOL wasSuppressed = vc.suppressCallbacks;
  vc.suppressCallbacks = YES;
  BOOL park = n.kind == AM_VIEW_LAZY_LIST && q4(s.bounds.size.height) <= 0;
  (void)am_uikit_s_list_state(n->_ls, 4, NULL, y, seq | ((int64_t)park << 32), (int64_t)incarnation);
  stopNativeScroll(s);
  [s setContentOffset:physicalOffset(n, s, y) animated:NO];
  vc.suppressCallbacks = wasSuppressed;
  return AM_OK;
}
/* Wave 26D: Apply AM_PROP_INPUT_TYPE / AM_PROP_RETURN_KEY / AM_PROP_FOCUSED to UITextField. */
static void applyTextFieldFormProp(AMUIKitNode *n, uint16_t p, int32_t x) {
  if (n.kind != AM_VIEW_TEXT_FIELD || ![n.view isKindOfClass:[UITextField class]]) return;
  UITextField *tf = (UITextField *)n.view;
  if (p == AM_PROP_INPUT_TYPE) {
    int64_t ip = am_uikit_s_ui_enum(2, x); /* UIKeyboardType | secure << 8 | no autocorrect/capitalize << 9 */
    tf.secureTextEntry = (ip & 256) != 0;
    tf.keyboardType = (UIKeyboardType)(ip & 255);
    BOOL noAuto = (ip & 512) != 0;
    tf.autocapitalizationType = noAuto ? UITextAutocapitalizationTypeNone : UITextAutocapitalizationTypeSentences;
    tf.autocorrectionType = noAuto ? UITextAutocorrectionTypeNo : UITextAutocorrectionTypeDefault;
  } else if (p == AM_PROP_RETURN_KEY) {
    tf.returnKeyType = (UIReturnKeyType)am_uikit_s_ui_enum(3, x);
  } else if (p == AM_PROP_FOCUSED) {
    n.desiredFocused = (x != 0);
    if (x != 0) {
      if (tf.window) {
        if (!tf.isFirstResponder) [tf becomeFirstResponder];
      } else {
        __weak AMUIKitNode *wn = n;
        __weak UITextField *wtf = tf;
        dispatch_async(dispatch_get_main_queue(), ^{
          AMUIKitNode *sn = wn;
          UITextField *stf = wtf;
          if (sn && sn.desiredFocused && stf && stf.window && !stf.isFirstResponder)
            [stf becomeFirstResponder];
        });
      }
    } else if (tf.isFirstResponder) {
      [tf resignFirstResponder];
    }
  }
}

static int ui_measure(void *c, uint16_t fid, uint16_t fw, int32_t fs, int32_t mw, uint16_t ml, const uint8_t *s,
                      uint16_t z, int32_t *ow, int32_t *oh) {
  AMUIKitViewController *vc = VC(c);
  NSString *x = S(s, z);
  NSString *skey = (z <= 160U) ? [NSString stringWithFormat:@"%u:%u:%d:%d:%u:%@", fid, fw, fs, mw, ml, x] : nil;
  NSNumber *cached = skey ? [vc.measureSizeCache objectForKey:skey] : nil;
  uint64_t packed = cached.unsignedLongLongValue;
  if (!cached) {
    NSDictionary<NSAttributedStringKey, id> *attrs = measureAttrsFor(vc, fid, fw, fs);
    UIFont *font = attrs[NSFontAttributeName];
    CGRect r = [x boundingRectWithSize:CGSizeMake(MAX(1, pt(mw)), CGFLOAT_MAX)
                               options:NSStringDrawingUsesLineFragmentOrigin | NSStringDrawingUsesFontLeading
                            attributes:attrs
                               context:nil];
    /* Typed Alien-S: maxLines clamp + ceil + saturating Q4, packed as (u32 w << 32) | u32 h. */
    packed = (uint64_t)am_uikit_s_measure_pack(r.size.width, r.size.height, font.lineHeight, ml, mw);
    if (skey) [vc.measureSizeCache setObject:@(packed) forKey:skey];
  }
  *ow = (int32_t)(uint32_t)(packed >> 32);
  *oh = (int32_t)(uint32_t)(packed & 0xFFFFFFFFULL);
  return AM_OK;
}

AMUIKitOps am_uikit_host_ops(void) {
  AMUIKitOps o;
  am_memset(&o, 0, sizeof(o));
  o.reset_all = ui_reset;
  o.create_view = ui_create;
  o.destroy_view = ui_destroy;
  o.set_root = ui_root;
  o.insert_child = ui_insert;
  o.remove_child = ui_remove;
  o.move_child = ui_move;
  o.set_frame = ui_frame;
  o.set_prop_i32 = ui_i32;
  o.set_prop_str = ui_str;
  o.unset_prop = ui_unset;
  o.bind_tap = ui_tap;
  o.measure_text = ui_measure;
  o.bind_event = ui_bind;
  o.present_stack = ui_present;
  o.list_window = ui_window;
  o.scroll_to = ui_scroll;
  return o;
}
