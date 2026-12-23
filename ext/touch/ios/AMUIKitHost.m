/* Real UIKit backend. ALIEN_TOUCH_IOS_SHIM deliberately precedes __APPLE__. */
#if defined(ALIEN_TOUCH_IOS_SHIM)
/* The Linux cross-object check deliberately has no Apple or host-libc headers.
 */
int am_uikit_host_ios_shim_object(void) { return 0; }

#elif defined(__APPLE__)
#include "AMUIKitHost.h"
#include "am_uikit_node_map.h"
#include "am_ios_leaf_s.h"
#include "../core/am_native_service_val.h"
#import <QuartzCore/QuartzCore.h>
#import <UIKit/UIKit.h>
#import <objc/runtime.h>
/* am_uikit_s_nav_plan / pres_plan read AmIosPresentation[<= 8] as a 32 B / 8 u32 stride with pres_kind at byte 8;
 * am_uikit_s_anim_plan and am_uikit_s_nav_plan mirror the AM_ANIM_CURVE_* / AM_PRES_NAV wire values. */
_Static_assert(sizeof(AmIosPresentation) == 32U && offsetof(AmIosPresentation, screen_id) == 0U &&
               sizeof(((AmIosPresentation *)0)->screen_id) == 4U && offsetof(AmIosPresentation, pres_kind) == 8U &&
               sizeof(((AmIosPresentation *)0)->pres_kind) == 1U && AM_IOS_MAX_PRESENT_DEPTH == 8U,
               "am_uikit_s_nav_plan / pres_plan AmIosPresentation ABI");
_Static_assert(AM_ANIM_CURVE_LINEAR == 0 && AM_ANIM_CURVE_EASE_IN_OUT == 1 && AM_ANIM_CURVE_SPRING_SNAPPY == 2 &&
               AM_ANIM_CURVE_SPRING_BOUNCY == 3 && AM_PRES_NAV == 1 && AM_EFF_NATIVE == 6 && AM_AMEF_HDR_SIZE == 16U,
               "am_uikit_s_* mirrored wire enums");
/* am_uikit_s_ui_enum / text_rev / pres_layout / pres_plan / sf_symbol (template weights) / img_src (content modes)
 * mirror these UIKit + wire values. */
_Static_assert(NSTextAlignmentLeft == 0 && NSTextAlignmentCenter == 1 && NSTextAlignmentRight == 2 &&
               UIViewContentModeScaleToFill == 0 && UIViewContentModeScaleAspectFit == 1 &&
               UIViewContentModeScaleAspectFill == 2 && UIKeyboardTypeDefault == 0 && UIKeyboardTypeNumberPad == 4 &&
               UIKeyboardTypeEmailAddress == 7 && UIKeyboardTypeWebSearch == 10 && UIReturnKeyDefault == 0 &&
               UIReturnKeyNext == 4 && UIReturnKeySearch == 6 && UIReturnKeySend == 7 && UIReturnKeyDone == 9 &&
               UIGestureRecognizerStateBegan == 1 && UIGestureRecognizerStateEnded == 3 &&
               UIGestureRecognizerStateCancelled == 4 && UIGestureRecognizerStateFailed == 5 &&
               UISwipeGestureRecognizerDirectionRight == 1 && UISwipeGestureRecognizerDirectionLeft == 2 &&
               UISwipeGestureRecognizerDirectionUp == 4 && UIImageSymbolWeightMedium == 5 &&
               UIImageSymbolWeightSemibold == 6 && UISwipeGestureRecognizerDirectionDown == 8 &&
               UIViewAutoresizingFlexibleLeftMargin == 1 &&
               UIViewAutoresizingFlexibleWidth == 2 && UIViewAutoresizingFlexibleRightMargin == 4 &&
               UIViewAutoresizingFlexibleTopMargin == 8 && UIViewAutoresizingFlexibleHeight == 16 &&
               UIViewAutoresizingFlexibleBottomMargin == 32 && AM_INPUT_EMAIL == 1 && AM_INPUT_NUMBER == 2 &&
               AM_INPUT_SEARCH == 3 && AM_INPUT_PASSWORD == 4 && AM_RETURN_DONE == 1 && AM_RETURN_NEXT == 2 &&
               AM_RETURN_SEARCH == 3 && AM_RETURN_SEND == 4 && AM_GEST_PHASE_BEGIN == 0 && AM_GEST_PHASE_CHANGE == 1 &&
               AM_GEST_PHASE_END == 2 && AM_GEST_PHASE_CANCEL == 3 && AM_PRES_SHEET == 2 && AM_PRES_ALERT == 3 &&
               AM_ROLLOVER_LIMIT == 0xFFFFFF00U && AM_EVENT_BUF_MAX_BYTES - AM_AMEV_HDR_SIZE - AM_AMEV_REC_HDR_SIZE ==
               1048512U, "am_uikit_s_* mirrored UIKit enums");
/* am_uikit_s_hero_geom reads AmHeroRect as float[6] {x, y, w, h, radius, opacity}; am_uikit_s_anim_out reads
 * AmAnimOut as u32[3] {node_id, kind | fmt << 8 | settled << 16 | slot << 24, i32 value} and AmAnimHandle as u16. */
#define AMH_F(T, f, o, ty) (offsetof(T, f) == (o) && _Generic(((T *)0)->f, ty: 1, default: 0))
_Static_assert(sizeof(AmHeroRect) == 24U && AMH_F(AmHeroRect, x, 0U, float) && AMH_F(AmHeroRect, y, 4U, float) &&
               AMH_F(AmHeroRect, w, 8U, float) && AMH_F(AmHeroRect, h, 12U, float) &&
               AMH_F(AmHeroRect, radius, 16U, float) && AMH_F(AmHeroRect, opacity, 20U, float),
               "am_uikit_s_hero_geom AmHeroRect ABI");
_Static_assert(sizeof(AmAnimOut) == 12U && _Alignof(AmAnimOut) >= _Alignof(uint32_t) &&
               AMH_F(AmAnimOut, node_id, 0U, uint32_t) && AMH_F(AmAnimOut, prop_kind, 4U, uint8_t) &&
               AMH_F(AmAnimOut, value_format, 5U, uint8_t) && AMH_F(AmAnimOut, settled, 6U, uint8_t) &&
               AMH_F(AmAnimOut, slot_index, 7U, uint8_t) && AMH_F(AmAnimOut, value, 8U, int32_t) &&
               sizeof(AmAnimHandle) == 4U && _Alignof(AmAnimHandle) >= _Alignof(uint16_t) &&
               AMH_F(AmAnimHandle, slot, 0U, uint16_t) && AMH_F(AmAnimHandle, generation, 2U, uint16_t) &&
               AM_ANIM_MAX_SLOTS == 64U && AM_ANIM_INVALID_SLOT == 0xFFFFU && AM_ANIM_PROP_RADIUS_Q4 == 5 &&
               AM_ANIM_PROP_OPACITY_Q8 == 8 && AM_ANIM_PROP_SCALE_Q8 == 23 && AM_ANIM_PROP_TRANSLATE_X_Q4 == 24 &&
               AM_ANIM_PROP_TRANSLATE_Y_Q4 == 25 && AM_ANIM_PROP_ROTATE_Q4 == 26 &&
               AM_ANIM_PROP_HERO_PROGRESS_Q8 == 32, "am_uikit_s_anim_out AmAnimOut / AmAnimHandle ABI");
/* am_uikit_s_list_state / list_window read AmIosListWindow as i64[9]: list_id low half of word 0, first_idx | end_idx
 * << 32 word 1, item_h_q4 low half of word 2, content / base / origin / restore words 3 / 4 / 5 / 6, scroll_gen |
 * jump_seq << 32 word 7, bind_incarnation word 8; the surface is am_lazy_phys_surface_q4 of AM_WINDOW_SPAN_MAX_PX. */
_Static_assert(sizeof(AmIosListWindow) == 72U && _Alignof(AmIosListWindow) == 8U &&
               AMH_F(AmIosListWindow, first_idx, 8U, uint32_t) && AMH_F(AmIosListWindow, end_idx, 12U, uint32_t) &&
               AMH_F(AmIosListWindow, item_h_q4, 16U, int32_t) && AM_WINDOW_SPAN_MAX_PX == 2097152 &&
               AMH_F(AmIosListWindow, window_origin_y_q4, 40U, int64_t) &&
               AMH_F(AmIosListWindow, list_id, 0U, uint32_t) && AMH_F(AmIosListWindow, content_h_q4, 24U, int64_t) &&
               AMH_F(AmIosListWindow, logical_base_y_q4, 32U, int64_t) &&
               AMH_F(AmIosListWindow, restore_scroll_y_q4, 48U, int64_t) &&
               AMH_F(AmIosListWindow, scroll_gen, 56U, uint32_t) && AMH_F(AmIosListWindow, jump_seq, 60U, uint32_t) &&
               AMH_F(AmIosListWindow, bind_incarnation, 64U, uint64_t), "am_uikit_s_list_state AmIosListWindow ABI");
#undef AMH_F
/* am_uikit_s_gesture_bind / am_uikit_s_gesture_fire mirror these AM_EV_* recognizer events. */
_Static_assert(AM_EV_TAP == 2 && AM_EV_LONG_PRESS == 3 && AM_EV_SWIPE == 11 && AM_EV_REFRESH == 12 &&
               AM_EV_PINCH == 15 && AM_EV_PAN == 16 && AM_EV_DOUBLE_TAP == 17 && AM_EV_KIND_MAX_UI == 18,
               "am_uikit_s_gesture_* mirrored AM_EV_* events");
/* n->_gr recognizer slots (0 tap .. 8 swipe; gesture_fire 9 button, 10 refresh control) and n->_ls state words. */
enum { AMG_SLOTS = 9, AMG_BUTTON = 9, AMG_REFRESH = 10 };
enum { AMP_LABEL = 1, AMP_IMAGE, AMP_BOX }; /* am_uikit_s_kind_bits reuse pool codes (bits 1..2) */
enum { AML_PARKED, AML_BASE, AML_CONTENT_H, AML_LIST_ID, AML_INC, AML_GEN, AML_JUMP, AML_WIN_JUMP, AML_COMMITTED,
       AML_N };
_Static_assert(AMG_SLOTS == 9 && AMG_BUTTON == 9 && AMG_REFRESH == 10 && AML_PARKED == 0 && AML_BASE == 1 &&
               AML_CONTENT_H == 2 && AML_LIST_ID == 3 && AML_INC == 4 && AML_GEN == 5 && AML_JUMP == 6 &&
               AML_WIN_JUMP == 7 && AML_COMMITTED == 8 && AML_N == 9, "am_uikit_s_gesture/list slot ABI");
/* am_uikit_s_kind_bits / view_slot and am_uikit_s_ui_enum(6) mirror AmViewKind and AM_SHEET_DETENT_*. */
_Static_assert(AM_VIEW_BOX == 0 && AM_VIEW_VSTACK == 1 && AM_VIEW_HSTACK == 2 && AM_VIEW_ZSTACK == 3 &&
               AM_VIEW_TEXT == 4 && AM_VIEW_BUTTON == 5 && AM_VIEW_TEXT_FIELD == 6 && AM_VIEW_IMAGE == 7 &&
               AM_VIEW_SCROLL_VIEW == 8 && AM_VIEW_LAZY_LIST == 9 && AM_VIEW_TOGGLE == 10 && AM_VIEW_SPACER == 11 &&
               AM_VIEW_NATIVE == 12 && AM_SHEET_DETENT_LARGE == 0 && AM_SHEET_DETENT_MEDIUM == 1 &&
               AM_SHEET_DETENT_MEDIUM_AND_LARGE == 2, "am_uikit_s_kind_bits / ui_enum(6) mirrored enums");
/* am_uikit_s_prop_state slots are the AM_PROP_* ids 1..32 (repeat skip 1..8, z 9, transform 23..26 = anim_out xf). */
_Static_assert(AM_PROP_BG_RGBA == 1 && AM_PROP_FG_RGBA == 2 && AM_PROP_FONT_SIZE_Q4 == 3 &&
               AM_PROP_FONT_WEIGHT == 4 && AM_PROP_RADIUS_Q4 == 5 && AM_PROP_BORDER_W_Q4 == 6 &&
               AM_PROP_BORDER_RGBA == 7 && AM_PROP_OPACITY_Q8 == 8 && AM_PROP_Z_INDEX == 9 &&
               AM_PROP_CHECKED == 10 && AM_PROP_ENABLED == 11 && AM_PROP_TEXT_REV == 13 &&
               AM_PROP_IMAGE_FIT == 18 && AM_PROP_REFRESHING == 20 && AM_PROP_NAV_TRANSITION == 21 &&
               AM_PROP_A11Y_TRAITS == 22 && AM_PROP_SCALE_Q8 == 23 && AM_PROP_TRANSLATE_X_Q4 == 24 &&
               AM_PROP_TRANSLATE_Y_Q4 == 25 && AM_PROP_ROTATE_Q4 == 26 && AM_PROP_ANIM_DURATION_MS == 27 &&
               AM_PROP_ANIM_CURVE == 28 && AM_PROP_SHEET_DETENT == 29 && AM_PROP_FOCUSED == 32,
               "am_uikit_s_prop_state AM_PROP_* slots");

CGAffineTransform am_uikit_build_transform(int32_t txQ4, int32_t tyQ4,
                                           int32_t rotQ4, int32_t scaleQ8) {
  double p[4]; /* Typed Alien-S: {tx pt, ty pt, rotation rad, scale} */
  (void)am_uikit_s_xform(txQ4, tyQ4, rotQ4, scaleQ8, p);
  CGAffineTransform t = CGAffineTransformTranslate(CGAffineTransformIdentity, p[0], p[1]);
  return CGAffineTransformScale(CGAffineTransformRotate(t, p[2]), p[3], p[3]);
}

static CGFloat pt(int32_t q4) { return (CGFloat)q4 / 16.0; }
/* CGFloat -> saturating Q4 llround lives in the Typed Alien-S leaf (CGFloat is double on LP64). */
static int32_t q4(CGFloat x) { return (int32_t)am_uikit_s_q4(x); }
static UIColor *color(int32_t rgba) {
  static int32_t cacheKeys[64];
  static UIColor *cacheVals[64];
  int64_t slot = am_uikit_s_rgba_unit(rgba, NULL);
  if (cacheVals[slot] && cacheKeys[slot] == rgba)
    return cacheVals[slot];
  double ch[4]; /* Typed Alien-S: unit RGBA channels on cache miss */
  am_uikit_s_rgba_unit(rgba, ch);
  UIColor *c = [UIColor colorWithRed:ch[0] green:ch[1] blue:ch[2] alpha:ch[3]];
  cacheKeys[slot] = rgba;
  cacheVals[slot] = c;
  return c;
}
static UIFontWeight weight(int32_t w) {
  const UIFontWeight ws[6] = {UIFontWeightLight, UIFontWeightRegular, UIFontWeightMedium,
                              UIFontWeightSemibold, UIFontWeightBold, UIFontWeightHeavy};
  return ws[am_uikit_s_weight_idx(w)];
}

@interface AMUIKitNativeFactory : NSObject
@property(nonatomic, copy) AMNativeViewCreateBlock createBlock;
@property(nonatomic, copy) AMNativeViewUpdateBlock updateBlock;
@property(nonatomic, copy) AMNativeViewDestroyBlock destroyBlock;
@end
@implementation AMUIKitNativeFactory
@end

@interface AMUIKitSheetController : UIViewController <UISheetPresentationControllerDelegate>
@property(nonatomic, weak) AMUIKitViewController *hostVC;
@property(nonatomic) uint32_t viewEpoch;
@property(nonatomic) uint32_t resultingDepth;
@end
@implementation AMUIKitSheetController
- (void)presentationControllerDidAttemptToDismiss:(UIPresentationController *)pc {
  (void)pc;
  AMUIKitViewController *vc = self.hostVC;
  if (vc && vc.alienHost) {
    (void)am_ios_host_send_dismiss_modal(vc.alienHost, self.viewEpoch,
                                         self.resultingDepth, 0);
    [vc dispatchCommittedEffects];
  }
}
@end

@interface AMUIKitNode : NSObject {
@public
  uint32_t _handlers[AM_EV_KIND_MAX_UI + 1];
  uint32_t _ps[AM_PROP_FOCUSED + 1]; /* am_uikit_s_prop_state: has-mask + last AM_PROP_* 1..32 values */
  int64_t _ls[AML_N];                /* am_uikit_s_list_state: parked, logical base, content h, window ids */
  UIGestureRecognizer *_gr[AMG_SLOTS]; /* am_uikit_s_gesture_bind slots: tap, double tap, pinch, pan, long, 4 swipe */
  uint32_t _tx[3];                     /* am_uikit_s_text_state: local edit rev, last applied rev, pending rev */
}
@property(nonatomic) uint32_t nodeId;
@property(nonatomic) AmViewKind kind;
@property(nonatomic, strong) UIView *view;
@property(nonatomic, strong) NSMutableArray<AMUIKitNode *> *children;
@property(nonatomic, weak) AMUIKitNode *parent;
@property(nonatomic) NSUInteger nonzeroChildZCount;
@property(nonatomic, weak) UIScrollView *presentationContent;
@property(nonatomic) CGRect layoutFrame;
@property(nonatomic) BOOL hasAppliedInitialFrame;
@property(nonatomic, strong) NSString *pendingText;
@property(nonatomic, strong) UIRefreshControl *refreshControl;
@property(nonatomic) BOOL desiredFocused;
@property(nonatomic, copy) NSString *imagePlaceholder;
@property(atomic) uint64_t imageRequestGen;
@property(nonatomic, strong) NSURLSessionDataTask *imageTask;
@property(nonatomic) CGFloat pinchStartScale;
@property(nonatomic) BOOL appTransformAnimating;
@property(nonatomic) uint64_t appTransformGen;
@property(nonatomic) uint64_t mountGen;
@property(nonatomic, copy) NSString *nativeKind;
@property(nonatomic, copy) NSString *nativeConfig;
@property(nonatomic, strong) UIView *nativeHostedView;
@property(nonatomic) BOOL nativeMounted;
@property(nonatomic, copy) NSString *committedText;
@property(nonatomic, copy) NSString *chromeRole;
@property(nonatomic) int64_t chromeBits; /* am_uikit_s_chrome_bits(chromeRole): id | AMC_* traits */
@property(nonatomic, strong) UIVisualEffectView *blurView;
@property(nonatomic) BOOL isIcon;
@property(nonatomic, strong) UIColor *fgColor;
@property(nonatomic) BOOL chromeTinted;
@end
@implementation AMUIKitNode
@end
/* n->_ps reads: PS_HAS(n, p) = AM_PROP_* p committed at least once, PS_VAL(n, p) = its last i32 value. */
#define PS_HAS(n, p) (((n)->_ps[0] >> ((p) - 1)) & 1U)
#define PS_VAL(n, p) ((int32_t)(n)->_ps[p])

/* Enforces host allowlist on every HTTP redirect for remote image fetches. */
@interface AMUIKitViewController (AMImageAllowlist)
- (NSSet<NSString *> *)allowedImageHostSet;
@end

@interface AMAllowlistedImageSessionDelegate : NSObject <NSURLSessionTaskDelegate>
@property(nonatomic, weak) AMUIKitViewController *controller;
@end
@implementation AMAllowlistedImageSessionDelegate
- (void)URLSession:(NSURLSession *)session
              task:(NSURLSessionTask *)task
willPerformHTTPRedirection:(NSHTTPURLResponse *)response
        newRequest:(NSURLRequest *)request
 completionHandler:(void (^)(NSURLRequest * _Nullable))completionHandler {
  (void)session; (void)task; (void)response;
  NSURL *u = request.URL;
  NSData *ud = [u.absoluteString dataUsingEncoding:NSUTF8StringEncoding];
  /* am_ios_valid_image_uri admits only bundle:// keys and https://<lowercase LDH host>/<[A-Za-z0-9_.-] segments> (no
   * ":@?#%"), so a Typed Alien-S route 5 (https fetch) redirect has no port, user, password, query or fragment. */
  BOOL ok = ud && am_ios_valid_image_uri(ud.bytes, ud.length) &&
            (am_uikit_s_img_src(ud.bytes, (int64_t)ud.length, 5, 0) & 7) == 5 && u.host &&
            [[self.controller allowedImageHostSet] containsObject:u.host];
  completionHandler(ok ? request : nil);
}
@end

@interface AMUIKitDismissControl : UIButton
@property(nonatomic) uint32_t screenId;
@property(nonatomic) uint32_t resultingDepth;
@end
@implementation AMUIKitDismissControl
@end

@interface AMUIKitViewController (AMAnimTick)
- (void)onAnimDisplayLink:(CADisplayLink *)link;
@end

@interface AMUIKitDisplayLinkProxy : NSObject
@property(nonatomic, weak) AMUIKitViewController *target;
@end
@implementation AMUIKitDisplayLinkProxy
- (void)onTick:(CADisplayLink *)link {
  AMUIKitViewController *vc = self.target;
  if (vc) {
    [vc onAnimDisplayLink:link];
  } else {
    [link invalidate];
  }
}
@end

@interface AMUIKitViewController () <UITextFieldDelegate, UIScrollViewDelegate> {
@package
  AMUIKitNodeMap _nodes;
  AmAnimEngine _animEngine;
  AmAnimHandle _animSlotHandles[AM_ANIM_MAX_SLOTS];
  int64_t _animSt[2]; /* Typed Alien-S am_uikit_s_anim_slot / anim_out: {hero slot mask, pre-settle handle} */
  AmHeroRect _animHeroFrom[AM_ANIM_MAX_SLOTS];
  AmHeroRect _animHeroTo[AM_ANIM_MAX_SLOTS];
  CFTimeInterval _animLastTs;
  int64_t _scrollSt[3]; /* Typed Alien-S am_uikit_s_scroll_sample: {last sample epoch, sample seq, clamped y} */
  NSMutableArray *_pools[AMP_BOX + 1]; /* reuse pools by am_uikit_s_kind_bits pool code (AMP_*) */
  uint32_t _presIds[AM_IOS_MAX_PRESENT_DEPTH]; /* screen id of each modalViews entry (am_uikit_s_pres_plan old ids) */
}
@property(nonatomic, strong) CADisplayLink *animDisplayLink;
@property(nonatomic) AmIosHost *alienHost;
@property(nonatomic) uint32_t uiProfile;
@property(nonatomic, strong) UIView *rootNodeView;
@property(nonatomic, strong) NSMutableArray *modalViews;
@property(nonatomic, strong)
    NSMutableArray<AMUIKitSheetController *> *presentedSheets;
@property(nonatomic, strong)
    NSMutableDictionary<NSString *, AMUIKitNativeFactory *> *nativeViewFactories;
@property(nonatomic, strong)
    NSMutableDictionary<NSString *, AMNativeEffectHandlerBlock> *nativeEffectHandlers;
@property(nonatomic, copy) NSSet<NSString *> *allowedImageHostSet;
@property(nonatomic, copy) NSSet<NSString *> *allowedDeepLinkHostSet;
@property(nonatomic) CGFloat keyboardBottomPt;
@property(nonatomic, strong) NSURLSession *imageSession;
@property(nonatomic) uint64_t nextImageReqGen;
@property(nonatomic) uint64_t nextMountGen;
@property(nonatomic) BOOL suppressCallbacks;
@property(nonatomic) BOOL suppressAnimations;
@property(nonatomic) BOOL themeSwitching;
@property(nonatomic) int32_t displayScaleQ4;
/* ui_measure caches: packed (fid, fw, fs) -> immutable NSStringDrawing attribute bag (the scaled UIFont), so repeated
 * feed labels skip font construction, and measure key -> packed size. contentSizeCategoryDidChange: flushes both;
 * NSCache also evicts under memory pressure. */
@property(nonatomic, strong) NSCache<NSNumber *, NSDictionary<NSAttributedStringKey, id> *> *measureAttrCache;
@property(nonatomic, strong) NSCache<NSString *, NSNumber *> *measureSizeCache;
@property(nonatomic, strong) UILabel *devErrorHudLabel;
- (int)sendViewportRequestReset:(BOOL)reset;
- (void)retryPendingScrollForNode:(AMUIKitNode *)node;
- (void)touchFired:(id)sender;
- (void)dismissPresentation:(AMUIKitDismissControl *)sender;
- (void)stopAnimDisplayLink;
- (void)keyboardWillChangeFrame:(NSNotification *)n;
- (void)keyboardWillHide:(NSNotification *)n;
@end

static AMUIKitViewController *VC(void *p) {
  NSCAssert([NSThread isMainThread], @"Alien UIKit mutation off main thread");
  return (__bridge AMUIKitViewController *)p;
}
static AMUIKitNode *N(AMUIKitViewController *v, uint32_t i) {
  return v ? node_map_get(&v->_nodes, i) : nil;
}
static char nodeIdKey;
static AMUIKitNode *nodeForView(AMUIKitViewController *vc, UIView *v) {
  NSNumber *key = v ? objc_getAssociatedObject(v, &nodeIdKey) : nil;
  AMUIKitNode *n = key ? N(vc, key.unsignedIntValue) : nil;
  return n.view == v ? n : nil;
}
static void applyFont(AMUIKitViewController *vc, AMUIKitNode *n);
static void applyTextFieldFormProp(AMUIKitNode *n, uint16_t p, int32_t x);
static void applyPendingText(AMUIKitViewController *vc, AMUIKitNode *n) {
  if (n.kind != AM_VIEW_TEXT_FIELD || n.pendingText == nil)
    return;
  UITextField *tf = (UITextField *)n.view;
  /* Typed Alien-S revision plan: 0 nothing pending, 1 active IME marked text defers the replacement (commit only),
   * 2 commit, 3 write + commit; revisions update only after the UIKit write (op 2). */
  int64_t ta = am_uikit_s_text_state(n->_tx, 1, tf.markedTextRange != nil);
  if (ta == 3) {
    BOOL wasSuppressed = vc.suppressCallbacks;
    vc.suppressCallbacks = YES;
    tf.text = n.pendingText;
    vc.suppressCallbacks = wasSuppressed;
  }
  if (ta > 0)
    n.committedText = n.pendingText;
  if (ta < 2)
    return;
  (void)am_uikit_s_text_state(n->_tx, 2, ta);
  n.pendingText = nil;
}

static void destroyNativeHostedView(AMUIKitViewController *vc, AMUIKitNode *n) {
  n.mountGen = ++vc.nextMountGen;
  if (n.nativeHostedView) {
    AMUIKitNativeFactory *f = n.nativeKind ? vc.nativeViewFactories[n.nativeKind] : nil;
    UIView *hv = n.nativeHostedView;
    n.nativeHostedView = nil;
    n.nativeMounted = NO;
    if (f && f.destroyBlock) {
      @try { f.destroyBlock(hv); } @catch (NSException *ex) { (void)ex; }
    }
    [hv removeFromSuperview];
  }
}

static void mountNativeHostedViewIfReady(AMUIKitViewController *vc, AMUIKitNode *n) {
  if (n.kind != AM_VIEW_NATIVE || n.nativeMounted || !n.nativeKind.length)
    return;
  n.nativeMounted = YES;
  AMUIKitNativeFactory *f = vc.nativeViewFactories[n.nativeKind];
  if (!f || !f.createBlock)
    return; /* Unregistered kind mounts inert empty UIView placeholder. */
  uint64_t capturedMountGen = n.mountGen;
  uint32_t nodeId = n.nodeId;
  __weak AMUIKitViewController *weakVC = vc;
  AMNativeEventEmitBlock emit = ^(int32_t code, uint32_t arg1, int32_t arg2, NSString *payload) {
    dispatch_block_t fire = ^{
      AMUIKitViewController *strongVC = weakVC;
      if (!strongVC || !strongVC.alienHost) return;
      AMUIKitNode *cur = N(strongVC, nodeId);
      if (!cur || cur.mountGen != capturedMountGen) return;
      uint32_t hd = cur->_handlers[AM_EV_NATIVE_EVENT];
      uint32_t ep = am_ios_host_view_epoch(strongVC.alienHost);
      if (hd == 0) return;
      NSData *d = [(payload ?: @"") dataUsingEncoding:NSUTF8StringEncoding];
      if (!d || d.length > AM_NATIVE_EVENT_STR_MAX) return;
      (void)am_ios_host_send_native_event(strongVC.alienHost, nodeId, hd, ep,
                                          code, arg1, arg2,
                                          (const uint8_t *)d.bytes,
                                          (uint16_t)d.length, 0);
      [strongVC dispatchCommittedEffects];
    };
    if ([NSThread isMainThread]) fire();
    else dispatch_async(dispatch_get_main_queue(), fire);
  };
  UIView *hv = nil;
  @try {
    hv = f.createBlock(n.nativeKind, n.nativeConfig ?: @"", vc, emit);
  } @catch (NSException *ex) {
    (void)ex;
    hv = nil;
  }
  if (hv) {
    hv.frame = n.view.bounds;
    hv.autoresizingMask = UIViewAutoresizingFlexibleWidth | UIViewAutoresizingFlexibleHeight;
    [n.view addSubview:hv];
    n.nativeHostedView = hv;
  }
}

/* Applies changes now or inside the Typed Alien-S am_uikit_s_anim_plan animator of n, then the optional completion. */
static void applyVisualProps(AMUIKitViewController *vc, AMUIKitNode *n, void (^changes)(void), BOOL isColorOrAlpha,
                             void (^completion)(void)) {
  BOOL skip = vc.suppressAnimations || vc.themeSwitching || am_ios_host_is_bulk_update(vc.alienHost) ||
              am_ios_host_is_full_reset(vc.alienHost) || !n.hasAppliedInitialFrame ||
              PS_VAL(n, AM_PROP_ANIM_DURATION_MS) <= 0;
  /* Typed Alien-S plan: 0 immediate, 1 spring, 2 linear, 3 ease-in-out; ap = {dur_s, stiffness, damping}.
   * Immediate updates never query the reduce-motion accessibility setting. */
  double ap[3] = {0.0, 0.0, 0.0};
  int64_t mode = am_uikit_s_anim_plan(PS_VAL(n, AM_PROP_ANIM_DURATION_MS), PS_VAL(n, AM_PROP_ANIM_CURVE),
      (skip ? 1 : 0) | (isColorOrAlpha ? 2 : 0) | (!skip && UIAccessibilityIsReduceMotionEnabled() ? 4 : 0), ap);
  if (mode <= 0) {
    changes();
    if (completion) completion();
    return;
  }
  UIViewPropertyAnimator *anim;
  if (mode == 1) {
    UISpringTimingParameters *tp = [[UISpringTimingParameters alloc]
        initWithMass:1.0 stiffness:ap[1] damping:ap[2] initialVelocity:CGVectorMake(0, 0)];
    anim = [[UIViewPropertyAnimator alloc] initWithDuration:ap[0] timingParameters:tp];
    [anim addAnimations:changes];
  } else {
    UIViewAnimationCurve c = (mode == 2) ? UIViewAnimationCurveLinear : UIViewAnimationCurveEaseInOut;
    anim = [[UIViewPropertyAnimator alloc] initWithDuration:ap[0] curve:c animations:changes];
  }
  if (completion) {
    [anim addCompletion:^(UIViewAnimatingPosition pos) {
      (void)pos;
      completion();
    }];
  }
  [anim startAnimation];
}

static void applyTransform(AMUIKitViewController *vc, AMUIKitNode *n) {
  CGAffineTransform target = am_uikit_build_transform(PS_VAL(n, AM_PROP_TRANSLATE_X_Q4),
      PS_VAL(n, AM_PROP_TRANSLATE_Y_Q4), PS_VAL(n, AM_PROP_ROTATE_Q4), PS_VAL(n, AM_PROP_SCALE_Q8));
  if (PS_VAL(n, AM_PROP_ANIM_DURATION_MS) <= 0 && n.view.layer.animationKeys.count != 0) {
    [n.view.layer removeAnimationForKey:@"transform"];
  }
  if (n.view.layer.animationKeys.count == 0 &&
      CGAffineTransformEqualToTransform(n.view.transform, target)) {
    ++n.appTransformGen;
    n.appTransformAnimating = NO;
    return;
  }
  uint64_t gen = ++n.appTransformGen;
  n.appTransformAnimating = YES;
  __weak AMUIKitNode *wn = n;
  applyVisualProps(vc, n, ^{
    n.view.transform = target;
  }, NO, ^{
    AMUIKitNode *sn = wn;
    if (sn && sn.appTransformGen == gen) sn.appTransformAnimating = NO;
  });
}

/* Cancels n's remote image fetch and bumps its request generation, so every pending decode / apply goes stale. */
static uint64_t cancelImageLoad(AMUIKitViewController *vc, AMUIKitNode *n) {
  [n.imageTask cancel];
  n.imageTask = nil;
  n.imageRequestGen = ++vc.nextImageReqGen;
  return n.imageRequestGen;
}
/* Dismisses every native sheet, then drops the presentation entries above keep (a native sheet's NSNull entry has no
 * overlay view); am_uikit_s_pres_plan keeps entries only while no native sheet is presented. */
static void dropModals(AMUIKitViewController *vc, NSUInteger keep) {
  for (AMUIKitSheetController *sc in vc.presentedSheets) {
    if (sc.presentingViewController)
      [sc dismissViewControllerAnimated:NO completion:nil];
  }
  [vc.presentedSheets removeAllObjects];
  while (vc.modalViews.count > keep) {
    id top = vc.modalViews.lastObject;
    if ([top isKindOfClass:UIView.class])
      [(UIView *)top removeFromSuperview];
    [vc.modalViews removeLastObject];
  }
}
static int ui_reset(void *c) {
  AMUIKitViewController *v = VC(c);
  BOOL wasSuppressed = v.suppressCallbacks;
  v.suppressCallbacks = YES;
  v.suppressAnimations = YES;
  [v stopAnimDisplayLink];
  am_anim_init(&v->_animEngine);
  (void)am_uikit_s_anim_slot((uint16_t *)(void *)v->_animSlotHandles, v->_animSt, NULL, 0); /* all invalid */
  AMUIKitNode *n;
  for (uint32_t i = 0; (n = node_map_next(&v->_nodes, &i));) {
    if (n.kind == AM_VIEW_NATIVE) destroyNativeHostedView(v, n);
    n.desiredFocused = NO;
    (void)cancelImageLoad(v, n);
    [n.view removeFromSuperview];
  }
  dropModals(v, 0);
  node_map_clear(&v->_nodes);
  for (int k = AMP_LABEL; k <= AMP_BOX; ++k)
    [v->_pools[k] removeAllObjects];
  v.rootNodeView = nil;
  v.suppressAnimations = NO;
  v.suppressCallbacks = wasSuppressed;
  return AM_OK;
}
static void resetPooledView(UIView *v) {
  if (v.gestureRecognizers.count > 0) {
    for (UIGestureRecognizer *g in [v.gestureRecognizers copy]) {
      [v removeGestureRecognizer:g];
    }
  }
  if ([v isKindOfClass:UIImageView.class]) ((UIImageView *)v).image = nil;
  if (!CGAffineTransformIsIdentity(v.transform)) v.transform = CGAffineTransformIdentity;
  if (v.alpha != 1.0) v.alpha = 1.0;
  if (v.hidden) v.hidden = NO;
  if (!v.userInteractionEnabled) v.userInteractionEnabled = YES;
  v.backgroundColor = nil;
  if (v.opaque) v.opaque = NO;
  if (v.clipsToBounds) v.clipsToBounds = NO;
  CALayer *ly = v.layer;
  if (ly.animationKeys.count > 0) [ly removeAllAnimations];
  if (ly.backgroundColor != NULL) ly.backgroundColor = NULL;
  BOOL clearedContents = (ly.contents != nil);
  if (clearedContents) ly.contents = nil;
  if (ly.cornerRadius != 0.0) ly.cornerRadius = 0.0;
  if (@available(iOS 13.0, *)) {
    if (ly.cornerCurve != kCACornerCurveCircular) ly.cornerCurve = kCACornerCurveCircular;
  }
  if (ly.borderWidth != 0.0) ly.borderWidth = 0.0;
  if (ly.borderColor != NULL) ly.borderColor = NULL;
  if (ly.shadowOpacity != 0.0f) ly.shadowOpacity = 0.0f;
  if (ly.shadowRadius != 0.0) ly.shadowRadius = 0.0;
  if (!CGSizeEqualToSize(ly.shadowOffset, CGSizeZero)) ly.shadowOffset = CGSizeZero;
  if (ly.zPosition != 0.0) ly.zPosition = 0.0;
  v.isAccessibilityElement = NO;
  v.accessibilityElementsHidden = NO;
  v.accessibilityLabel = nil;
  v.accessibilityHint = nil;
  v.accessibilityValue = nil;
  v.accessibilityIdentifier = nil;
  v.accessibilityTraits = UIAccessibilityTraitNone;
  if (!CGRectEqualToRect(v.frame, CGRectZero)) v.frame = CGRectZero;
  if (clearedContents && ![v isKindOfClass:UIImageView.class] && ![v isKindOfClass:UILabel.class]) {
    [v setNeedsDisplay];
  }
}
/* Reuse the newest pooled view (ui_destroy refills each pool up to 64), else allocate a fresh cls instance. */
static id popPooled(NSMutableArray *pool, Class cls) {
  id x = pool.lastObject;
  if (x) [pool removeLastObject];
  return x ?: [cls new];
}
static int ui_create(void *c, uint32_t id, AmViewKind k) {
  AMUIKitViewController *vc = VC(c);
  if (!id || N(vc, id))
    return AM_ERR_INVALID;
  if (!node_map_reserve_insert(&vc->_nodes))
    return AM_ERR_OOM;
  UIView *v = nil;
  switch (k) {
  case AM_VIEW_TEXT: {
    UILabel *x = popPooled(vc->_pools[AMP_LABEL], UILabel.class);
    x.numberOfLines = 0;
    x.text = nil;
    x.textColor = UIColor.labelColor;
    x.textAlignment = NSTextAlignmentNatural;
    v = x;
    break;
  }
  case AM_VIEW_BUTTON: {
    UIButton *btn = [UIButton buttonWithType:UIButtonTypeCustom];
    [btn setTitleColor:UIColor.labelColor forState:UIControlStateNormal];
    [btn setTitleColor:UIColor.tertiaryLabelColor forState:UIControlStateDisabled];
    [btn addTarget:vc action:@selector(buttonTouchDown:) forControlEvents:UIControlEventTouchDown];
    [btn addTarget:vc action:@selector(buttonTouchUp:)
        forControlEvents:UIControlEventTouchUpInside | UIControlEventTouchUpOutside | UIControlEventTouchCancel];
    v = btn;
    break;
  }
  case AM_VIEW_TEXT_FIELD: {
    UITextField *x = [UITextField new];
    x.enabled = NO;
    x.delegate = vc;
    [x addTarget:vc action:@selector(textChanged:) forControlEvents:UIControlEventEditingChanged];
    [x addTarget:vc action:@selector(textSubmitted:) forControlEvents:UIControlEventEditingDidEndOnExit];
    v = x;
    break;
  }
  case AM_VIEW_TOGGLE: {
    UISwitch *x = [UISwitch new];
    [x addTarget:vc action:@selector(toggleChanged:) forControlEvents:UIControlEventValueChanged];
    v = x;
    break;
  }
  case AM_VIEW_IMAGE: {
    UIImageView *x = popPooled(vc->_pools[AMP_IMAGE], UIImageView.class);
    x.image = nil;
    x.tintColor = nil;
    x.contentMode = UIViewContentModeScaleAspectFit;
    v = x;
    break;
  }
  case AM_VIEW_SCROLL_VIEW:
  case AM_VIEW_LAZY_LIST: {
    UIScrollView *x = [UIScrollView new];
    x.contentInsetAdjustmentBehavior = UIScrollViewContentInsetAdjustmentNever;
    x.delegate = vc;
    v = x;
    break;
  }
  default:
    v = popPooled(vc->_pools[AMP_BOX], UIView.class);
    break;
  }
  AMUIKitNode *n = [AMUIKitNode new];
  n.nodeId = id;
  n.kind = k;
  (void)am_uikit_s_list_state(n->_ls, 0, NULL, k == AM_VIEW_LAZY_LIST, 0, 0); /* a lazy list starts parked */
  n.view = v;
  (void)am_uikit_s_prop_state(n->_ps, 1, 0, 0); /* am_prop_i32_default (enabled, font, scale), nav tx 2, no has bits */
  n.mountGen = ++vc.nextMountGen;
  n.committedText = @"";
  node_map_add(&vc->_nodes, id, n);
  objc_setAssociatedObject(v, &nodeIdKey, @(id), OBJC_ASSOCIATION_RETAIN_NONATOMIC);
  if (am_uikit_s_kind_bits(k) & 1) /* Typed Alien-S: text, button and text field carry a font */
    applyFont(vc, n);
  return AM_OK;
}
static int ui_destroy(void *c, uint32_t id) {
  AMUIKitViewController *v = VC(c);
  AMUIKitNode *n = N(v, id);
  if (!n)
    return AM_ERR_INVALID;
  if (n.kind == AM_VIEW_NATIVE) destroyNativeHostedView(v, n);
  n.desiredFocused = NO;
  (void)cancelImageLoad(v, n);
  if (n.refreshControl) { [n.refreshControl endRefreshing]; n.refreshControl = nil; }
  if (n.blurView) { [n.blurView removeFromSuperview]; n.blurView = nil; }
  [n.view removeFromSuperview];
  if (v.rootNodeView == n.view) v.rootNodeView = nil;
  objc_setAssociatedObject(n.view, &nodeIdKey, nil, OBJC_ASSOCIATION_ASSIGN);
  /* Typed Alien-S reuse pool (1 label, 2 image, 3 plain box): a childless, role-free view of the pool's class refills
   * it (up to 64) once resetPooledView has cleared it; labels also drop their text. */
  int64_t pool = (am_uikit_s_kind_bits(n.kind) >> 1) & 3;
  NSMutableArray *pl = v->_pools[pool]; /* nil for pool 0 */
  Class pc = pool == AMP_LABEL ? UILabel.class : pool == AMP_IMAGE ? UIImageView.class : UIView.class;
  if (pl && pl.count < 64 && n.view.subviews.count == 0 && n.chromeRole.length == 0 &&
      (pool == AMP_BOX ? [n.view isMemberOfClass:pc] : [n.view isKindOfClass:pc])) {
    resetPooledView(n.view);
    UILabel *lb = pool == AMP_LABEL ? (UILabel *)n.view : nil;
    lb.attributedText = nil;
    lb.text = nil;
    [pl addObject:n.view];
  }
  node_map_erase(&v->_nodes, id);
  return AM_OK;
}
#include "AMUIKitHostChrome.h"

static int ui_root(void *c, uint32_t id) {
  AMUIKitViewController *v = VC(c);
  [v.rootNodeView removeFromSuperview];
  v.rootNodeView = nil;
  if (!id)
    return AM_OK;
  AMUIKitNode *n = N(v, id);
  if (!n)
    return AM_ERR_INVALID;
  v.rootNodeView = n.view;
  [v.view insertSubview:n.view atIndex:0];
  applyFrame(v, n);
  return AM_OK;
}

/* Keep logical indexing separate from UIKit's drawing and hit-test order.
 * Move only the affected view, relative to Alien siblings, never decoration. */
static void ui_place(AMUIKitNode *p, AMUIKitNode *child, NSUInteger at) {
  NSUInteger cnt = p.children.count;
  /* Typed Alien-S z neighbours zp = {before idx, before z, after idx, after z, child z} (-1 = none): all-zero z keeps
   * the logical at - 1 / at + 1 siblings, else every sibling folds in by AM_PROP_Z_INDEX. */
  int64_t zp[5] = {-1, 0, -1, 0, PS_VAL(child, AM_PROP_Z_INDEX)};
  (void)am_uikit_s_z_place(zp, (int64_t)at, -1, 0, p.nonzeroChildZCount ? 0 : (int64_t)cnt);
  for (NSUInteger i = 0; p.nonzeroChildZCount && i < cnt; ++i)
    (void)am_uikit_s_z_place(zp, (int64_t)at, (int64_t)i, PS_VAL(p.children[i], AM_PROP_Z_INDEX), (int64_t)cnt);
  AMUIKitNode *before = zp[0] >= 0 && (uint64_t)zp[0] < cnt ? p.children[(NSUInteger)zp[0]] : nil;
  AMUIKitNode *after = zp[2] >= 0 && (uint64_t)zp[2] < cnt ? p.children[(NSUInteger)zp[2]] : nil;
  if (after)
    [p.view insertSubview:child.view belowSubview:after.view];
  else if (before)
    [p.view insertSubview:child.view aboveSubview:before.view];
  else if (child.view.superview != p.view)
    [p.view addSubview:child.view];
}
static int ui_insert(void *c, uint32_t p, uint32_t id, uint32_t at) {
  AMUIKitViewController *v = VC(c);
  AMUIKitNode *a = N(v, p), *b = N(v, id);
  if (!a || !b || at > a.children.count)
    return AM_ERR_INVALID;
  if (!a.children)
    a.children = [NSMutableArray new];
  [a.children insertObject:b atIndex:at];
  b.parent = a;
  a.nonzeroChildZCount += PS_VAL(b, AM_PROP_Z_INDEX) != 0;
  ui_place(a, b, at);
  UIColor *chromeTint = activeTintedChromeColorForNode(b);
  if (chromeTint)
    applyTintedChromeColor(v, b, chromeTint);
  if (b.presentationContent)
    applyFrame(v, b);
  return AM_OK;
}
static int ui_remove(void *c, uint32_t p, uint32_t id) {
  AMUIKitViewController *v = VC(c);
  AMUIKitNode *a = N(v, p), *b = N(v, id);
  if (!a || !b || b.view.superview != a.view)
    return AM_ERR_INVALID;
  [a.children removeObjectIdenticalTo:b];
  a.nonzeroChildZCount -= PS_VAL(b, AM_PROP_Z_INDEX) != 0;
  BOOL wasInTintedChrome = !(b.chromeBits & AMC_TINTED) && activeTintedChromeColorForNode(a) != nil;
  b.parent = nil;
  [b.view removeFromSuperview];
  if (wasInTintedChrome)
    restoreTintedChromeSubtree(v, b);
  return AM_OK;
}
static int ui_move(void *c, uint32_t p, uint32_t id, uint32_t at) {
  AMUIKitViewController *vc = VC(c);
  AMUIKitNode *a = N(vc, p), *b = N(vc, id);
  if (!a || !b || b.view.superview != a.view || at >= a.children.count)
    return AM_ERR_INVALID;
  if (a.children[at] != b) {
    [a.children removeObjectIdenticalTo:b];
    [a.children insertObject:b atIndex:at];
    ui_place(a, b, at);
  }
  return AM_OK;
}
static int ui_frame(void *c, uint32_t id, int32_t x, int32_t y, int32_t w,
                    int32_t h) {
  AMUIKitViewController *vc = VC(c);
  AMUIKitNode *n = N(vc, id);
  if (!n)
    return AM_ERR_INVALID;
  CGRect next = CGRectMake(pt(x), pt(y), pt(w), pt(h));
  BOOL needsChromeSync = n.blurView != nil ||
      (!n.chromeTinted && (n.chromeBits & AMC_TINTED));
  if (n.hasAppliedInitialFrame && !n.presentationContent && !needsChromeSync &&
      CGRectEqualToRect(n.layoutFrame, next))
    return AM_OK;
  BOOL wasSuppressed = vc.suppressCallbacks;
  vc.suppressCallbacks = YES;
  n.layoutFrame = next;
  applyFrame(vc, n);
  if (n.kind == AM_VIEW_SCROLL_VIEW || n.kind == AM_VIEW_LAZY_LIST) {
    UIScrollView *s = (UIScrollView *)n.view;
    if (s.contentSize.width != s.bounds.size.width)
      s.contentSize = CGSizeMake(s.bounds.size.width, s.contentSize.height);
  }
  vc.suppressCallbacks = wasSuppressed;
  return AM_OK;
}
static int ui_i32(void *c, uint32_t id, uint16_t p, int32_t x) {
  AMUIKitViewController *vc = VC(c);
  AMUIKitNode *n = N(vc, id);
  if (!n)
    return AM_ERR_INVALID;
  UIView *v = n.view;
  /* Typed Alien-S prop state stores every AM_PROP_* 1..32 in n->_ps: 0 = repeated 1..8 value (skip), 2 = repeated
   * bg / opacity, which re-applies only while a layer animation is in flight. */
  int64_t ps = am_uikit_s_prop_state(n->_ps, 0, p, x);
  if (ps == 0 || (ps == 2 && v.layer.animationKeys.count == 0))
    return AM_OK;
  switch (p) {
  case AM_PROP_BG_RGBA: {
    if (CHROME_ID(n) == AMC_ROOT) {
      applyChromeRootTheme(vc, n, am_uikit_s_rgba_dark(x) != 0);
      break;
    }
    if (n.chromeBits & AMC_OWNS_BG)
      break;
    UIColor *bg = color(x);
    applyVisualProps(vc, n, ^{
      v.backgroundColor = bg;
    }, YES, nil); /* applies immediately when not animating */
    break;
  }
  case AM_PROP_FG_RGBA:
    n.fgColor = color(x);
    (void)setNodeFg(n, nil, 0); /* walks for the tint only on slots 1, 2, 4; a text field keeps its own fg */
    break;
  case AM_PROP_FONT_SIZE_Q4:
  case AM_PROP_FONT_WEIGHT:
    applyFont(vc, n);
    break;
  case AM_PROP_RADIUS_Q4:
    if (CHROME_ID(n) != AMC_TAB_ACTIVE) {
      v.layer.cornerRadius = pt(x);
      if (@available(iOS 13.0, *))
        v.layer.cornerCurve = kCACornerCurveContinuous;
    }
    if (n.blurView || !n.chromeTinted)
      syncChromeLayout(vc, n);
    break;
  case AM_PROP_BORDER_W_Q4:
    if (!(n.chromeBits & AMC_OWNS_BORDER))
      v.layer.borderWidth = pt(x);
    break;
  case AM_PROP_BORDER_RGBA:
    if (!(n.chromeBits & AMC_OWNS_BORDER))
      v.layer.borderColor = color(x).CGColor;
    break;
  case AM_PROP_OPACITY_Q8: {
    CGFloat alpha = (CGFloat)x / 255.0;
    if (v.layer.animationKeys.count != 0 || v.alpha != alpha)
      applyVisualProps(vc, n, ^{
        v.alpha = alpha;
      }, YES, nil);
    break;
  }
  case AM_PROP_Z_INDEX: { /* changed: ps | 4 = was 0, | 8 = now 0 */
    AMUIKitNode *parent = n.parent; /* a nil parent ignores the count update */
    parent.nonzeroChildZCount += (NSUInteger)((ps >> 2) & 1) - (NSUInteger)((ps >> 3) & 1);
    if (parent)
      ui_place(parent, n, [parent.children indexOfObjectIdenticalTo:n]);
    break;
  }
  case AM_PROP_CHECKED:
    if (n.kind == AM_VIEW_TOGGLE) {
      BOOL wasSuppressed = vc.suppressCallbacks;
      vc.suppressCallbacks = YES;
      [(UISwitch *)v setOn:x != 0 animated:NO];
      vc.suppressCallbacks = wasSuppressed;
    }
    break;
  case AM_PROP_ENABLED:
    if ([v isKindOfClass:UIControl.class])
      ((UIControl *)v).enabled = x != 0 && (n.kind != AM_VIEW_TEXT_FIELD || n->_handlers[AM_EV_TEXT_CHANGE] != 0);
    else
      v.userInteractionEnabled = x != 0;
    break;
  case AM_PROP_CLIP:
    v.clipsToBounds = (n.chromeBits & AMC_NO_CLIP) ? NO : (x != 0);
    break;
  case AM_PROP_TEXT_REV:
    (void)am_uikit_s_text_state(n->_tx, 0, x); /* pending revision */
    applyPendingText(VC(c), n);
    break;
  case AM_PROP_MAX_LINES:
    if (n.kind == AM_VIEW_TEXT)
      ((UILabel *)v).numberOfLines = x;
    break;
  case AM_PROP_TEXT_ALIGN: {
    NSTextAlignment a = (NSTextAlignment)am_uikit_s_ui_enum(0, x);
    if (n.kind == AM_VIEW_TEXT)
      ((UILabel *)v).textAlignment = a;
    else if (n.kind == AM_VIEW_TEXT_FIELD)
      ((UITextField *)v).textAlignment = a;
    break;
  }
  case AM_PROP_SCROLL_CONTENT_H:
    if (n.kind == AM_VIEW_SCROLL_VIEW) {
      BOOL wasSuppressed = vc.suppressCallbacks;
      vc.suppressCallbacks = YES;
      n->_ls[AML_CONTENT_H] = x;
      ((UIScrollView *)v).contentSize = CGSizeMake(v.bounds.size.width, pt(x));
      vc.suppressCallbacks = wasSuppressed;
    }
    break;
  case AM_PROP_IMAGE_FIT:
    if (n.kind == AM_VIEW_IMAGE && !n.isIcon)
      ((UIImageView *)v).contentMode = (UIViewContentMode)am_uikit_s_ui_enum(1, x);
    break;
  case AM_PROP_SCALE_Q8:
  case AM_PROP_TRANSLATE_X_Q4:
  case AM_PROP_TRANSLATE_Y_Q4:
  case AM_PROP_ROTATE_Q4:
    applyTransform(vc, n);
    break;
  case AM_PROP_INPUT_TYPE:
  case AM_PROP_RETURN_KEY:
  case AM_PROP_FOCUSED:
    applyTextFieldFormProp(n, p, x);
    break;
  case AM_PROP_NAV_TRANSITION:
    if (v.superview && [vc.modalViews containsObject:v.superview])
      v.superview.tag = (uint8_t)x;
    break;
  case AM_PROP_REFRESHING:
    if (n.refreshControl) {
      if (x != 0) [n.refreshControl beginRefreshing];
      else [n.refreshControl endRefreshing];
    }
    break;
  case AM_PROP_A11Y_TRAITS:
    v.accessibilityTraits = (UIAccessibilityTraits)am_uikit_s_a11y_traits((int64_t)v.accessibilityTraits, x,
        (int64_t)UIAccessibilityTraitHeader, (int64_t)UIAccessibilityTraitSelected, 1);
    v.accessibilityElementsHidden = (x & 4) != 0;
    if (x & 4) v.isAccessibilityElement = NO;
    break;
  default:
    break;
  }
  return AM_OK;
}
static NSString *S(const uint8_t *s, uint16_t n) {
  return n ? [[NSString alloc] initWithBytes:s length:n encoding:NSUTF8StringEncoding] ?: @"" : @"";
}
/* n while it is still vc's live image node owning request generation gen, else nil (a stale async image apply). */
static AMUIKitNode *imageGenOwner(AMUIKitViewController *vc, AMUIKitNode *n, uint64_t gen) {
  return n && N(vc, n.nodeId) == n && n.kind == AM_VIEW_IMAGE && n.imageRequestGen == gen ? n : nil;
}
/* Off-main bundled JPEG/PNG decode into photoAssetCache(); the main-queue apply runs only while node n still owns
 * its current image request generation (placeholder applies fill an empty, non-icon view for the same key).
 * Returns NO when the bundle has no such resource. */
static BOOL decodeBundledOffMain(AMUIKitViewController *vc, AMUIKitNode *n, NSString *key, BOOL placeholder) {
  NSString *bp = [[NSBundle mainBundle] pathForResource:key ofType:@"jpg"];
  if (!bp) bp = [[NSBundle mainBundle] pathForResource:key ofType:@"png"];
  if (!bp) return NO;
  NSString *keyCopy = [key copy];
  NSString *pathCopy = [bp copy];
  uint64_t reqGen = n.imageRequestGen;
  __weak AMUIKitViewController *wvc = vc;
  __weak AMUIKitNode *wn = n;
  [photoDecodeQueue() addOperationWithBlock:^{
    AMUIKitNode *bn = wn;
    if (!wvc || !bn || bn.imageRequestGen != reqGen) return;
    UIImage *ready = [photoAssetCache() objectForKey:keyCopy];
    if (!ready) {
      UIImage *raw = [UIImage imageWithContentsOfFile:pathCopy];
      if (!raw || bn.imageRequestGen != reqGen) return;
      ready = preparedForDisplay(raw);
      cachePhoto(ready, keyCopy);
    }
    if (bn.imageRequestGen != reqGen) return;
    dispatch_async(dispatch_get_main_queue(), ^{
      AMUIKitNode *sn = imageGenOwner(wvc, wn, reqGen);
      UIImageView *siv = (UIImageView *)sn.view;
      if (sn && (!placeholder || (!siv.image && !sn.isIcon && [sn.imagePlaceholder isEqualToString:keyCopy])))
        siv.image = ready;
    });
  }];
  return YES;
}
/* Shows n's bundled placeholder (none for an icon): a photoAssetCache() or UIImage imageNamed hit now, else the view
 * clears while decodeBundledOffMain decodes it off main (applied only into a still-empty view). */
static void showPlaceholder(AMUIKitViewController *vc, AMUIKitNode *n, UIImageView *iv) {
  NSString *k = n.isIcon ? nil : n.imagePlaceholder;
  UIImage *ph = k.length ? [photoAssetCache() objectForKey:k] : nil;
  UIImage *named = ph || !k.length ? nil : [UIImage imageNamed:k];
  if (named)
    cachePhoto(named, k);
  ph = ph ?: named;
  if (iv.image != ph || iv.layer.contents == nil) /* same check as the cached asset: refresh missing contents */
    iv.image = ph;
  if (!ph && k.length)
    (void)decodeBundledOffMain(vc, n, k, YES);
}
/* Bundled asset `key` (non-empty; the caller cancelled the previous load): a photoAssetCache() hit, else UIImage
 * imageNamed when tryNamed, else the placeholder while decodeBundledOffMain decodes the asset off main. */
static void loadBundledImageOffMain(AMUIKitViewController *vc, AMUIKitNode *n,
                                    UIImageView *iv, NSString *assetKey, BOOL tryNamed) {
  UIImage *im = [photoAssetCache() objectForKey:assetKey];
  UIImage *named = im || !tryNamed ? nil : [UIImage imageNamed:assetKey];
  if (named)
    cachePhoto(named, assetKey);
  if (named || (im && (iv.image != im || iv.layer.contents == nil))) {
    iv.image = named ?: im;
    prefetchBundledPhotoSiblings(assetKey);
  }
  if (im || named)
    return;
  showPlaceholder(vc, n, iv);
  if (decodeBundledOffMain(vc, n, assetKey, NO))
    prefetchBundledPhotoSiblings(assetKey);
}
/* Allowlisted fetch of x (am_uikit_s_img_src route 5: a valid https:// URI) for n's request generation reqGen: an
 * unparsable URL or a host outside the image allowlist shows the placeholder, a photoAssetCache() hit applies now,
 * else the gated, decoded body applies on main while n still owns reqGen. */
static void fetchRemoteImage(AMUIKitViewController *vc, AMUIKitNode *n, UIImageView *iv, NSString *x,
                             uint64_t reqGen) {
  NSURL *url = [NSURL URLWithString:x];
  if (!url.host || ![vc.allowedImageHostSet containsObject:url.host]) {
    showPlaceholder(vc, n, iv);
    return;
  }
  UIImage *cached = [photoAssetCache() objectForKey:x];
  if (cached) {
    iv.image = cached;
    return;
  }
  if (!vc.imageSession) {
    NSURLSessionConfiguration *sc = [NSURLSessionConfiguration ephemeralSessionConfiguration];
    sc.HTTPCookieAcceptPolicy = NSHTTPCookieAcceptPolicyNever;
    sc.URLCache = nil;
    AMAllowlistedImageSessionDelegate *del = [[AMAllowlistedImageSessionDelegate alloc] init];
    del.controller = vc;
    vc.imageSession = [NSURLSession sessionWithConfiguration:sc delegate:del delegateQueue:nil];
  }
  __weak AMUIKitViewController *wvc = vc;
  __weak AMUIKitNode *wn = n;
  NSURLSessionDataTask *task = [vc.imageSession dataTaskWithURL:url
      completionHandler:^(NSData *data, NSURLResponse *resp, NSError *err) {
        /* Typed Alien-S: check status/length before data.bytes (avoids O(n) NSData flatten on reject). */
        NSInteger sc = [resp isKindOfClass:[NSHTTPURLResponse class]] ? ((NSHTTPURLResponse *)resp).statusCode : 0;
        NSUInteger dl = data.length;
        if (err || sc != 200 || dl == 0 || dl > (4U << 20) || !am_uikit_s_img_gate(data.bytes, (int64_t)dl, 0, sc, 0))
          return;
        UIImage *decoded = [UIImage imageWithData:data];
        CGImageRef cg = decoded.CGImage;
        int64_t cost = cg ? am_uikit_s_img_gate(NULL, 0, 1, (int64_t)CGImageGetWidth(cg),
                                                (int64_t)CGImageGetHeight(cg)) : 0;
        if (cost <= 0)
          return;
        UIImage *ready = preparedForDisplay(decoded);
        [photoAssetCache() setObject:ready forKey:x cost:(NSUInteger)cost];
        dispatch_async(dispatch_get_main_queue(), ^{
          UIImageView *siv = (UIImageView *)imageGenOwner(wvc, wn, reqGen).view; /* nil once stale */
          siv.image = ready;
        });
      }];
  n.imageTask = task;
  [task resume];
}
static int ui_str(void *c, uint32_t id, uint16_t p, const uint8_t *s,
                  uint16_t z) {
  AMUIKitViewController *vc = VC(c);
  AMUIKitNode *n = N(vc, id);
  if (!n)
    return AM_ERR_INVALID;
  NSString *x = S(s, z);
  if (p == AM_PROP_TEXT) {
    int64_t ts = am_uikit_s_view_slot(n.kind, 0, 3); /* Typed Alien-S applyFont targets: 1 button, 2 label, 3 field */
    UILabel *lb = ts == 2 ? (UILabel *)n.view : nil;
    UIButton *btn = ts == 1 ? (UIButton *)n.view : nil;
    if (lb && ![lb.text isEqualToString:x]) /* a nil text never equals x */
      lb.text = x;
    if (btn && ![[btn titleForState:UIControlStateNormal] isEqualToString:x])
      [UIView performWithoutAnimation:^{
        [btn setTitle:x forState:UIControlStateNormal];
      }];
    if (ts == 3) {
      n.pendingText = x;
      applyPendingText(vc, n);
    }
  } else if (p == AM_PROP_PLACEHOLDER && n.kind == AM_VIEW_TEXT_FIELD)
    ((UITextField *)n.view).placeholder = x;
  else if (p == AM_PROP_IMAGE_PLACEHOLDER && n.kind == AM_VIEW_IMAGE) {
    n.imagePlaceholder = x;
    if (!((UIImageView *)n.view).image)
      showPlaceholder(vc, n, (UIImageView *)n.view);
  } else if ((p == AM_PROP_ASSET_ID || p == AM_PROP_IMAGE_URI) && n.kind == AM_VIEW_IMAGE) {
    /* Every source write cancels the remote fetch and bumps the request generation, so any in-flight bundled asset or
     * placeholder decode / apply goes stale, also when an empty URI keeps an icon. */
    uint64_t reqGen = cancelImageLoad(vc, n);
    BOOL uri = p == AM_PROP_IMAGE_URI;
    /* Route (b, bl) = the UTF-8 bytes of x: S() drops one leading BOM, and invalid UTF-8 decodes to @"". */
    int bom = z >= 3 && s[0] == 0xEF && s[1] == 0xBB && s[2] == 0xBF ? 3 : 0;
    const uint8_t *b = bom ? s + 3 : s;
    uint16_t bl = x.length ? (uint16_t)(z - bom) : 0;
    int64_t f = (uri ? 1 : 0) | (n.isIcon ? 2 : 0) | (uri && am_ios_valid_image_uri(b, bl) ? 4 : 0) |
                (PS_HAS(n, AM_PROP_IMAGE_FIT) ? 8 : 0);
    /* Typed Alien-S route: 0 keep, 1 icon, 2 / 3 bundled asset (2 tries imageNamed), 4 placeholder, 5 https fetch |
     * 8 set the content mode (bits 4..5) and clip unless an icon | key offset << 8 (icon name / bundle key). */
    int64_t r = am_uikit_s_img_src(b, bl, f, PS_VAL(n, AM_PROP_IMAGE_FIT));
    if (r <= 0)
      return AM_OK;
    UIImageView *iv = (UIImageView *)n.view;
    uint16_t off = (uint16_t)(r >> 8);
    NSString *key = off ? [x substringFromIndex:off] : x; /* ASCII icon: / bundle:// prefix: off bytes == off units */
    n.isIcon = (r & 7) == 1;
    if ((r & 8) && iv.contentMode != (UIViewContentMode)((r >> 4) & 3))
      iv.contentMode = (UIViewContentMode)((r >> 4) & 3);
    if ((r & 8) && iv.clipsToBounds == n.isIcon)
      iv.clipsToBounds = !n.isIcon;
    UIColor *chromeTint = n.isIcon ? activeTintedChromeColorForNode(n) : nil;
    iv.tintColor = !n.isIcon ? nil : chromeTint ?: (PS_HAS(n, AM_PROP_FG_RGBA) ? n.fgColor : UIColor.labelColor);
    switch (r & 7) {
    case 1: {
      UIImage *tmpl = sfTemplate(key, CHROME_ID(n) == AMC_HEART_BURST); /* 68 pt burst */
      if (iv.image != tmpl || (tmpl != nil && iv.layer.contents == nil))
        iv.image = tmpl;
      break;
    }
    case 2:
    case 3:
      loadBundledImageOffMain(vc, n, iv, key, (r & 7) == 2);
      break;
    case 4:
      showPlaceholder(vc, n, iv);
      break;
    case 5:
      fetchRemoteImage(vc, n, iv, x, reqGen);
      break;
    }
  } else if (p == AM_PROP_A11Y_LABEL)
    n.view.accessibilityLabel = x;
  else if (p == AM_PROP_A11Y_ROLE) {
    if ([x hasPrefix:@"chrome:"]) {
      applyChromeRole(vc, n, x);
    } else {
      clearChromeRole(vc, n);
      const UIAccessibilityTraits rt[7] = {UIAccessibilityTraitNone, UIAccessibilityTraitButton,
          UIAccessibilityTraitImage, UIAccessibilityTraitHeader, UIAccessibilityTraitLink,
          UIAccessibilityTraitStaticText, UIAccessibilityTraitUpdatesFrequently};
      /* O(1) gate before UTF-8: every recognized role is ASCII, 4..11 B (the leaf rejects anything else). */
      NSData *rd = x.length >= 4 && x.length <= 11 ? [x dataUsingEncoding:NSUTF8StringEncoding] : nil;
      int64_t row = am_uikit_s_a11y_role(rd.bytes, (int64_t)rd.length);
      n.view.accessibilityTraits = (UIAccessibilityTraits)am_uikit_s_a11y_traits((int64_t)rt[row],
          n->_ps[AM_PROP_A11Y_TRAITS], (int64_t)UIAccessibilityTraitHeader, (int64_t)UIAccessibilityTraitSelected, 0);
    }
  }
  else if (p == AM_PROP_TEST_ID)
    n.view.accessibilityIdentifier = x;
  else if (p == AM_PROP_NATIVE_KIND && n.kind == AM_VIEW_NATIVE) {
    n.nativeKind = x;
    mountNativeHostedViewIfReady(vc, n);
  } else if (p == AM_PROP_NATIVE_CONFIG && n.kind == AM_VIEW_NATIVE) {
    n.nativeConfig = x;
    if (n.nativeMounted && n.nativeHostedView && n.nativeKind) {
      AMUIKitNativeFactory *f = vc.nativeViewFactories[n.nativeKind];
      if (f && f.updateBlock) {
        @try {
          f.updateBlock(n.nativeHostedView, x);
        } @catch (NSException *ex) {
          (void)ex;
          destroyNativeHostedView(vc, n);
        }
      }
    }
  }
  return AM_OK;
}
static int ui_unset(void *c, uint32_t id, uint16_t p) {
  if (p == AM_PROP_NAV_TRANSITION) /* unset == the host default push slide 2 (prop state init), as the tag */
    return ui_i32(c, id, p, 2);
  if (am_profile_prop_i32_admitted(AM_PROFILE_UI_V1, p))
    return ui_i32(c, id, p, am_prop_i32_default(p));
  static const uint8_t e[1] = {0};
  return ui_str(c, id, p, e, 0);
}
static int ui_bind(void *c, uint32_t id, uint8_t ev, uint32_t hd, uint32_t ep,
                   uint64_t incarnation, uint32_t gen, uint32_t jump) {
  AMUIKitViewController *vc = VC(c);
  AMUIKitNode *n = N(vc, id);
  if (!n || ev > AM_EV_KIND_MAX_UI || !am_profile_event_bindable(AM_PROFILE_UI_V1, n.kind, ev))
    return AM_ERR_INVALID;
  n->_handlers[ev] = hd;
  (void)ep; /* the reconciler checks every event's view epoch (am_ios_s_event_op); no per-binding copy */
  if (ev == AM_EV_SCROLL)
    (void)am_uikit_s_list_state(n->_ls, 1, NULL, (int64_t)incarnation, gen, jump);
  /* Typed Alien-S recognizer plan: slot | count << 4 | class << 8 | require-fail peer + 1 << 12 | 0x10000 peer waits;
   * gc = {taps required, long-press duration, allowable movement, 4 swipe directions}. */
  double gc[7];
  int64_t gb = am_uikit_s_gesture_bind(ev, n.kind, gc);
  if (ev == AM_EV_TAP && n.kind == AM_VIEW_BUTTON) {
    UIButton *b = (UIButton *)n.view;
    [b removeTarget:vc action:@selector(touchFired:) forControlEvents:UIControlEventTouchUpInside];
    if (hd)
      [b addTarget:vc action:@selector(touchFired:) forControlEvents:UIControlEventTouchUpInside];
  } else if (gb > 0 && ((gb >> 8) & 15) >= 1 && ((gb >> 8) & 15) <= 5 && (gb & 15) + ((gb >> 4) & 15) <= AMG_SLOTS &&
             ((gb >> 12) & 15) <= AMG_SLOTS) {
    Class cls[5] = {UITapGestureRecognizer.class, UIPinchGestureRecognizer.class, UIPanGestureRecognizer.class,
                    UILongPressGestureRecognizer.class, UISwipeGestureRecognizer.class};
    int64_t pr = ((gb >> 12) & 15) - 1;
    for (int64_t k = 0, s = gb & 15; k < ((gb >> 4) & 15); ++k, ++s) {
      UIGestureRecognizer *g = hd ? [[cls[((gb >> 8) & 15) - 1] alloc] initWithTarget:vc action:@selector(touchFired:)]
                                  : nil;
      if ([g isKindOfClass:UITapGestureRecognizer.class])
        ((UITapGestureRecognizer *)g).numberOfTapsRequired = (NSUInteger)gc[0];
      if ([g isKindOfClass:UILongPressGestureRecognizer.class]) {
        ((UILongPressGestureRecognizer *)g).minimumPressDuration = gc[1];
        ((UILongPressGestureRecognizer *)g).allowableMovement = gc[2];
      }
      if (k < 4 && [g isKindOfClass:UISwipeGestureRecognizer.class])
        ((UISwipeGestureRecognizer *)g).direction = (UISwipeGestureRecognizerDirection)gc[3 + k];
      if (g && pr >= 0 && n->_gr[pr]) {
        if (gb & 0x10000) [n->_gr[pr] requireGestureRecognizerToFail:g];
        else [g requireGestureRecognizerToFail:n->_gr[pr]];
      }
      if (n->_gr[s]) [n.view removeGestureRecognizer:n->_gr[s]]; /* swap the slot: detach, attach (nil unbinds) */
      if (g) {
        n.view.userInteractionEnabled = n->_ps[AM_PROP_ENABLED] != 0;
        [n.view addGestureRecognizer:g];
      }
      n->_gr[s] = g;
    }
  } else if (ev == AM_EV_REFRESH && (n.kind == AM_VIEW_SCROLL_VIEW || n.kind == AM_VIEW_LAZY_LIST)) {
    UIScrollView *sv = (UIScrollView *)n.view;
    if (hd) {
      if (!n.refreshControl) {
        UIRefreshControl *rc = [[UIRefreshControl alloc] init];
        [rc addTarget:vc action:@selector(touchFired:) forControlEvents:UIControlEventValueChanged];
        n.refreshControl = rc;
        sv.refreshControl = rc;
        if (n->_ps[AM_PROP_REFRESHING]) [rc beginRefreshing];
      }
    } else if (n.refreshControl) {
      [n.refreshControl endRefreshing];
      sv.refreshControl = nil;
      n.refreshControl = nil;
    }
  }
  if (ev == AM_EV_TEXT_CHANGE && n.kind == AM_VIEW_TEXT_FIELD)
    ((UITextField *)n.view).enabled = n->_ps[AM_PROP_ENABLED] != 0 && hd != 0;
  return AM_OK;
}
static int ui_tap(void *c, uint32_t id, uint32_t hd, uint32_t ep) {
  return ui_bind(c, id, AM_EV_TAP, hd, ep, 0, 0, 0);
}
#include "AMUIKitHostPresent.h"

@implementation AMUIKitViewController
- (instancetype)initWithPolicyMask:(uint32_t)mask {
  return [self initWithProfile:AM_PROFILE_LEGACY_V1 policyMask:mask slabConfig:&AM_SLAB_MAX];
}
- (instancetype)initWithPolicyMask:(uint32_t)mask
                        slabConfig:(const AmSlabConfig *)cfg {
  return [self initWithProfile:AM_PROFILE_LEGACY_V1 policyMask:mask slabConfig:cfg];
}
- (instancetype)initWithProfile:(uint32_t)profile
                     policyMask:(uint32_t)mask
                     slabConfig:(const AmSlabConfig *)cfg {
  if ((self = [super init])) {
    _uiProfile = profile;
    _modalViews = [NSMutableArray new];
    _presentedSheets = [NSMutableArray new];
    _nativeViewFactories = [NSMutableDictionary new];
    _nativeEffectHandlers = [NSMutableDictionary new];
    _displayScaleQ4 = AM_SCALE_Q4_MIN;
    _measureAttrCache = [NSCache new];
    _measureAttrCache.countLimit = 128; /* feeds and chats stay well under a few dozen font variants */
    _measureAttrCache.name = @"com.alien.touch.ui_measure.attrs";
    _measureSizeCache = [NSCache new];
    _measureSizeCache.countLimit = 256;
    _measureSizeCache.name = @"com.alien.touch.ui_measure.sizes";
    for (int k = AMP_LABEL; k <= AMP_BOX; ++k)
      _pools[k] = [NSMutableArray arrayWithCapacity:64];
    AMUIKitOps o = am_uikit_host_ops();
    const AmSlabConfig *effective = (cfg != NULL) ? cfg : &AM_SLAB_MAX;
    _alienHost = am_ios_host_create_with_config_profile(profile, mask, &o,
                                                        (__bridge void *)self, effective);
    NSNotificationCenter *nc = NSNotificationCenter.defaultCenter;
    [nc addObserver:self selector:@selector(contentSizeCategoryDidChange:)
               name:UIContentSizeCategoryDidChangeNotification object:nil];
    [nc addObserver:self selector:@selector(keyboardWillChangeFrame:) name:UIKeyboardWillChangeFrameNotification
             object:nil];
    [nc addObserver:self selector:@selector(keyboardWillHide:) name:UIKeyboardWillHideNotification object:nil];
  }
  return self;
}
- (void)setAllowedImageHosts:(NSArray<NSString *> *)hosts {
  _allowedImageHostSet = hosts ? [NSSet setWithArray:hosts] : nil;
}
- (void)setAllowedDeepLinkHosts:(NSArray<NSString *> *)hosts {
  _allowedDeepLinkHostSet = hosts ? [NSSet setWithArray:hosts] : nil;
}
- (BOOL)handleDeepLinkURL:(NSURL *)url {
  if (!_alienHost || !url || ![url.scheme isEqualToString:@"https"]) return NO;
  if (!_allowedDeepLinkHostSet || !url.host || ![_allowedDeepLinkHostSet containsObject:url.host]) return NO;
  if (url.query != nil || url.fragment != nil || url.port != nil ||
      url.user != nil || url.password != nil) return NO;
  /* Validate raw absoluteString directly so NSURL.path cannot percent-decode or canonicalize (sec. A.5.4).
   * O(1) gate before UTF-8: rawHost must equal url.host and the route is <= 2048 UTF-8 B (>= its UTF-16 units). */
  NSString *raw = url.absoluteString;
  NSData *rd = raw.length <= 8U + 2048U + url.host.length ? [raw dataUsingEncoding:NSUTF8StringEncoding] : nil;
  const uint8_t *rb = rd.bytes;
  int64_t sl = am_uikit_s_deep_link(rb, (int64_t)rd.length); /* Typed Alien-S: "https://", no ?#%@:\, first '/' */
  if (sl < 0) return NO;
  NSString *rawHost = [[NSString alloc] initWithBytes:rb + 8 length:(NSUInteger)sl - 8U encoding:NSUTF8StringEncoding];
  if (!rawHost || ![rawHost isEqualToString:url.host] || ![_allowedDeepLinkHostSet containsObject:rawHost]) return NO;
  const uint8_t *path = sl < (int64_t)rd.length ? rb + sl : (const uint8_t *)"/";
  size_t pathLen = sl < (int64_t)rd.length ? rd.length - (size_t)sl : 1U;
  if (!am_ios_valid_deep_link_route(path, pathLen)) return NO;
  int rc = am_ios_host_enqueue_deep_link(_alienHost, path, (uint16_t)pathLen);
  if (rc != AM_OK) return NO;
  (void)am_ios_host_drain_deep_link(_alienHost, 0);
  [self dispatchCommittedEffects];
  return YES;
}
- (void)registerNativeViewKind:(NSString *)kind
                        create:(AMNativeViewCreateBlock)createBlock
                        update:(AMNativeViewUpdateBlock)updateBlock
                       destroy:(AMNativeViewDestroyBlock)destroyBlock {
  if (!kind.length || !createBlock) return;
  AMUIKitNativeFactory *f = [[AMUIKitNativeFactory alloc] init];
  f.createBlock = createBlock;
  f.updateBlock = updateBlock;
  f.destroyBlock = destroyBlock;
  _nativeViewFactories[kind] = f;
}
- (void)registerNativeEffectService:(NSString *)serviceId
                            handler:(AMNativeEffectHandlerBlock)handler {
  if (!serviceId.length || !handler) return;
  _nativeEffectHandlers[serviceId] = [handler copy];
}
- (void)registerStandardNativeEffects {
  __weak AMUIKitViewController *weakSelf = self;
  [self registerNativeEffectService:@"native.clipboard"
                            handler:^(uint32_t eid, NSString *svc, NSString *body, AMNativeEffectCompleteBlock done) {
    (void)eid; (void)svc;
    NSData *d = [(body ?: @"") dataUsingEncoding:NSUTF8StringEncoding];
    AmNativeServiceArgs args;
    if (!d || am_validate_native_service_json("native.clipboard", d.bytes, d.length, &args) != AM_OK) {
      done(AM_ERR_DISPATCH_FAILED, @"invalid clipboard payload");
      return;
    }
    NSString *txt = [[NSString alloc] initWithBytes:args.text length:args.text_len encoding:NSUTF8StringEncoding];
    UIPasteboard.generalPasteboard.string = txt ?: @"";
    done(AM_OK, @"");
  }];
  [self registerNativeEffectService:@"native.open_url"
                            handler:^(uint32_t eid, NSString *svc, NSString *body, AMNativeEffectCompleteBlock done) {
    (void)eid; (void)svc;
    NSData *d = [(body ?: @"") dataUsingEncoding:NSUTF8StringEncoding];
    AmNativeServiceArgs args;
    if (!d || am_validate_native_service_json("native.open_url", d.bytes, d.length, &args) != AM_OK) {
      done(AM_ERR_DISPATCH_FAILED, @"invalid url payload");
      return;
    }
    NSString *us = [[NSString alloc] initWithBytes:args.url length:args.url_len encoding:NSUTF8StringEncoding];
    NSURL *u = us ? [NSURL URLWithString:us] : nil;
    if (!u) { done(AM_ERR_DISPATCH_FAILED, @"bad url"); return; }
    [UIApplication.sharedApplication openURL:u options:@{} completionHandler:^(BOOL ok) {
      done(ok ? AM_OK : AM_ERR_UNAVAILABLE, @"");
    }];
  }];
  [self registerNativeEffectService:@"native.share"
                            handler:^(uint32_t eid, NSString *svc, NSString *body, AMNativeEffectCompleteBlock done) {
    (void)eid; (void)svc;
    AMUIKitViewController *strongSelf = weakSelf;
    NSData *d = [(body ?: @"") dataUsingEncoding:NSUTF8StringEncoding];
    AmNativeServiceArgs args;
    if (!strongSelf || !d || am_validate_native_service_json("native.share", d.bytes, d.length, &args) != AM_OK) {
      done(AM_ERR_DISPATCH_FAILED, @"invalid share payload");
      return;
    }
    NSMutableArray *items = [NSMutableArray new];
    if (args.has_text) {
      NSString *t = [[NSString alloc] initWithBytes:args.text length:args.text_len encoding:NSUTF8StringEncoding];
      if (t) [items addObject:t];
    }
    if (args.has_url) {
      NSString *us = [[NSString alloc] initWithBytes:args.url length:args.url_len encoding:NSUTF8StringEncoding];
      NSURL *u = us ? [NSURL URLWithString:us] : nil;
      if (u) [items addObject:u];
    }
    UIActivityViewController *avc = [[UIActivityViewController alloc] initWithActivityItems:items
                                                                       applicationActivities:nil];
    avc.completionWithItemsHandler = ^(UIActivityType at, BOOL completed, NSArray *ri, NSError *err) {
      (void)at; (void)ri; (void)err;
      done(completed ? AM_OK : AM_ERR_CANCELLED, @"");
    };
    UIPopoverPresentationController *pop = avc.popoverPresentationController;
    if (pop && strongSelf.view) {
      pop.sourceView = strongSelf.view;
      pop.sourceRect = CGRectMake(CGRectGetMidX(strongSelf.view.bounds), CGRectGetMidY(strongSelf.view.bounds), 1.0,
                                  1.0);
      pop.permittedArrowDirections = 0;
    }
    [strongSelf presentViewController:avc animated:YES completion:nil];
  }];
}
- (void)dispatchCommittedEffects {
  if (!_alienHost) return;
  const uint8_t *ef = NULL;
  uint32_t len = 0;
  if (am_ios_host_read_effects(_alienHost, &ef, &len) != AM_OK || len <= AM_AMEF_HDR_SIZE)
    return;
  NSData *copy = [NSData dataWithBytes:ef length:len];
  if (am_ios_host_ack_effects(_alienHost) != AM_OK) return;
  const uint8_t *b = (const uint8_t *)copy.bytes;
  int64_t ec[7] = {0}; /* Alien-S cursor: pos (0 = AMEF header), eid, payload, svc len, plen, records left, epoch */
  __weak AMUIKitViewController *weakSelf = self;
  int64_t er;
  while ((er = am_uikit_s_amef_next(b, (int64_t)copy.length, ec)) >= 0) {
    if (er == 0) continue;
    uint32_t eid = (uint32_t)ec[1], codeEpoch = (uint32_t)ec[6];
    const uint8_t *p = b + ec[2];
    NSUInteger lf = (NSUInteger)ec[3], plen = (NSUInteger)ec[4];
    NSString *svc = [[NSString alloc] initWithBytes:p length:lf encoding:NSUTF8StringEncoding];
    NSString *body = [[NSString alloc] initWithBytes:p + lf + 1 length:plen - lf - 1 encoding:NSUTF8StringEncoding];
    AMNativeEffectHandlerBlock h = svc ? _nativeEffectHandlers[svc] : nil;
    __block BOOL completed = NO;
    AMNativeEffectCompleteBlock done = ^(int32_t status, NSString *detail) {
      dispatch_block_t reply = ^{
        if (completed) return;
        completed = YES;
        AMUIKitViewController *strongSelf = weakSelf;
        if (!strongSelf || !strongSelf.alienHost) return;
        NSData *dd = [(detail ?: @"") dataUsingEncoding:NSUTF8StringEncoding];
        uint16_t dlen = (uint16_t)am_uikit_s_utf8_clamp(dd.bytes, (int64_t)dd.length, UINT16_MAX);
        (void)am_ios_host_send_effect_result(strongSelf.alienHost, eid, status, codeEpoch,
                                             dd ? dd.bytes : NULL, dlen, 0);
      };
      if ([NSThread isMainThread]) reply();
      else dispatch_async(dispatch_get_main_queue(), reply);
    };
    if (h) h(eid, svc, body ?: @"", done);
    else done(AM_ERR_POLICY_DENIED, @"unregistered service");
  }
}
- (void)viewDidLoad {
  [super viewDidLoad];
  self.view.backgroundColor = UIColor.systemBackgroundColor;
}
- (UIStatusBarStyle)preferredStatusBarStyle {
  return self.overrideUserInterfaceStyle == UIUserInterfaceStyleDark
             ? UIStatusBarStyleLightContent
             : UIStatusBarStyleDarkContent;
}
#ifndef ALIEN_TOUCH_AOT_ONLY
- (int)loadBytecodeData:(NSData *)d {
  return _alienHost && d.length
             ? am_ios_host_load_bytecode(_alienHost, d.bytes, d.length)
             : AM_ERR_INVALID;
}
#endif
- (int)registerAotModule:(const AmAotVTable *)vtable {
  return _alienHost && vtable
             ? am_ios_host_register_aot(_alienHost, vtable)
             : AM_ERR_INVALID;
}
#if !defined(ALIEN_TOUCH_RELEASE) && !defined(ALIEN_TOUCH_AOT_ONLY)
- (int)hotReloadDiffWithBytecodeData:(NSData *)d {
  if (!_alienHost || !d.length) return AM_ERR_INVALID;
  [CATransaction begin];
  [CATransaction setDisableActions:YES];
  int rc = am_ios_host_hot_reload_diff(_alienHost, d.bytes, d.length, NULL, 0);
  [CATransaction commit];
  if (rc == AM_OK) {
    [self clearDevErrorHud];
    [self dispatchCommittedEffects];
  }
  return rc;
}
- (int)hotReloadLiveWithBytecodeData:(NSData *)d flags:(uint32_t)flags {
  if (!_alienHost || !d.length) return AM_ERR_INVALID;
  AmLiveReloadReport rep;
  [CATransaction begin];
  [CATransaction setDisableActions:YES];
  int rc = am_ios_host_hot_reload_live(_alienHost, d.bytes, d.length, flags, &rep);
  [CATransaction commit];
  if (rc == AM_OK) {
    [self clearDevErrorHud];
    [self dispatchCommittedEffects];
  }
  return rc;
}
- (int)hotReloadDeltaAmdp:(NSData *)amdp
                 baseAmbc:(NSData *)baseAmbc
                    flags:(uint32_t)flags
                  outAmbc:(NSData **)outAmbc {
  if (!_alienHost || !amdp.length || !baseAmbc.length) return AM_ERR_INVALID;
  if (baseAmbc.length > AM_BC_MAX_BYTES || amdp.length > AM_BC_MAX_BYTES) return AM_ERR_INVALID;
  size_t cap = baseAmbc.length + amdp.length * 2U + 4096U;
  if (cap > AM_BC_MAX_BYTES) cap = AM_BC_MAX_BYTES;
  NSMutableData *patched = [NSMutableData dataWithLength:cap];
  if (!patched) return AM_ERR_OOM;
  size_t patchedLen = 0;
  int rc = am_bc_apply_delta(baseAmbc.bytes, baseAmbc.length,
                             amdp.bytes, amdp.length,
                             patched.mutableBytes, cap, &patchedLen);
  if (rc != AM_OK) return rc;
  patched.length = patchedLen;
  rc = [self hotReloadLiveWithBytecodeData:patched flags:flags];
  if (rc == AM_OK && outAmbc != NULL) *outAmbc = [patched copy];
  return rc;
}
- (void)showDevErrorHud:(NSString *)message {
  UILabel *lbl = _devErrorHudLabel;
  if (!lbl) {
    lbl = [[UILabel alloc] initWithFrame:CGRectZero];
    lbl.numberOfLines = 3;
    lbl.font = [UIFont monospacedSystemFontOfSize:11.0 weight:UIFontWeightSemibold];
    lbl.textColor = [UIColor whiteColor];
    lbl.backgroundColor = [UIColor colorWithRed:0.65 green:0.10 blue:0.12 alpha:0.94];
    lbl.layer.cornerRadius = 10.0;
    lbl.layer.masksToBounds = YES;
    lbl.textAlignment = NSTextAlignmentLeft;
    _devErrorHudLabel = lbl;
  }
  if (lbl.superview != self.view) [self.view addSubview:lbl];
  lbl.text = [NSString stringWithFormat:@"  AlienTouch: %@", message ?: @"compile error"];
  CGFloat top = self.view.safeAreaInsets.top + 8.0;
  CGFloat w = MAX(120.0, self.view.bounds.size.width - 24.0);
  lbl.frame = CGRectMake(12.0, top, w, 46.0);
  [self.view bringSubviewToFront:lbl];
}
- (void)clearDevErrorHud {
  if (_devErrorHudLabel) {
    [_devErrorHudLabel removeFromSuperview];
    _devErrorHudLabel = nil;
  }
}
- (int)startGestureTape {
  return _alienHost ? am_ios_host_tape_start(_alienHost) : AM_ERR_INVALID;
}
- (void)stopGestureTape {
  if (_alienHost) (void)am_ios_host_tape_stop(_alienHost);
}
- (uint32_t)gestureTapeCount {
  return _alienHost ? am_ios_host_tape_count(_alienHost) : 0U;
}
- (int)hotReloadReplayTapeWithBytecodeData:(NSData *)d flags:(uint32_t)flags {
  if (!_alienHost || !d.length) return AM_ERR_INVALID;
  AmTapeReplayReport rep;
  int rc = am_ios_host_tape_replay_reload(_alienHost, d.bytes, d.length, flags, &rep);
  if (rc == AM_OK) {
    [self clearDevErrorHud];
    [self dispatchCommittedEffects];
  } else if (rep.failed_turn_idx >= 0) {
    /* The host rolled back; keep the last good UI and name the trapping turn. */
    [self showDevErrorHud:[NSString stringWithFormat:@"gesture replay trapped at turn %d (rc=%d)",
                                                     (int)rep.failed_turn_idx, rc]];
  }
  return rc;
}
#endif
- (void)keyboardWillChangeFrame:(NSNotification *)note {
  NSValue *v = note.userInfo[UIKeyboardFrameEndUserInfoKey];
  if (!v || !self.viewIfLoaded.window) return;
  CGRect endScreen = v.CGRectValue;
  CGRect endLocal = [self.view convertRect:endScreen fromView:nil];
  _keyboardBottomPt = am_uikit_s_kb_inset(self.view.bounds.size.width, self.view.bounds.size.height,
                                          endLocal.origin.y, endLocal.size.width, endLocal.size.height);
  (void)[self sendViewportRequestReset:NO];
}
- (void)keyboardWillHide:(NSNotification *)note {
  (void)note;
  _keyboardBottomPt = 0.0;
  (void)[self sendViewportRequestReset:NO];
}
- (void)viewSafeAreaInsetsDidChange {
  [super viewSafeAreaInsetsDidChange];
  (void)[self sendViewportRequestReset:NO];
}
- (int)sendViewportRequestReset:(BOOL)reset {
  NSCAssert([NSThread isMainThread], @"Alien viewport off main thread");
  UIView *view = self.viewIfLoaded;
  if (!_alienHost || !view.window || view.bounds.size.width <= 0)
    return AM_ERR_INVALID;
  UIEdgeInsets x = view.safeAreaInsets;
  /* Typed Alien-S batch Q4: {width, height, top, bottom, left, right, keyboard, display scale}. */
  const double pts[8] = {view.bounds.size.width, view.bounds.size.height, x.top, x.bottom, x.left, x.right,
                         _keyboardBottomPt, view.traitCollection.displayScale};
  int32_t q[8] = {0};
  (void)am_uikit_s_q4_vec(pts, (uint32_t *)(void *)q, 8);
  _displayScaleQ4 = MAX(AM_SCALE_Q4_MIN, q[7]);
  if (_uiProfile == AM_PROFILE_WAVE3_V1) {
    int rc = am_ios_host_send_viewport_insets(_alienHost, q[0], q[1], q[2], q[3], q[4], q[5], q[6], _displayScaleQ4,
                                              reset, 0);
    if (rc == AM_OK) (void)am_ios_host_drain_deep_link(_alienHost, 0);
    return rc;
  }
  if (reset)
    return am_ios_host_send_viewport_reset(_alienHost, q[0], q[1], q[2], q[3], _displayScaleQ4);
  return am_ios_host_send_viewport(_alienHost, q[0], q[1], q[2], q[3], _displayScaleQ4);
}
- (void)viewDidLayoutSubviews {
  [super viewDidLayoutSubviews];
  int r = [self sendViewportRequestReset:NO];
  if (r != AM_OK && r != AM_ERR_INVALID)
    NSLog(@"Alien viewport: %d", r);
}
- (void)contentSizeCategoryDidChange:(NSNotification *)notification {
  (void)notification;
  NSCAssert([NSThread isMainThread], @"Dynamic Type off main thread");
  /* Every scaled font changes: flush the attribute bags (pre-scaled UIFont) before applyFont and ui_measure. */
  [_measureAttrCache removeAllObjects];
  [_measureSizeCache removeAllObjects];
  /* A Dynamic Type event implies any style transition is over: clear a stuck themeSwitching latch (defense in depth
   * should its main-queue async never fire, e.g. a zombie VC still receiving notifications). */
  _themeSwitching = NO;
  AMUIKitNode *n;
  for (uint32_t i = 0; (n = node_map_next(&_nodes, &i));)
    applyFont(self, n);
  int r = am_ios_host_invalidate_measure_env(_alienHost);
  if (r == AM_OK)
    r = [self sendViewportRequestReset:YES];
  if (r != AM_OK)
    NSLog(@"Alien Dynamic Type reset: %d", r);
}
/* Typed Alien-S press feedback (phase 0 touch down, 1 touch up, 2 tap pop): alpha, immediate and animated scale. */
static void pressFeedback(UIView *v, AMUIKitNode *n, int64_t phase, BOOL popOk) {
  double o[6];
  int64_t f = (UIAccessibilityIsReduceMotionEnabled() ? 1 : 0) | (PS_HAS(n, AM_PROP_OPACITY_Q8) ? 4 : 0) |
              (n.appTransformAnimating || am_uikit_s_prop_state(n->_ps, 3, 0, 0) ? 2 : 0) |
              (v.alpha != 1.0 ? 8 : 0) | (popOk ? 16 : 0);
  int64_t a = am_uikit_s_press_plan(phase, f, o);
  if (a < 0) return;
  if (a & 1) v.alpha = o[0];
  if (a & 2) v.transform = CGAffineTransformMakeScale(o[1], o[1]);
  if (!(a & 4)) return;
  CGAffineTransform t = CGAffineTransformMakeScale(o[2], o[2]);
  UIViewAnimationOptions opt = UIViewAnimationOptionAllowUserInteraction;
  if (o[4] > 0.0)
    [UIView animateWithDuration:o[3] delay:0 usingSpringWithDamping:o[4] initialSpringVelocity:o[5] options:opt
                     animations:^{ v.transform = t; } completion:nil];
  else
    [UIView animateWithDuration:o[3] delay:0 options:opt | UIViewAnimationOptionCurveEaseOut
                     animations:^{ v.transform = t; } completion:nil];
}
- (void)buttonTouchDown:(UIButton *)b {
  AMUIKitNode *n = nodeForView(self, b);
  if (n) pressFeedback(b, n, 0, NO);
}
- (void)buttonTouchUp:(UIButton *)b {
  AMUIKitNode *n = nodeForView(self, b);
  if (n) pressFeedback(b, n, 1, NO);
}
/* Every n->_gr recognizer slot (0 tap .. 8 swipe), the button TouchUpInside target and the UIRefreshControl fire
 * here: the Typed Alien-S plan maps slot + state to AM_EV_* | phase << 8 | tap pop << 16 with a quantized payload q. */
- (void)touchFired:(id)sender {
  NSCAssert([NSThread isMainThread], @"Alien touch off main thread");
  UIGestureRecognizer *g = [sender isKindOfClass:UIGestureRecognizer.class] ? (UIGestureRecognizer *)sender : nil;
  UIRefreshControl *rc = [sender isKindOfClass:UIRefreshControl.class] ? (UIRefreshControl *)sender : nil;
  AMUIKitNode *n = nodeForView(self, g ? g.view : rc ? rc.superview : (UIView *)sender);
  int64_t k = g ? 0 : rc ? AMG_REFRESH : AMG_BUTTON;
  while (n && g && k < AMG_SLOTS && n->_gr[k] != g) ++k;
  if (!n || (g ? k >= AMG_SLOTS : rc ? n.refreshControl != rc : n.kind != AM_VIEW_BUTTON)) {
    [rc endRefreshing]; /* a stale or unbound pull never spins forever */
    return;
  }
  UIPanGestureRecognizer *pg = [g isKindOfClass:UIPanGestureRecognizer.class] ? (UIPanGestureRecognizer *)g : nil;
  UIView *pv = n.view.superview ?: self.view, *tapped = n.view;
  CGPoint loc = g ? [g locationInView:n.view] : CGPointZero;
  CGPoint tr = pg ? [pg translationInView:pv] : CGPointZero, vel = pg ? [pg velocityInView:pv] : CGPointZero;
  CGFloat sc = [g isKindOfClass:UIPinchGestureRecognizer.class] ? ((UIPinchGestureRecognizer *)g).scale : 1.0;
  double gv[8] = {loc.x, loc.y, tr.x, tr.y, vel.x, vel.y, sc, n.pinchStartScale};
  int32_t q[10] = {0};
  int64_t ev = am_uikit_s_gesture_fire(k, g ? (int64_t)g.state : 0, gv, (uint32_t *)(void *)q);
  n.pinchStartScale = gv[7]; /* a pinch begin captures the clamped start scale */
  uint32_t hd = ev > 0 && (ev & 255) <= AM_EV_KIND_MAX_UI ? n->_handlers[ev & 255] : 0U;
  uint32_t ph = (uint32_t)((ev >> 8) & 255), nid = n.nodeId, ep = am_ios_host_view_epoch(_alienHost);
  if (hd == 0U) {
    [rc endRefreshing];
    return;
  }
  switch (ev & 255) {
  case AM_EV_TAP: (void)am_ios_host_send_tap(_alienHost, nid, hd, ep, 0); break;
  case AM_EV_DOUBLE_TAP: (void)am_ios_host_send_double_tap(_alienHost, nid, hd, ep, q[0], q[1], 0); break;
  case AM_EV_PINCH: (void)am_ios_host_send_pinch(_alienHost, nid, hd, ep, q[6], q[0], q[1], ph, 0); break;
  case AM_EV_PAN:
    (void)am_ios_host_send_pan(_alienHost, nid, hd, ep, q[2], q[3], (int16_t)q[4], (int16_t)q[5], ph, 0);
    break;
  case AM_EV_LONG_PRESS: (void)am_ios_host_send_long_press(_alienHost, nid, hd, ep, 0); break;
  case AM_EV_SWIPE: (void)am_ios_host_send_swipe(_alienHost, nid, hd, ep, q[7], (uint32_t)q[9], q[8], 120, 0); break;
  case AM_EV_REFRESH: (void)am_ios_host_send_refresh(_alienHost, nid, hd, ep, q[7], 0); break;
  default: return;
  }
  [self dispatchCommittedEffects];
  AMUIKitNode *after = N(self, nid);
  if ((ev & 0x10000) && after == n && after.view == tapped)
    pressFeedback(tapped, after, 2, after.kind == AM_VIEW_IMAGE || (after.chromeBits & AMC_TAP_POP));
}
- (void)toggleChanged:(UISwitch *)s {
  NSCAssert([NSThread isMainThread], @"Alien toggle off main thread");
  if (_suppressCallbacks)
    return;
  AMUIKitNode *n = nodeForView(self, s);
  if (!n)
    return;
  if (n->_handlers[AM_EV_TOGGLE]) {
    (void)am_ios_host_send_toggle(_alienHost, n.nodeId, n->_handlers[AM_EV_TOGGLE],
                                  am_ios_host_view_epoch(_alienHost), s.on, 0);
    [self dispatchCommittedEffects];
  }
  /* The model may decline the toggle without emitting a property patch. */
  BOOL committed = n->_ps[AM_PROP_CHECKED] != 0;
  if (N(self, n.nodeId) == n && s.on != committed) {
    _suppressCallbacks = YES;
    [s setOn:committed animated:NO];
    _suppressCallbacks = NO;
  }
}
- (void)textChanged:(UITextField *)f {
  NSCAssert([NSThread isMainThread], @"Alien text edit off main thread");
  if (_suppressCallbacks || f.markedTextRange)
    return;
  AMUIKitNode *n = nodeForView(self, f);
  if (!n || !n->_handlers[AM_EV_TEXT_CHANGE])
    return;
  NSData *d = [(f.text ?: @"") dataUsingEncoding:NSUTF8StringEncoding];
  uint32_t oldRev = n->_tx[0]; /* local edit revision */
  /* Typed Alien-S: -1 revision rollover reset, 0 oversized edit, else the next even local revision. */
  int64_t rev = am_uikit_s_text_rev(n->_ps[AM_PROP_TEXT_REV], oldRev, d ? (int64_t)d.length : -1);
  int rc = AM_ERR_INVALID;
  if (rev > 0) {
    n->_tx[0] = (uint32_t)rev;
    rc = am_ios_host_send_text_change(_alienHost, n.nodeId, n->_handlers[AM_EV_TEXT_CHANGE],
                                      am_ios_host_view_epoch(_alienHost), (uint32_t)rev, d.bytes,
                                      (uint16_t)d.length, 0);
  }
  if (N(self, n.nodeId) != n)
    return; /* The edit remounted the field, or Pass 2 reset the host. */
  if (rc == AM_OK) {
    /* An accepted edit need not echo TEXT/TEXT_REV in the patch. */
    n.committedText = f.text ?: @"";
    [self dispatchCommittedEffects];
    return;
  }
  n->_tx[0] = oldRev; /* rejected, oversized (0) or rollover (-1) edit: restore the committed text */
  _suppressCallbacks = YES;
  f.text = n.committedText ?: @"";
  _suppressCallbacks = NO;
  rc = rev < 0 ? [self sendViewportRequestReset:YES] : AM_OK;
  if (rc != AM_OK)
    NSLog(@"Alien text revision reset: %d", rc);
}
- (void)textSubmitted:(UITextField *)f {
  [self textChanged:f];
}
- (void)sendScrollForNode:(AMUIKitNode *)n logicalY:(int64_t)y {
  UIScrollView *s = (UIScrollView *)n.view;
  int32_t h = q4(s.bounds.size.height);
  if (n.kind == AM_VIEW_LAZY_LIST && (n->_ls[AML_PARKED] || h <= 0))
    return;
  /* Typed Alien-S: per-epoch seq (rollover -> viewport reset), _scrollSt[2] = clamp(y, 0, max(0, content - h)). */
  uint32_t ep = am_ios_host_view_epoch(_alienHost);
  int64_t seq = am_uikit_s_scroll_sample(_scrollSt, ep, y, n->_ls[AML_CONTENT_H], h);
  if (seq < 0) {
    (void)[self sendViewportRequestReset:YES];
    return;
  }
  /* Lazy windows still need scroll samples when there is no app handler. */
  int rc = am_ios_host_send_scroll_provenance(_alienHost, n.nodeId, n->_handlers[AM_EV_SCROLL], ep,
      (uint64_t)n->_ls[AML_INC], (uint32_t)n->_ls[AML_GEN], (uint32_t)n->_ls[AML_JUMP], (uint32_t)seq,
      _scrollSt[2], h, 0, 0);
  if (rc == AM_ERR_BUSY || N(self, n.nodeId) != n)
    return; /* An in-flight patch or reset already controls this view. */
  if (rc == AM_OK) {
    bool pending = false;
    (void)am_ios_host_get_scroll_state(_alienHost, n.nodeId, NULL, NULL, NULL,
                                       NULL, &pending);
    if (!pending) /* A window or jump may have re-anchored; unparked: committed = clamped base + native offset. */
      (void)am_uikit_s_list_state(n->_ls, 5, NULL, q4(s.contentOffset.y), q4(s.bounds.size.height), 0);
  } else {
    BOOL wasSuppressed = _suppressCallbacks;
    _suppressCallbacks = YES;
    stopNativeScroll(s);
    [s setContentOffset:physicalOffset(n, s, n->_ls[AML_COMMITTED]) animated:NO];
    _suppressCallbacks = wasSuppressed;
  }
}
- (void)scrollViewDidScroll:(UIScrollView *)s {
  NSCAssert([NSThread isMainThread], @"Alien scroll off main thread");
  if (_suppressCallbacks)
    return;
  AMUIKitNode *n = nodeForView(self, s);
  if (n)
    [self sendScrollForNode:n logicalY:am_uikit_s_list_state(n->_ls, 6, NULL, q4(s.contentOffset.y), 0, 0)];
}
- (void)retryPendingScrollForNode:(AMUIKitNode *)n {
  NSCAssert([NSThread isMainThread], @"Alien scroll retry off main thread");
  if (!n || N(self, n.nodeId) != n)
    return;
  int64_t pending = 0;
  bool hasPending = false;
  if (am_ios_host_get_scroll_state(_alienHost, n.nodeId, NULL, NULL, NULL,
                                   &pending, &hasPending) == AM_OK && hasPending)
    [self sendScrollForNode:n logicalY:pending];
}
- (UIScrollView *)primaryScrollView {
  AMUIKitNode *n;
  for (uint32_t i = 0; (n = node_map_next(&_nodes, &i));)
    if ([n.view isKindOfClass:UIScrollView.class])
      return (UIScrollView *)n.view;
  return nil;
}
- (void)dismissPresentation:(AMUIKitDismissControl *)sender {
  NSCAssert([NSThread isMainThread], @"Alien dismissal off main thread");
  uint32_t depth = sender.resultingDepth;
  if (depth < _modalViews.count && depth < AM_IOS_MAX_PRESENT_DEPTH && _presIds[depth] == sender.screenId &&
      [_modalViews[depth] isKindOfClass:UIView.class] && [sender isDescendantOfView:(UIView *)_modalViews[depth]]) {
    (void)am_ios_host_send_dismiss_modal(_alienHost, am_ios_host_view_epoch(_alienHost), depth, 0);
    [self dispatchCommittedEffects];
  }
}
#include "AMUIKitHostAnim.h"
- (void)dealloc {
  [self stopAnimDisplayLink];
  [NSNotificationCenter.defaultCenter removeObserver:self];
  [_imageSession invalidateAndCancel];
  if (_alienHost)
    am_ios_host_destroy(_alienHost);
  node_map_dispose(&_nodes);
}
@end

#else
#include "AMUIKitHost.h"
AMUIKitOps am_uikit_host_ops(void) {
  AMUIKitOps o;
  am_memset(&o, 0, sizeof(o));
  return o;
}
#endif
