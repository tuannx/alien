-- Mechanically extracted from pure Alien by alien-lean --typed (Lean 4 Init only)
import AlienPrelude
import AlienTypedPrelude

namespace OsNetHardeningTypedExtracted

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open AlienPrelude
variable [AValModel]

structure H2dyntable where
  entries : List AVal
  size : Int
  max_size : Int
  deriving Repr, DecidableEq

@[simp] def make_h2dyntable (__xal_var_entries : AVal) (__xal_var_size : AVal) (__xal_var_max_45_size : AVal) : AVal := (aGuardTy (aIsList __xal_var_entries) __xal_var_entries (aGuard (aIn61 __xal_var_size) (aGuard (aIn61 __xal_var_max_45_size) (AVal.vec [AVal.sym "__struct_h2dyntable", __xal_var_entries, __xal_var_size, __xal_var_max_45_size]))))
@[simp] def h2dyntable_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_h2dyntable", _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def h2dyntable_entries (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) v) v (let __xal_ret := (aVecRef v (AVal.int 1)); (aGuardTy (aIsList __xal_ret) __xal_ret __xal_ret))
@[simp] def h2dyntable_with_entries (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) v) v (aGuardTy (aIsList nv) nv (aVecSet v (AVal.int 1) nv))
@[simp] def h2dyntable_size (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def h2dyntable_with_size (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def h2dyntable_max_size (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def h2dyntable_with_max_size (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))

structure Scanpubcommit where
  quarantined : Bool
  term_latch : Bool
  rfkill_or_requal : Bool
  permit_invalid : Bool
  seq_exhausted : Bool
  pub_seq : Int
  deriving Repr, DecidableEq

@[simp] def make_scanpubcommit (__xal_var_quarantined : AVal) (__xal_var_term_45_latch : AVal) (__xal_var_rfkill_45_or_45_requal : AVal) (__xal_var_permit_45_invalid : AVal) (__xal_var_seq_45_exhausted : AVal) (__xal_var_pub_45_seq : AVal) : AVal := (aGuard (aIn61 __xal_var_pub_45_seq) (AVal.vec [AVal.sym "__struct_scanpubcommit", __xal_var_quarantined, __xal_var_term_45_latch, __xal_var_rfkill_45_or_45_requal, __xal_var_permit_45_invalid, __xal_var_seq_45_exhausted, __xal_var_pub_45_seq]))
@[simp] def scanpubcommit_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_scanpubcommit", _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def scanpubcommit_quarantined (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecRef v (AVal.int 1))
@[simp] def scanpubcommit_with_quarantined (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def scanpubcommit_term_latch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecRef v (AVal.int 2))
@[simp] def scanpubcommit_with_term_latch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecSet v (AVal.int 2) nv)
@[simp] def scanpubcommit_rfkill_or_requal (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecRef v (AVal.int 3))
@[simp] def scanpubcommit_with_rfkill_or_requal (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecSet v (AVal.int 3) nv)
@[simp] def scanpubcommit_permit_invalid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecRef v (AVal.int 4))
@[simp] def scanpubcommit_with_permit_invalid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecSet v (AVal.int 4) nv)
@[simp] def scanpubcommit_seq_exhausted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecRef v (AVal.int 5))
@[simp] def scanpubcommit_with_seq_exhausted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aVecSet v (AVal.int 5) nv)
@[simp] def scanpubcommit_pub_seq (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def scanpubcommit_with_pub_seq (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))

structure Radiogateword where
  gate_closed : Bool
  pending_closes : Int
  gate_dead : Bool
  gate_epoch : Int
  active_cuts : Int
  deriving Repr, DecidableEq

@[simp] def make_radiogateword (__xal_var_gate_45_closed : AVal) (__xal_var_pending_45_closes : AVal) (__xal_var_gate_45_dead : AVal) (__xal_var_gate_45_epoch : AVal) (__xal_var_active_45_cuts : AVal) : AVal := (aGuard (aIn61 __xal_var_pending_45_closes) (aGuard (aIn61 __xal_var_gate_45_epoch) (aGuard (aIn61 __xal_var_active_45_cuts) (AVal.vec [AVal.sym "__struct_radiogateword", __xal_var_gate_45_closed, __xal_var_pending_45_closes, __xal_var_gate_45_dead, __xal_var_gate_45_epoch, __xal_var_active_45_cuts]))))
@[simp] def radiogateword_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_radiogateword", _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def radiogateword_gate_closed (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aVecRef v (AVal.int 1))
@[simp] def radiogateword_with_gate_closed (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def radiogateword_pending_closes (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def radiogateword_with_pending_closes (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def radiogateword_gate_dead (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aVecRef v (AVal.int 3))
@[simp] def radiogateword_with_gate_dead (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aVecSet v (AVal.int 3) nv)
@[simp] def radiogateword_gate_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def radiogateword_with_gate_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def radiogateword_active_cuts (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def radiogateword_with_active_cuts (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))

structure Blehandleword where
  fencing : Bool
  seq_exhausted : Bool
  handle_epoch : Int
  att_pub_seq : Int
  deriving Repr, DecidableEq

@[simp] def make_blehandleword (__xal_var_fencing : AVal) (__xal_var_seq_45_exhausted : AVal) (__xal_var_handle_45_epoch : AVal) (__xal_var_att_45_pub_45_seq : AVal) : AVal := (aGuard (aIn61 __xal_var_handle_45_epoch) (aGuard (aIn61 __xal_var_att_45_pub_45_seq) (AVal.vec [AVal.sym "__struct_blehandleword", __xal_var_fencing, __xal_var_seq_45_exhausted, __xal_var_handle_45_epoch, __xal_var_att_45_pub_45_seq])))
@[simp] def blehandleword_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_blehandleword", _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def blehandleword_fencing (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aVecRef v (AVal.int 1))
@[simp] def blehandleword_with_fencing (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def blehandleword_seq_exhausted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aVecRef v (AVal.int 2))
@[simp] def blehandleword_with_seq_exhausted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aVecSet v (AVal.int 2) nv)
@[simp] def blehandleword_handle_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def blehandleword_with_handle_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def blehandleword_att_pub_seq (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def blehandleword_with_att_pub_seq (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))

structure Bletxgateword where
  tx_fenced : Bool
  tx_exhausted : Bool
  tx_gate_epoch : Int
  active_tx_submits : Int
  deriving Repr, DecidableEq

@[simp] def make_bletxgateword (__xal_var_tx_45_fenced : AVal) (__xal_var_tx_45_exhausted : AVal) (__xal_var_tx_45_gate_45_epoch : AVal) (__xal_var_active_45_tx_45_submits : AVal) : AVal := (aGuard (aIn61 __xal_var_tx_45_gate_45_epoch) (aGuard (aIn61 __xal_var_active_45_tx_45_submits) (AVal.vec [AVal.sym "__struct_bletxgateword", __xal_var_tx_45_fenced, __xal_var_tx_45_exhausted, __xal_var_tx_45_gate_45_epoch, __xal_var_active_45_tx_45_submits])))
@[simp] def bletxgateword_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_bletxgateword", _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def bletxgateword_tx_fenced (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aVecRef v (AVal.int 1))
@[simp] def bletxgateword_with_tx_fenced (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def bletxgateword_tx_exhausted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aVecRef v (AVal.int 2))
@[simp] def bletxgateword_with_tx_exhausted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aVecSet v (AVal.int 2) nv)
@[simp] def bletxgateword_tx_gate_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def bletxgateword_with_tx_gate_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def bletxgateword_active_tx_submits (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def bletxgateword_with_active_tx_submits (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_bletxgateword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))

structure Dualstackifcctx where
  ifc_id : Int
  ifc_epoch : Int
  state : Int
  link_kind : Int
  owe_unauth_ap : Bool
  own_ip4 : List UInt8
  prefix_len : Int
  gw_ip4 : List UInt8
  pinned_gw_mac : List UInt8
  rx_accepted : Int
  rx_dropped_stale : Int
  deriving Repr, DecidableEq

@[simp] def make_dualstackifcctx (__xal_var_ifc_45_id : AVal) (__xal_var_ifc_45_epoch : AVal) (__xal_var_state : AVal) (__xal_var_link_45_kind : AVal) (__xal_var_owe_45_unauth_45_ap : AVal) (__xal_var_own_45_ip4 : AVal) (__xal_var_prefix_45_len : AVal) (__xal_var_gw_45_ip4 : AVal) (__xal_var_pinned_45_gw_45_mac : AVal) (__xal_var_rx_45_accepted : AVal) (__xal_var_rx_45_dropped_45_stale : AVal) : AVal := (aGuard (aIn61 __xal_var_ifc_45_id) (aGuard (aIn61 __xal_var_ifc_45_epoch) (aGuard (aIn61 __xal_var_state) (aGuard (aIn61 __xal_var_link_45_kind) (aGuardTy (aIsStr __xal_var_own_45_ip4) __xal_var_own_45_ip4 (aGuard (aIn61 __xal_var_prefix_45_len) (aGuardTy (aIsStr __xal_var_gw_45_ip4) __xal_var_gw_45_ip4 (aGuardTy (aIsStr __xal_var_pinned_45_gw_45_mac) __xal_var_pinned_45_gw_45_mac (aGuard (aIn61 __xal_var_rx_45_accepted) (aGuard (aIn61 __xal_var_rx_45_dropped_45_stale) (AVal.vec [AVal.sym "__struct_dualstackifcctx", __xal_var_ifc_45_id, __xal_var_ifc_45_epoch, __xal_var_state, __xal_var_link_45_kind, __xal_var_owe_45_unauth_45_ap, __xal_var_own_45_ip4, __xal_var_prefix_45_len, __xal_var_gw_45_ip4, __xal_var_pinned_45_gw_45_mac, __xal_var_rx_45_accepted, __xal_var_rx_45_dropped_45_stale])))))))))))
@[simp] def dualstackifcctx_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_dualstackifcctx", _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def dualstackifcctx_ifc_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def dualstackifcctx_with_ifc_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def dualstackifcctx_ifc_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def dualstackifcctx_with_ifc_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def dualstackifcctx_state (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def dualstackifcctx_with_state (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def dualstackifcctx_link_kind (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def dualstackifcctx_with_link_kind (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def dualstackifcctx_owe_unauth_ap (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aVecRef v (AVal.int 5))
@[simp] def dualstackifcctx_with_owe_unauth_ap (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aVecSet v (AVal.int 5) nv)
@[simp] def dualstackifcctx_own_ip4 (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (let __xal_ret := (aVecRef v (AVal.int 6)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def dualstackifcctx_with_own_ip4 (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 6) nv))
@[simp] def dualstackifcctx_prefix_len (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def dualstackifcctx_with_prefix_len (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def dualstackifcctx_gw_ip4 (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (let __xal_ret := (aVecRef v (AVal.int 8)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def dualstackifcctx_with_gw_ip4 (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 8) nv))
@[simp] def dualstackifcctx_pinned_gw_mac (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (let __xal_ret := (aVecRef v (AVal.int 9)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def dualstackifcctx_with_pinned_gw_mac (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 9) nv))
@[simp] def dualstackifcctx_rx_accepted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def dualstackifcctx_with_rx_accepted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def dualstackifcctx_rx_dropped_stale (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def dualstackifcctx_with_rx_dropped_stale (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))

/-- Alien type: Int -/
def quic_reasm_max_segs : AVal :=
  (aRet61 (AVal.int 64))

def quic_reasm_max_segs_int : Int :=
  64

@[simp] def quic_reasm_max_segs_typed : Int :=
  64

/-- Alien type: Int -/
def quic_max_alloc_bytes : AVal :=
  (aRet61 (AVal.int 16777216))

def quic_max_alloc_bytes_int : Int :=
  16777216

@[simp] def quic_max_alloc_bytes_typed : Int :=
  16777216

/-- Alien type: (srtt : Int) -> (rvar : Int) -> (probes : Int) -> (max_pto_ms : Int) -> Int -/
def os_net_quic_compute_pto_from_rtt (__xal_var_srtt : AVal) (__xal_var_rvar : AVal) (__xal_var_probes : AVal) (__xal_var_max_45_pto_45_ms : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_srtt) (aGuard (aIn61 __xal_var_rvar) (aGuard (aIn61 __xal_var_probes) (aGuard (aIn61 __xal_var_max_45_pto_45_ms) (aRet61 (if aTruth (aFxLt __xal_var_max_45_pto_45_ms (AVal.int 1)) then (AVal.int 1) else (let __xal_var_s := (if aTruth (aFxLt __xal_var_srtt (AVal.int 0)) then (AVal.int 0) else (if aTruth (aFxGt __xal_var_srtt __xal_var_max_45_pto_45_ms) then __xal_var_max_45_pto_45_ms else __xal_var_srtt)); (let __xal_var_rv := (if aTruth (aFxLt __xal_var_rvar (AVal.int 0)) then (AVal.int 0) else (if aTruth (aFxGt __xal_var_rvar __xal_var_max_45_pto_45_ms) then __xal_var_max_45_pto_45_ms else __xal_var_rvar)); (let __xal_var_var4 := (if aTruth (aFxGt __xal_var_rv (aFxDiv __xal_var_max_45_pto_45_ms (AVal.int 4))) then __xal_var_max_45_pto_45_ms else (aFxMul (AVal.int 4) __xal_var_rv)); (let __xal_var_v1 := (if aTruth (aFxGt __xal_var_var4 (AVal.int 1)) then __xal_var_var4 else (AVal.int 1)); (let __xal_var_base := (if aTruth (let __xal_or := (aFxGt __xal_var_v1 (aFxSub __xal_var_max_45_pto_45_ms __xal_var_s)); if aTruth __xal_or then __xal_or else (aFxGt (AVal.int 25) (aFxSub __xal_var_max_45_pto_45_ms (aFxAdd __xal_var_s __xal_var_v1)))) then __xal_var_max_45_pto_45_ms else (aFxAdd __xal_var_s (aFxAdd __xal_var_v1 (AVal.int 25)))); (let __xal_var_sh := (if aTruth (aFxLt __xal_var_probes (AVal.int 0)) then (AVal.int 0) else (if aTruth (aFxGt __xal_var_probes (AVal.int 6)) then (AVal.int 6) else __xal_var_probes)); (if aTruth (aFxGt __xal_var_base (aFxShr __xal_var_max_45_pto_45_ms __xal_var_sh)) then __xal_var_max_45_pto_45_ms else (let __xal_var_raw := (aFxShl __xal_var_base __xal_var_sh); (if aTruth (aFxLt __xal_var_raw (AVal.int 1)) then (AVal.int 1) else __xal_var_raw)))))))))))))))

/-- Alien type: (pkts : List AVal) -> (pn : Int) -> (nbytes : Int) -> List AVal -/
def os_net_quic_record_tx_pkt (__xal_var_pkts : AVal) (__xal_var_pn : AVal) (__xal_var_nbytes : AVal) : AVal :=
  (aGuardTy (aIsList __xal_var_pkts) __xal_var_pkts (aGuard (aIn61 __xal_var_pn) (aGuard (aIn61 __xal_var_nbytes) (let __xal_ret := (aCons (aCons __xal_var_pn __xal_var_nbytes) __xal_var_pkts); (aGuardTy (aIsList __xal_ret) __xal_ret __xal_ret)))))

/-- Alien type: (lpn : Int) -> (lo : Int) -> (hi : Int) -> (pn : Int) -> AVal -/
def os_net_quic_replay_mark_fields (__xal_var_lpn : AVal) (__xal_var_lo : AVal) (__xal_var_hi : AVal) (__xal_var_pn : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_lpn) (aGuard (aIn61 __xal_var_lo) (aGuard (aIn61 __xal_var_hi) (aGuard (aIn61 __xal_var_pn) (let __xal_ret := (if aTruth (aFxLt __xal_var_pn (AVal.int 0)) then (AVal.vec [__xal_var_lpn, __xal_var_lo, __xal_var_hi]) else (if aTruth (aFxLt __xal_var_lpn (AVal.int 0)) then (AVal.vec [__xal_var_pn, (AVal.int 1), (AVal.int 0)]) else (if aTruth (aFxGt __xal_var_pn __xal_var_lpn) then (let __xal_var_sh := (aFxSub __xal_var_pn __xal_var_lpn); (let __xal_var_nlo := (if aTruth (aFxGe __xal_var_sh (AVal.int 32)) then (AVal.int 1) else (aFxAnd (aFxOr (aFxShl __xal_var_lo __xal_var_sh) (AVal.int 1)) (AVal.int 4294967295))); (let __xal_var_nhi := (if aTruth (aFxGe __xal_var_sh (AVal.int 64)) then (AVal.int 0) else (if aTruth (aFxGe __xal_var_sh (AVal.int 32)) then (aFxAnd (aFxShl __xal_var_lo (aFxSub __xal_var_sh (AVal.int 32))) (AVal.int 4294967295)) else (aFxAnd (aFxOr (aFxShl __xal_var_hi __xal_var_sh) (aFxShr __xal_var_lo (aFxSub (AVal.int 32) __xal_var_sh))) (AVal.int 4294967295)))); (AVal.vec [__xal_var_pn, __xal_var_nlo, __xal_var_nhi])))) else (let __xal_var_d := (aFxSub __xal_var_lpn __xal_var_pn); (let __xal_var_nlo := (if aTruth (aFxLt __xal_var_d (AVal.int 32)) then (aFxOr __xal_var_lo (aFxShl (AVal.int 1) __xal_var_d)) else __xal_var_lo); (let __xal_var_nhi := (if aTruth (if aTruth (aFxGe __xal_var_d (AVal.int 32)) then (aFxLt __xal_var_d (AVal.int 64)) else AVal.nil) then (aFxOr __xal_var_hi (aFxShl (AVal.int 1) (aFxSub __xal_var_d (AVal.int 32)))) else __xal_var_hi); (AVal.vec [__xal_var_lpn, __xal_var_nlo, __xal_var_nhi]))))))); (aGuardTy (aIsVec __xal_ret) __xal_ret __xal_ret))))))

/-- Alien type: Int -/
def h2_err_compression_error : AVal :=
  (aRet61 (AVal.int 9))

def h2_err_compression_error_int : Int :=
  9

@[simp] def h2_err_compression_error_typed : Int :=
  9

/-- Alien type: Int -/
def h2_max_header_table_size : AVal :=
  (aRet61 (AVal.int 4096))

def h2_max_header_table_size_int : Int :=
  4096

@[simp] def h2_max_header_table_size_typed : Int :=
  4096

/-- Alien type: Int -/
def h2_max_header_list_size : AVal :=
  (aRet61 (AVal.int 16384))

def h2_max_header_list_size_int : Int :=
  16384

@[simp] def h2_max_header_list_size_typed : Int :=
  16384

/-- Alien type: Int -/
def h2_max_headers : AVal :=
  (aRet61 (AVal.int 128))

def h2_max_headers_int : Int :=
  128

@[simp] def h2_max_headers_typed : Int :=
  128

/-- Alien type: (name : List UInt8) -> (val : List UInt8) -> Int -/
def hpack_entry_size (__xal_var_name : AVal) (__xal_var_val : AVal) : AVal :=
  (aGuardTy (aIsStr __xal_var_name) __xal_var_name (aGuardTy (aIsStr __xal_var_val) __xal_var_val (aRet61 (aFxAdd (aFxAdd (aLen __xal_var_name) (aLen __xal_var_val)) (AVal.int 32)))))

/-- Alien type: (max_size : Int) -> H2dyntable -/
def os_net_h2_hpack_dyn_new (__xal_var_max_45_size : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_max_45_size) (let __xal_ret := (let __xal_var_ms := (if aTruth (aFxLt __xal_var_max_45_size (AVal.int 0)) then (AVal.int 0) else (if aTruth (aFxGt __xal_var_max_45_size (AVal.int 4096)) then (AVal.int 4096) else __xal_var_max_45_size)); (make_h2dyntable AVal.nil (AVal.int 0) __xal_var_ms)); (aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) __xal_ret) __xal_ret __xal_ret)))

/-- Alien type: Int -/
def wl_radio_active : AVal :=
  (aRet61 (AVal.int 0))

def wl_radio_active_int : Int :=
  0

@[simp] def wl_radio_active_typed : Int :=
  0

/-- Alien type: Int -/
def wl_radio_rfkill_reserved : AVal :=
  (aRet61 (AVal.int 1))

def wl_radio_rfkill_reserved_int : Int :=
  1

@[simp] def wl_radio_rfkill_reserved_typed : Int :=
  1

/-- Alien type: Int -/
def wl_radio_requalifying : AVal :=
  (aRet61 (AVal.int 2))

def wl_radio_requalifying_int : Int :=
  2

@[simp] def wl_radio_requalifying_typed : Int :=
  2

/-- Alien type: Int -/
def wl_radio_dead : AVal :=
  (aRet61 (AVal.int 3))

def wl_radio_dead_int : Int :=
  3

@[simp] def wl_radio_dead_typed : Int :=
  3

/-- Alien type: Int -/
def wl_pub_seq_max : AVal :=
  (aRet61 (AVal.int 576460752303423487))

def wl_pub_seq_max_int : Int :=
  576460752303423487

@[simp] def wl_pub_seq_max_typed : Int :=
  576460752303423487

/-- Alien type: Int -/
def wl_gate_epoch_max : AVal :=
  (aRet61 (AVal.int 8388607))

def wl_gate_epoch_max_int : Int :=
  8388607

@[simp] def wl_gate_epoch_max_typed : Int :=
  8388607

/-- Alien type: Int -/
def wl_pending_closes_max : AVal :=
  (aRet61 (AVal.int 127))

def wl_pending_closes_max_int : Int :=
  127

@[simp] def wl_pending_closes_max_typed : Int :=
  127

/-- Alien type: Int -/
def wl_handle_epoch_max : AVal :=
  (aRet61 (AVal.int 1073741822))

def wl_handle_epoch_max_int : Int :=
  1073741822

@[simp] def wl_handle_epoch_max_typed : Int :=
  1073741822

/-- Alien type: Int -/
def wl_att_seq_max : AVal :=
  (aRet61 (AVal.int 4294967295))

def wl_att_seq_max_int : Int :=
  4294967295

@[simp] def wl_att_seq_max_typed : Int :=
  4294967295

/-- Alien type: Int -/
def wl_tx_gate_epoch_max : AVal :=
  (aRet61 (AVal.int 1073741823))

def wl_tx_gate_epoch_max_int : Int :=
  1073741823

@[simp] def wl_tx_gate_epoch_max_typed : Int :=
  1073741823

/-- Alien type: (c : Scanpubcommit) -> Bool -/
def wl_pub_word_exhausted_p (__xal_var_c : AVal) : AVal :=
  (aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) __xal_var_c) __xal_var_c (let __xal_or := (scanpubcommit_seq_exhausted __xal_var_c); if aTruth __xal_or then __xal_or else (aFxGe (scanpubcommit_pub_seq __xal_var_c) wl_pub_seq_max)))

/-- Alien type: (c : Scanpubcommit) -> (g : Radiogateword) -> Int -/
def wl_radio_state_project (__xal_var_c : AVal) (__xal_var_g : AVal) : AVal :=
  (aGuardTy ((aIsBoxedStruct "__struct_scanpubcommit" 6) __xal_var_c) __xal_var_c (aGuardTy ((aIsBoxedStruct "__struct_radiogateword" 5) __xal_var_g) __xal_var_g (aRet61 (if aTruth (let __xal_or := (scanpubcommit_term_latch __xal_var_c); if aTruth __xal_or then __xal_or else (let __xal_or := (wl_pub_word_exhausted_p __xal_var_c); if aTruth __xal_or then __xal_or else (radiogateword_gate_dead __xal_var_g))) then wl_radio_dead else (if aTruth (let __xal_or := (scanpubcommit_rfkill_or_requal __xal_var_c); if aTruth __xal_or then __xal_or else (radiogateword_gate_closed __xal_var_g)) then wl_radio_requalifying else wl_radio_active)))))

/-- Alien type: (ep : Int) -> Bool -/
def wl_ble_handle_encrypted_p (__xal_var_ep : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_ep) (if aTruth (aFxGt __xal_var_ep (AVal.int 0)) then (aFxEq (aFxAnd __xal_var_ep (AVal.int 1)) (AVal.int 0)) else AVal.nil))

@[simp] def wl_ble_handle_encrypted_p_typed (__xal_var_ep : Int) : Bool :=
  ((decide ((aFxWrap __xal_var_ep) > (aFxWrap 0))) && (decide ((aFxWrap (aFxAndInt __xal_var_ep 1)) = (aFxWrap 0))))

/-- Alien type: (w : Blehandleword) -> Int -/
def wl_ble_live_sec_gen (__xal_var_w : AVal) : AVal :=
  (aGuardTy ((aIsBoxedStruct "__struct_blehandleword" 4) __xal_var_w) __xal_var_w (aRet61 (let __xal_var_ep := (blehandleword_handle_epoch __xal_var_w); (if aTruth (if aTruth (aNot (blehandleword_fencing __xal_var_w)) then (if aTruth (aNot (blehandleword_seq_exhausted __xal_var_w)) then (wl_ble_handle_encrypted_p __xal_var_ep) else AVal.nil) else AVal.nil) then __xal_var_ep else (AVal.int 0)))))

@[simp] def wl_ble_live_sec_gen_typed (__xal_var_w : Blehandleword) : Int :=
  (let __xal_var_ep := __xal_var_w.handle_epoch; (if _h : (if _h : (!__xal_var_w.fencing) then (if _h : (!__xal_var_w.seq_exhausted) then (wl_ble_handle_encrypted_p_typed __xal_var_ep) else false) else false) then __xal_var_ep else 0))

/-- Alien type: Int -/
def wpan_tx_fc_max : AVal :=
  (aRet61 (AVal.int 4294967294))

def wpan_tx_fc_max_int : Int :=
  4294967294

@[simp] def wpan_tx_fc_max_typed : Int :=
  4294967294

/-- Alien type: Int -/
def wpan_rx_fc_max : AVal :=
  (aRet61 (AVal.int 4294967295))

def wpan_rx_fc_max_int : Int :=
  4294967295

@[simp] def wpan_rx_fc_max_typed : Int :=
  4294967295

/-- Alien type: Int -/
def wpan_tx_block_stride : AVal :=
  (aRet61 (AVal.int 256))

def wpan_tx_block_stride_int : Int :=
  256

@[simp] def wpan_tx_block_stride_typed : Int :=
  256

/-- Alien type: Int -/
def wpan_op_trx_off_set : AVal :=
  (aRet61 (AVal.int 1))

def wpan_op_trx_off_set_int : Int :=
  1

@[simp] def wpan_op_trx_off_set_typed : Int :=
  1

/-- Alien type: Int -/
def wpan_op_phy_config_read : AVal :=
  (aRet61 (AVal.int 2))

def wpan_op_phy_config_read_int : Int :=
  2

@[simp] def wpan_op_phy_config_read_typed : Int :=
  2

/-- Alien type: Int -/
def wpan_op_rx_fifo_flush : AVal :=
  (aRet61 (AVal.int 3))

def wpan_op_rx_fifo_flush_int : Int :=
  3

@[simp] def wpan_op_rx_fifo_flush_typed : Int :=
  3

/-- Alien type: Int -/
def wpan_op_key_ram_init : AVal :=
  (aRet61 (AVal.int 4))

def wpan_op_key_ram_init_int : Int :=
  4

@[simp] def wpan_op_key_ram_init_typed : Int :=
  4

/-- Alien type: Int -/
def wpan_op_tx_enable : AVal :=
  (aRet61 (AVal.int 10))

def wpan_op_tx_enable_int : Int :=
  10

@[simp] def wpan_op_tx_enable_typed : Int :=
  10

/-- Alien type: Int -/
def wpan_op_rx_enable : AVal :=
  (aRet61 (AVal.int 11))

def wpan_op_rx_enable_int : Int :=
  11

@[simp] def wpan_op_rx_enable_typed : Int :=
  11

/-- Alien type: (op : Int) -> Bool -/
def wpan_requal_init_op_allowed_p (__xal_var_op : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_op) (let __xal_or := (aFxEq __xal_var_op wpan_op_trx_off_set); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_op wpan_op_phy_config_read); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_op wpan_op_rx_fifo_flush); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_op wpan_op_key_ram_init)))))

@[simp] def wpan_requal_init_op_allowed_p_typed (__xal_var_op : Int) : Bool :=
  (if _h : (aFxWrap __xal_var_op) = (aFxWrap wpan_op_trx_off_set_typed) then true else (if _h : (aFxWrap __xal_var_op) = (aFxWrap wpan_op_phy_config_read_typed) then true else (if _h : (aFxWrap __xal_var_op) = (aFxWrap wpan_op_rx_fifo_flush_typed) then true else (decide ((aFxWrap __xal_var_op) = (aFxWrap wpan_op_key_ram_init_typed))))))

/-- Alien type: (sec_level : Int) -> Int -/
def wpan_tag_len_for_sec_level (__xal_var_sec_45_level : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_sec_45_level) (aRet61 (if aTruth (aFxEq __xal_var_sec_45_level (AVal.int 6)) then (AVal.int 8) else (if aTruth (aFxEq __xal_var_sec_45_level (AVal.int 7)) then (AVal.int 16) else (AVal.int 0)))))

@[simp] def wpan_tag_len_for_sec_level_typed (__xal_var_sec_45_level : Int) : Int :=
  (if _h : (aFxWrap __xal_var_sec_45_level) = (aFxWrap 6) then 8 else (if _h : (aFxWrap __xal_var_sec_45_level) = (aFxWrap 7) then 16 else 0))

/-- Alien type: Int -/
def fo_ifc_up : AVal :=
  (aRet61 (AVal.int 0))

def fo_ifc_up_int : Int :=
  0

@[simp] def fo_ifc_up_typed : Int :=
  0

/-- Alien type: Int -/
def fo_ifc_fencing : AVal :=
  (aRet61 (AVal.int 1))

def fo_ifc_fencing_int : Int :=
  1

@[simp] def fo_ifc_fencing_typed : Int :=
  1

/-- Alien type: Int -/
def fo_ifc_down : AVal :=
  (aRet61 (AVal.int 2))

def fo_ifc_down_int : Int :=
  2

@[simp] def fo_ifc_down_typed : Int :=
  2

/-- Alien type: Int -/
def fo_ifc_starting : AVal :=
  (aRet61 (AVal.int 3))

def fo_ifc_starting_int : Int :=
  3

@[simp] def fo_ifc_starting_typed : Int :=
  3

/-- Alien type: Int -/
def fo_ifc_dead : AVal :=
  (aRet61 (AVal.int 4))

def fo_ifc_dead_int : Int :=
  4

@[simp] def fo_ifc_dead_typed : Int :=
  4

/-- Alien type: (old_st : Int) -> (new_st : Int) -> Bool -/
def valid_transition_p (__xal_var_old_45_st : AVal) (__xal_var_new_45_st : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_old_45_st) (aGuard (aIn61 __xal_var_new_45_st) (if aTruth (aFxEq __xal_var_old_45_st fo_ifc_dead) then AVal.nil else (if aTruth (aFxEq __xal_var_new_45_st fo_ifc_dead) then aTrue else (if aTruth (aFxEq __xal_var_old_45_st fo_ifc_starting) then (let __xal_or := (aFxEq __xal_var_new_45_st fo_ifc_up); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_new_45_st fo_ifc_down)) else (if aTruth (aFxEq __xal_var_old_45_st fo_ifc_up) then (aFxEq __xal_var_new_45_st fo_ifc_fencing) else (if aTruth (aFxEq __xal_var_old_45_st fo_ifc_fencing) then (aFxEq __xal_var_new_45_st fo_ifc_down) else (if aTruth (aFxEq __xal_var_old_45_st fo_ifc_down) then (let __xal_or := (aFxEq __xal_var_new_45_st fo_ifc_starting); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_new_45_st fo_ifc_up)) else AVal.nil))))))))

def valid_transition_p_typed (__xal_var_old_45_st : Int) (__xal_var_new_45_st : Int) : Bool :=
  (if _h : (aFxWrap __xal_var_old_45_st) = (aFxWrap fo_ifc_dead_typed) then false else (if _h : (aFxWrap __xal_var_new_45_st) = (aFxWrap fo_ifc_dead_typed) then true else (if _h : (aFxWrap __xal_var_old_45_st) = (aFxWrap fo_ifc_starting_typed) then (if _h : (aFxWrap __xal_var_new_45_st) = (aFxWrap fo_ifc_up_typed) then true else (decide ((aFxWrap __xal_var_new_45_st) = (aFxWrap fo_ifc_down_typed)))) else (if _h : (aFxWrap __xal_var_old_45_st) = (aFxWrap fo_ifc_up_typed) then (decide ((aFxWrap __xal_var_new_45_st) = (aFxWrap fo_ifc_fencing_typed))) else (if _h : (aFxWrap __xal_var_old_45_st) = (aFxWrap fo_ifc_fencing_typed) then (decide ((aFxWrap __xal_var_new_45_st) = (aFxWrap fo_ifc_down_typed))) else (if _h : (aFxWrap __xal_var_old_45_st) = (aFxWrap fo_ifc_down_typed) then (if _h : (aFxWrap __xal_var_new_45_st) = (aFxWrap fo_ifc_starting_typed) then true else (decide ((aFxWrap __xal_var_new_45_st) = (aFxWrap fo_ifc_up_typed)))) else false))))))

/-- Alien type: (p : Dualstackifcctx) -> (b : Dualstackifcctx) -> Int -/
def compute_active_id (__xal_var_p : AVal) (__xal_var_b : AVal) : AVal :=
  (aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) __xal_var_p) __xal_var_p (aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) __xal_var_b) __xal_var_b (aRet61 (if aTruth (aFxEq (dualstackifcctx_state __xal_var_p) fo_ifc_up) then (dualstackifcctx_ifc_id __xal_var_p) else (if aTruth (aFxEq (dualstackifcctx_state __xal_var_b) fo_ifc_up) then (dualstackifcctx_ifc_id __xal_var_b) else (AVal.int 0))))))

/-- Alien type: (c : Dualstackifcctx) -> Bool -/
def ctx_is_unauth_p (__xal_var_c : AVal) : AVal :=
  (aGuardTy ((aIsBoxedStruct "__struct_dualstackifcctx" 11) __xal_var_c) __xal_var_c (let __xal_or := (aFxEq (dualstackifcctx_link_kind __xal_var_c) (AVal.int 2)); if aTruth __xal_or then __xal_or else (dualstackifcctx_owe_unauth_ap __xal_var_c)))

mutual
/-- Alien type: (a : List UInt8) -> (b : List UInt8) -> (i : Int) -> (n : Int) -> (diff : Int) -> Bool -/
def ct_eq_bytes (fuel : Nat) (__xal_var_a : AVal) (__xal_var_b : AVal) (__xal_var_i : AVal) (__xal_var_n : AVal) (__xal_var_diff : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsStr __xal_var_a) __xal_var_a (aGuardTy (aIsStr __xal_var_b) __xal_var_b (aGuard (aIn61 __xal_var_i) (aGuard (aIn61 __xal_var_n) (aGuard (aIn61 __xal_var_diff) (if aTruth (aFxGe __xal_var_i __xal_var_n) then (aFxEq __xal_var_diff (AVal.int 0)) else (ct_eq_bytes fuel __xal_var_a __xal_var_b (aFxAdd __xal_var_i (AVal.int 1)) __xal_var_n (aFxOr __xal_var_diff (aFxXor (aCharCodeAt __xal_var_a __xal_var_i) (aCharCodeAt __xal_var_b __xal_var_i))))))))))

/-- Alien type: (pkts : List AVal) -> (lo_pn : Int) -> (hi_pn : Int) -> (acked : Int) -> (rem : List AVal) -> AVal -/
def ack_credit_loop (fuel : Nat) (__xal_var_pkts : AVal) (__xal_var_lo_45_pn : AVal) (__xal_var_hi_45_pn : AVal) (__xal_var_acked : AVal) (__xal_var_rem : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsList __xal_var_pkts) __xal_var_pkts (aGuard (aIn61 __xal_var_lo_45_pn) (aGuard (aIn61 __xal_var_hi_45_pn) (aGuard (aIn61 __xal_var_acked) (aGuardTy (aIsList __xal_var_rem) __xal_var_rem (let __xal_ret := (if aTruth (aNull __xal_var_pkts) then (aCons __xal_var_acked (aReverse __xal_var_rem)) else (let __xal_var_p := (aCar __xal_var_pkts); (let __xal_var_pn := (aCar __xal_var_p); (let __xal_var_nb := (aCdr __xal_var_p); (if aTruth (if aTruth (aFxGe __xal_var_pn __xal_var_lo_45_pn) then (aFxLe __xal_var_pn __xal_var_hi_45_pn) else AVal.nil) then (ack_credit_loop fuel (aCdr __xal_var_pkts) __xal_var_lo_45_pn __xal_var_hi_45_pn (aFxAdd __xal_var_acked __xal_var_nb) __xal_var_rem) else (ack_credit_loop fuel (aCdr __xal_var_pkts) __xal_var_lo_45_pn __xal_var_hi_45_pn __xal_var_acked (aCons __xal_var_p __xal_var_rem))))))); (aGuardTy (aIsPair __xal_ret) __xal_ret __xal_ret)))))))

/-- Alien type: (pkts : List AVal) -> (acc : Int) -> Int -/
def sum_pkts_loop (fuel : Nat) (__xal_var_pkts : AVal) (__xal_var_acc : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsList __xal_var_pkts) __xal_var_pkts (aGuard (aIn61 __xal_var_acc) (aRet61 (if aTruth (aNull __xal_var_pkts) then __xal_var_acc else (sum_pkts_loop fuel (aCdr __xal_var_pkts) (aFxAdd __xal_var_acc (aCdr (aCar __xal_var_pkts))))))))

/-- Alien type: (rev : List AVal) -> (sz : Int) -> (target_max : Int) -> AVal -/
def dyn_evict_rev (fuel : Nat) (__xal_var_rev : AVal) (__xal_var_sz : AVal) (__xal_var_target_45_max : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsList __xal_var_rev) __xal_var_rev (aGuard (aIn61 __xal_var_sz) (aGuard (aIn61 __xal_var_target_45_max) (let __xal_ret := (if aTruth (let __xal_or := (aFxLe __xal_var_sz __xal_var_target_45_max); if aTruth __xal_or then __xal_or else (aNull __xal_var_rev)) then (aCons (aReverse __xal_var_rev) __xal_var_sz) else (let __xal_var_old := (aCar __xal_var_rev); (let __xal_var_esz := (hpack_entry_size (aCar __xal_var_old) (aCdr __xal_var_old)); (dyn_evict_rev fuel (aCdr __xal_var_rev) (aFxSub __xal_var_sz __xal_var_esz) __xal_var_target_45_max)))); (aGuardTy (aIsPair __xal_ret) __xal_ret __xal_ret)))))

end

/-- Alien type: (a : List UInt8) -> (b : List UInt8) -> Bool -/
def os_net_quic_ct_eq_str (fuel : Nat) (__xal_var_a : AVal) (__xal_var_b : AVal) : AVal :=
  (aGuardTy (aIsStr __xal_var_a) __xal_var_a (aGuardTy (aIsStr __xal_var_b) __xal_var_b (let __xal_var_na := (aLen __xal_var_a); (if aTruth (aNot (aFxEq __xal_var_na (aLen __xal_var_b))) then AVal.nil else (ct_eq_bytes fuel __xal_var_a __xal_var_b (AVal.int 0) __xal_var_na (AVal.int 0))))))

/-- Alien type: (pkts : List AVal) -> (lo_pn : Int) -> (hi_pn : Int) -> AVal -/
def os_net_quic_ack_credit_pkts (fuel : Nat) (__xal_var_pkts : AVal) (__xal_var_lo_45_pn : AVal) (__xal_var_hi_45_pn : AVal) : AVal :=
  (aGuardTy (aIsList __xal_var_pkts) __xal_var_pkts (aGuard (aIn61 __xal_var_lo_45_pn) (aGuard (aIn61 __xal_var_hi_45_pn) (let __xal_ret := (ack_credit_loop fuel __xal_var_pkts __xal_var_lo_45_pn __xal_var_hi_45_pn (AVal.int 0) AVal.nil); (aGuardTy (aIsPair __xal_ret) __xal_ret __xal_ret)))))

/-- Alien type: (pkts : List AVal) -> Int -/
def os_net_quic_sum_pkts (fuel : Nat) (__xal_var_pkts : AVal) : AVal :=
  (aGuardTy (aIsList __xal_var_pkts) __xal_var_pkts (aRet61 (sum_pkts_loop fuel __xal_var_pkts (AVal.int 0))))

/-- Alien type: (entries : List AVal) -> (sz : Int) -> (target_max : Int) -> AVal -/
def dyn_evict (fuel : Nat) (__xal_var_entries : AVal) (__xal_var_sz : AVal) (__xal_var_target_45_max : AVal) : AVal :=
  (aGuardTy (aIsList __xal_var_entries) __xal_var_entries (aGuard (aIn61 __xal_var_sz) (aGuard (aIn61 __xal_var_target_45_max) (let __xal_ret := (if aTruth (aFxLe __xal_var_sz __xal_var_target_45_max) then (aCons __xal_var_entries __xal_var_sz) else (dyn_evict_rev fuel (aReverse __xal_var_entries) __xal_var_sz __xal_var_target_45_max)); (aGuardTy (aIsPair __xal_ret) __xal_ret __xal_ret)))))

/-- Alien type: (tbl : H2dyntable) -> (name : List UInt8) -> (val : List UInt8) -> H2dyntable -/
def os_net_h2_hpack_dyn_insert (fuel : Nat) (__xal_var_tbl : AVal) (__xal_var_name : AVal) (__xal_var_val : AVal) : AVal :=
  (aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) __xal_var_tbl) __xal_var_tbl (aGuardTy (aIsStr __xal_var_name) __xal_var_name (aGuardTy (aIsStr __xal_var_val) __xal_var_val (let __xal_ret := ((fun __xal_var_esz __xal_var_ms => (if aTruth (aFxGt __xal_var_esz __xal_var_ms) then (make_h2dyntable AVal.nil (AVal.int 0) __xal_var_ms) else (let __xal_var_ev := (dyn_evict fuel (h2dyntable_entries __xal_var_tbl) (h2dyntable_size __xal_var_tbl) (aFxSub __xal_var_ms __xal_var_esz)); (make_h2dyntable (aCons (aCons __xal_var_name __xal_var_val) (aCar __xal_var_ev)) (aFxAdd (aCdr __xal_var_ev) __xal_var_esz) __xal_var_ms)))) (hpack_entry_size __xal_var_name __xal_var_val) (h2dyntable_max_size __xal_var_tbl)); (aGuardTy ((aIsBoxedStruct "__struct_h2dyntable" 3) __xal_ret) __xal_ret __xal_ret)))))

namespace AlienNative

structure H2dyntable where
  entries : (_root_.List (_root_.Prod (_root_.Array _root_.UInt8) (_root_.Array _root_.UInt8)))
  size : _root_.Int64
  max_size : _root_.Int64

def H2dyntable_valid (s : H2dyntable) : Prop := _root_.AlienTypedPrelude.alienInFix61I64 s.size /\ _root_.AlienTypedPrelude.alienInFix61I64 s.max_size
def aOf_H2dyntable (s : H2dyntable) : _root_.AlienPrelude.AVal := _root_.AlienPrelude.AVal.vec (_root_.AlienPrelude.AVal.sym "__struct_h2dyntable" :: [(_root_.AlienTypedPrelude.aOfList (_root_.AlienTypedPrelude.aOfPair _root_.AlienTypedPrelude.aOfStr _root_.AlienTypedPrelude.aOfStr)) s.entries, _root_.AlienTypedPrelude.aOfI64 s.size, _root_.AlienTypedPrelude.aOfI64 s.max_size])

structure Scanpubcommit where
  quarantined : _root_.Bool
  term_latch : _root_.Bool
  rfkill_or_requal : _root_.Bool
  permit_invalid : _root_.Bool
  seq_exhausted : _root_.Bool
  pub_seq : _root_.Int64

def Scanpubcommit_valid (s : Scanpubcommit) : Prop := _root_.AlienTypedPrelude.alienInFix61I64 s.pub_seq
def aOf_Scanpubcommit (s : Scanpubcommit) : _root_.AlienPrelude.AVal := _root_.AlienPrelude.AVal.vec (_root_.AlienPrelude.AVal.sym "__struct_scanpubcommit" :: [_root_.AlienTypedPrelude.aOfBool s.quarantined, _root_.AlienTypedPrelude.aOfBool s.term_latch, _root_.AlienTypedPrelude.aOfBool s.rfkill_or_requal, _root_.AlienTypedPrelude.aOfBool s.permit_invalid, _root_.AlienTypedPrelude.aOfBool s.seq_exhausted, _root_.AlienTypedPrelude.aOfI64 s.pub_seq])

structure Radiogateword where
  gate_closed : _root_.Bool
  pending_closes : _root_.Int64
  gate_dead : _root_.Bool
  gate_epoch : _root_.Int64
  active_cuts : _root_.Int64

def Radiogateword_valid (s : Radiogateword) : Prop := _root_.AlienTypedPrelude.alienInFix61I64 s.pending_closes /\ _root_.AlienTypedPrelude.alienInFix61I64 s.gate_epoch /\ _root_.AlienTypedPrelude.alienInFix61I64 s.active_cuts
def aOf_Radiogateword (s : Radiogateword) : _root_.AlienPrelude.AVal := _root_.AlienPrelude.AVal.vec (_root_.AlienPrelude.AVal.sym "__struct_radiogateword" :: [_root_.AlienTypedPrelude.aOfBool s.gate_closed, _root_.AlienTypedPrelude.aOfI64 s.pending_closes, _root_.AlienTypedPrelude.aOfBool s.gate_dead, _root_.AlienTypedPrelude.aOfI64 s.gate_epoch, _root_.AlienTypedPrelude.aOfI64 s.active_cuts])

structure Blehandleword where
  fencing : _root_.Bool
  seq_exhausted : _root_.Bool
  handle_epoch : _root_.Int64
  att_pub_seq : _root_.Int64

def Blehandleword_valid (s : Blehandleword) : Prop := _root_.AlienTypedPrelude.alienInFix61I64 s.handle_epoch /\ _root_.AlienTypedPrelude.alienInFix61I64 s.att_pub_seq
def aOf_Blehandleword (s : Blehandleword) : _root_.AlienPrelude.AVal := _root_.AlienPrelude.AVal.vec (_root_.AlienPrelude.AVal.sym "__struct_blehandleword" :: [_root_.AlienTypedPrelude.aOfBool s.fencing, _root_.AlienTypedPrelude.aOfBool s.seq_exhausted, _root_.AlienTypedPrelude.aOfI64 s.handle_epoch, _root_.AlienTypedPrelude.aOfI64 s.att_pub_seq])

structure Bletxgateword where
  tx_fenced : _root_.Bool
  tx_exhausted : _root_.Bool
  tx_gate_epoch : _root_.Int64
  active_tx_submits : _root_.Int64

def Bletxgateword_valid (s : Bletxgateword) : Prop := _root_.AlienTypedPrelude.alienInFix61I64 s.tx_gate_epoch /\ _root_.AlienTypedPrelude.alienInFix61I64 s.active_tx_submits
def aOf_Bletxgateword (s : Bletxgateword) : _root_.AlienPrelude.AVal := _root_.AlienPrelude.AVal.vec (_root_.AlienPrelude.AVal.sym "__struct_bletxgateword" :: [_root_.AlienTypedPrelude.aOfBool s.tx_fenced, _root_.AlienTypedPrelude.aOfBool s.tx_exhausted, _root_.AlienTypedPrelude.aOfI64 s.tx_gate_epoch, _root_.AlienTypedPrelude.aOfI64 s.active_tx_submits])

structure Dualstackifcctx where
  ifc_id : _root_.Int64
  ifc_epoch : _root_.Int64
  state : _root_.Int64
  link_kind : _root_.Int64
  owe_unauth_ap : _root_.Bool
  own_ip4 : (_root_.Array _root_.UInt8)
  prefix_len : _root_.Int64
  gw_ip4 : (_root_.Array _root_.UInt8)
  pinned_gw_mac : (_root_.Array _root_.UInt8)
  rx_accepted : _root_.Int64
  rx_dropped_stale : _root_.Int64

def Dualstackifcctx_valid (s : Dualstackifcctx) : Prop := _root_.AlienTypedPrelude.alienInFix61I64 s.ifc_id /\ _root_.AlienTypedPrelude.alienInFix61I64 s.ifc_epoch /\ _root_.AlienTypedPrelude.alienInFix61I64 s.state /\ _root_.AlienTypedPrelude.alienInFix61I64 s.link_kind /\ _root_.AlienTypedPrelude.alienInFix61I64 s.prefix_len /\ _root_.AlienTypedPrelude.alienInFix61I64 s.rx_accepted /\ _root_.AlienTypedPrelude.alienInFix61I64 s.rx_dropped_stale
def aOf_Dualstackifcctx (s : Dualstackifcctx) : _root_.AlienPrelude.AVal := _root_.AlienPrelude.AVal.vec (_root_.AlienPrelude.AVal.sym "__struct_dualstackifcctx" :: [_root_.AlienTypedPrelude.aOfI64 s.ifc_id, _root_.AlienTypedPrelude.aOfI64 s.ifc_epoch, _root_.AlienTypedPrelude.aOfI64 s.state, _root_.AlienTypedPrelude.aOfI64 s.link_kind, _root_.AlienTypedPrelude.aOfBool s.owe_unauth_ap, _root_.AlienTypedPrelude.aOfStr s.own_ip4, _root_.AlienTypedPrelude.aOfI64 s.prefix_len, _root_.AlienTypedPrelude.aOfStr s.gw_ip4, _root_.AlienTypedPrelude.aOfStr s.pinned_gw_mac, _root_.AlienTypedPrelude.aOfI64 s.rx_accepted, _root_.AlienTypedPrelude.aOfI64 s.rx_dropped_stale])

def quic_reasm_max_segs : _root_.Int64 :=
  (_root_.Int64.ofInt ((64 : _root_.Int)))

theorem quic_reasm_max_segs_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.quic_reasm_max_segs = _root_.AlienTypedPrelude.aOfI64 (quic_reasm_max_segs) := by
  have _he0 : (_root_.Int64.ofInt 64).toInt = 64 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 64 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 64) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 64) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.quic_reasm_max_segs, quic_reasm_max_segs, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def quic_max_alloc_bytes : _root_.Int64 :=
  (_root_.Int64.ofInt ((16777216 : _root_.Int)))

theorem quic_max_alloc_bytes_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.quic_max_alloc_bytes = _root_.AlienTypedPrelude.aOfI64 (quic_max_alloc_bytes) := by
  have _he0 : (_root_.Int64.ofInt 16777216).toInt = 16777216 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 16777216 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 16777216) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 16777216) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.quic_max_alloc_bytes, quic_max_alloc_bytes, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def os_net_quic_compute_pto_from_rtt (__xal_var_srtt : _root_.Int64) (__xal_var_rvar : _root_.Int64) (__xal_var_probes : _root_.Int64) (__xal_var_max_45_pto_45_ms : _root_.Int64) : _root_.Int64 :=
  (_root_.Int64.ofInt ((if ((_root_.AlienTypedPrelude.aFx61Lt (__xal_var_max_45_pto_45_ms) ((_root_.Int64.ofInt ((1 : _root_.Int)))))) then ((1 : _root_.Int)) else (let __xal_var_s := (if ((_root_.AlienTypedPrelude.aFx61Lt (__xal_var_srtt) ((_root_.Int64.ofInt ((0 : _root_.Int)))))) then ((0 : _root_.Int)) else ((if ((_root_.AlienTypedPrelude.aFx61Gt (__xal_var_srtt) (__xal_var_max_45_pto_45_ms))) then ((__xal_var_max_45_pto_45_ms).toInt) else ((__xal_var_srtt).toInt)))); let __xal_var_rv := (if ((_root_.AlienTypedPrelude.aFx61Lt (__xal_var_rvar) ((_root_.Int64.ofInt ((0 : _root_.Int)))))) then ((0 : _root_.Int)) else ((if ((_root_.AlienTypedPrelude.aFx61Gt (__xal_var_rvar) (__xal_var_max_45_pto_45_ms))) then ((__xal_var_max_45_pto_45_ms).toInt) else ((__xal_var_rvar).toInt)))); let __xal_var_var4 := (if ((_root_.AlienTypedPrelude.aFx61Gt ((_root_.Int64.ofInt (__xal_var_rv))) ((_root_.AlienTypedPrelude.aFx61Div (__xal_var_max_45_pto_45_ms) ((_root_.Int64.ofInt ((4 : _root_.Int)))))))) then (__xal_var_max_45_pto_45_ms) else ((_root_.AlienTypedPrelude.aFx61Mul ((_root_.Int64.ofInt ((4 : _root_.Int)))) ((_root_.Int64.ofInt (__xal_var_rv)))))); let __xal_var_v1 := (if ((_root_.AlienTypedPrelude.aFx61Gt (__xal_var_var4) ((_root_.Int64.ofInt ((1 : _root_.Int)))))) then ((__xal_var_var4).toInt) else ((1 : _root_.Int))); let __xal_var_base := (if ((((_root_.AlienTypedPrelude.aFx61Gt ((_root_.Int64.ofInt (__xal_var_v1))) ((_root_.AlienTypedPrelude.aFx61Sub (__xal_var_max_45_pto_45_ms) ((_root_.Int64.ofInt (__xal_var_s))))))) || ((_root_.AlienTypedPrelude.aFx61Gt ((_root_.Int64.ofInt ((25 : _root_.Int)))) ((_root_.AlienTypedPrelude.aFx61Sub (__xal_var_max_45_pto_45_ms) ((_root_.AlienTypedPrelude.aFx61Add ((_root_.Int64.ofInt (__xal_var_s))) ((_root_.Int64.ofInt (__xal_var_v1))))))))))) then (__xal_var_max_45_pto_45_ms) else ((_root_.AlienTypedPrelude.aFx61Add ((_root_.Int64.ofInt (__xal_var_s))) ((_root_.AlienTypedPrelude.aFx61Add ((_root_.Int64.ofInt (__xal_var_v1))) ((_root_.Int64.ofInt ((25 : _root_.Int))))))))); let __xal_var_sh := (if ((_root_.AlienTypedPrelude.aFx61Lt (__xal_var_probes) ((_root_.Int64.ofInt ((0 : _root_.Int)))))) then ((0 : _root_.Int)) else ((if ((_root_.AlienTypedPrelude.aFx61Gt (__xal_var_probes) ((_root_.Int64.ofInt ((6 : _root_.Int)))))) then ((6 : _root_.Int)) else ((__xal_var_probes).toInt)))); (if ((_root_.AlienTypedPrelude.aFx61Gt (__xal_var_base) ((_root_.AlienTypedPrelude.aFx61Shr (__xal_var_max_45_pto_45_ms) ((_root_.Int64.ofInt (__xal_var_sh))))))) then ((__xal_var_max_45_pto_45_ms).toInt) else (let __xal_var_raw := (_root_.AlienTypedPrelude.aFx61Shl (__xal_var_base) ((_root_.Int64.ofInt (__xal_var_sh)))); (if ((_root_.AlienTypedPrelude.aFx61Lt (__xal_var_raw) ((_root_.Int64.ofInt ((1 : _root_.Int)))))) then ((1 : _root_.Int)) else ((__xal_var_raw).toInt))))))))

-- [unbridged: manual conditional AVal bridge required; reason: os_net_quic_compute_pto_from_rtt outside total auto-bridge fragment]

def os_net_quic_record_tx_pkt (__xal_var_pkts : (_root_.List (_root_.Prod _root_.Int64 _root_.Int64))) (__xal_var_pn : _root_.Int64) (__xal_var_nbytes : _root_.Int64) : (_root_.List (_root_.Prod _root_.Int64 _root_.Int64)) :=
  (((_root_.Prod.mk (__xal_var_pn) (__xal_var_nbytes))) :: (__xal_var_pkts))

-- [unbridged: manual conditional AVal bridge required; reason: os_net_quic_record_tx_pkt outside total auto-bridge fragment]

-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.os_net_quic_replay_mark_fields: unsupported body expression or callee
def h2_err_compression_error : _root_.Int64 :=
  (_root_.Int64.ofInt ((9 : _root_.Int)))

theorem h2_err_compression_error_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.h2_err_compression_error = _root_.AlienTypedPrelude.aOfI64 (h2_err_compression_error) := by
  have _he0 : (_root_.Int64.ofInt 9).toInt = 9 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 9 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 9) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 9) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.h2_err_compression_error, h2_err_compression_error, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def h2_max_header_table_size : _root_.Int64 :=
  (_root_.Int64.ofInt ((4096 : _root_.Int)))

theorem h2_max_header_table_size_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.h2_max_header_table_size = _root_.AlienTypedPrelude.aOfI64 (h2_max_header_table_size) := by
  have _he0 : (_root_.Int64.ofInt 4096).toInt = 4096 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 4096 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 4096) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 4096) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.h2_max_header_table_size, h2_max_header_table_size, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def h2_max_header_list_size : _root_.Int64 :=
  (_root_.Int64.ofInt ((16384 : _root_.Int)))

theorem h2_max_header_list_size_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.h2_max_header_list_size = _root_.AlienTypedPrelude.aOfI64 (h2_max_header_list_size) := by
  have _he0 : (_root_.Int64.ofInt 16384).toInt = 16384 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 16384 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 16384) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 16384) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.h2_max_header_list_size, h2_max_header_list_size, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def h2_max_headers : _root_.Int64 :=
  (_root_.Int64.ofInt ((128 : _root_.Int)))

theorem h2_max_headers_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.h2_max_headers = _root_.AlienTypedPrelude.aOfI64 (h2_max_headers) := by
  have _he0 : (_root_.Int64.ofInt 128).toInt = 128 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 128 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 128) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 128) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.h2_max_headers, h2_max_headers, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def hpack_entry_size (__xal_var_name : (_root_.Array _root_.UInt8)) (__xal_var_val : (_root_.Array _root_.UInt8)) : _root_.Int64 :=
  (_root_.AlienTypedPrelude.aFx61Add ((_root_.AlienTypedPrelude.aFx61Add ((_root_.Int64.ofInt ((_root_.Int.ofNat (__xal_var_name).size)))) ((_root_.Int64.ofInt ((_root_.Int.ofNat (__xal_var_val).size)))))) ((_root_.Int64.ofInt ((32 : _root_.Int)))))

-- [unbridged: manual conditional AVal bridge required; reason: hpack_entry_size outside total auto-bridge fragment]

def os_net_h2_hpack_dyn_new (__xal_var_max_45_size : _root_.Int64) : H2dyntable :=
  let __xal_var_ms := (if ((_root_.AlienTypedPrelude.aFx61Lt (__xal_var_max_45_size) ((_root_.Int64.ofInt ((0 : _root_.Int)))))) then ((0 : _root_.Int)) else ((if ((_root_.AlienTypedPrelude.aFx61Gt (__xal_var_max_45_size) ((_root_.Int64.ofInt ((4096 : _root_.Int)))))) then ((4096 : _root_.Int)) else ((__xal_var_max_45_size).toInt)))); (H2dyntable.mk [] (_root_.Int64.ofInt ((0 : _root_.Int))) (_root_.Int64.ofInt (__xal_var_ms)))

-- [unbridged: manual conditional AVal bridge required; reason: os_net_h2_hpack_dyn_new outside total auto-bridge fragment]

def wl_radio_active : _root_.Int64 :=
  (_root_.Int64.ofInt ((0 : _root_.Int)))

theorem wl_radio_active_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_radio_active = _root_.AlienTypedPrelude.aOfI64 (wl_radio_active) := by
  have _he0 : (_root_.Int64.ofInt 0).toInt = 0 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 0 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 0) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 0) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_radio_active, wl_radio_active, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_radio_rfkill_reserved : _root_.Int64 :=
  (_root_.Int64.ofInt ((1 : _root_.Int)))

theorem wl_radio_rfkill_reserved_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_radio_rfkill_reserved = _root_.AlienTypedPrelude.aOfI64 (wl_radio_rfkill_reserved) := by
  have _he0 : (_root_.Int64.ofInt 1).toInt = 1 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 1 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 1) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 1) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_radio_rfkill_reserved, wl_radio_rfkill_reserved, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_radio_requalifying : _root_.Int64 :=
  (_root_.Int64.ofInt ((2 : _root_.Int)))

theorem wl_radio_requalifying_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_radio_requalifying = _root_.AlienTypedPrelude.aOfI64 (wl_radio_requalifying) := by
  have _he0 : (_root_.Int64.ofInt 2).toInt = 2 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 2 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 2) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 2) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_radio_requalifying, wl_radio_requalifying, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_radio_dead : _root_.Int64 :=
  (_root_.Int64.ofInt ((3 : _root_.Int)))

theorem wl_radio_dead_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_radio_dead = _root_.AlienTypedPrelude.aOfI64 (wl_radio_dead) := by
  have _he0 : (_root_.Int64.ofInt 3).toInt = 3 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 3 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 3) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 3) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_radio_dead, wl_radio_dead, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_pub_seq_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((576460752303423487 : _root_.Int)))

theorem wl_pub_seq_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_pub_seq_max = _root_.AlienTypedPrelude.aOfI64 (wl_pub_seq_max) := by
  have _he0 : (_root_.Int64.ofInt 576460752303423487).toInt = 576460752303423487 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 576460752303423487 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 576460752303423487) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 576460752303423487) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_pub_seq_max, wl_pub_seq_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_gate_epoch_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((8388607 : _root_.Int)))

theorem wl_gate_epoch_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_gate_epoch_max = _root_.AlienTypedPrelude.aOfI64 (wl_gate_epoch_max) := by
  have _he0 : (_root_.Int64.ofInt 8388607).toInt = 8388607 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 8388607 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 8388607) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 8388607) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_gate_epoch_max, wl_gate_epoch_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_pending_closes_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((127 : _root_.Int)))

theorem wl_pending_closes_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_pending_closes_max = _root_.AlienTypedPrelude.aOfI64 (wl_pending_closes_max) := by
  have _he0 : (_root_.Int64.ofInt 127).toInt = 127 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 127 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 127) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 127) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_pending_closes_max, wl_pending_closes_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_handle_epoch_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((1073741822 : _root_.Int)))

theorem wl_handle_epoch_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_handle_epoch_max = _root_.AlienTypedPrelude.aOfI64 (wl_handle_epoch_max) := by
  have _he0 : (_root_.Int64.ofInt 1073741822).toInt = 1073741822 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 1073741822 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 1073741822) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 1073741822) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_handle_epoch_max, wl_handle_epoch_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_att_seq_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((4294967295 : _root_.Int)))

theorem wl_att_seq_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_att_seq_max = _root_.AlienTypedPrelude.aOfI64 (wl_att_seq_max) := by
  have _he0 : (_root_.Int64.ofInt 4294967295).toInt = 4294967295 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 4294967295 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 4294967295) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 4294967295) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_att_seq_max, wl_att_seq_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_tx_gate_epoch_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((1073741823 : _root_.Int)))

theorem wl_tx_gate_epoch_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wl_tx_gate_epoch_max = _root_.AlienTypedPrelude.aOfI64 (wl_tx_gate_epoch_max) := by
  have _he0 : (_root_.Int64.ofInt 1073741823).toInt = 1073741823 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 1073741823 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 1073741823) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 1073741823) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_tx_gate_epoch_max, wl_tx_gate_epoch_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_pub_word_exhausted_p (__xal_var_c : Scanpubcommit) : _root_.Bool :=
  (((__xal_var_c).seq_exhausted) || ((_root_.AlienTypedPrelude.aFx61Ge ((__xal_var_c).pub_seq) (_root_.OsNetHardeningTypedExtracted.AlienNative.wl_pub_seq_max))))

-- [unbridged: manual conditional AVal bridge required; reason: wl_pub_word_exhausted_p outside total auto-bridge fragment]

def wl_radio_state_project (__xal_var_c : Scanpubcommit) (__xal_var_g : Radiogateword) : _root_.Int64 :=
  (if ((((__xal_var_c).term_latch) || (((_root_.OsNetHardeningTypedExtracted.AlienNative.wl_pub_word_exhausted_p __xal_var_c)) || ((__xal_var_g).gate_dead)))) then (_root_.OsNetHardeningTypedExtracted.AlienNative.wl_radio_dead) else ((if ((((__xal_var_c).rfkill_or_requal) || ((__xal_var_g).gate_closed))) then (_root_.OsNetHardeningTypedExtracted.AlienNative.wl_radio_requalifying) else (_root_.OsNetHardeningTypedExtracted.AlienNative.wl_radio_active))))

-- [unbridged: manual conditional AVal bridge required; reason: wl_radio_state_project outside total auto-bridge fragment]

def wl_ble_handle_encrypted_p (__xal_var_ep : _root_.Int64) : _root_.Bool :=
  (((_root_.AlienTypedPrelude.aFx61Gt (__xal_var_ep) ((_root_.Int64.ofInt ((0 : _root_.Int)))))) && ((_root_.AlienTypedPrelude.aFx61Eq ((_root_.AlienTypedPrelude.aFx61And (__xal_var_ep) ((_root_.Int64.ofInt ((1 : _root_.Int)))))) ((_root_.Int64.ofInt ((0 : _root_.Int)))))))

theorem wl_ble_handle_encrypted_p_aval_bridge (__xal_var_ep : _root_.Int64) (_hfx0 : _root_.AlienTypedPrelude.alienInFix61I64 __xal_var_ep) :
    _root_.OsNetHardeningTypedExtracted.wl_ble_handle_encrypted_p (_root_.AlienTypedPrelude.aOfI64 __xal_var_ep) = _root_.AlienTypedPrelude.aOfBool (wl_ble_handle_encrypted_p __xal_var_ep) := by
  have _he0 : (_root_.Int64.ofInt 0).toInt = 0 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 0 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 0) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 0) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  have _he1 : (_root_.Int64.ofInt 1).toInt = 1 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl1 : _root_.AlienPrelude.AVal.int 1 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 1) := by rw [_root_.AlienTypedPrelude.aOfI64, _he1]
  have _hb1 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 1) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wl_ble_handle_encrypted_p, wl_ble_handle_encrypted_p, _hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wl_ble_live_sec_gen (__xal_var_w : Blehandleword) : _root_.Int64 :=
  (_root_.Int64.ofInt (let __xal_var_ep := (__xal_var_w).handle_epoch; (if ((((!(__xal_var_w).fencing)) && (((!(__xal_var_w).seq_exhausted)) && ((_root_.OsNetHardeningTypedExtracted.AlienNative.wl_ble_handle_encrypted_p __xal_var_ep))))) then ((__xal_var_ep).toInt) else ((0 : _root_.Int)))))

-- [unbridged: manual conditional AVal bridge required; reason: wl_ble_live_sec_gen outside total auto-bridge fragment]

def wpan_tx_fc_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((4294967294 : _root_.Int)))

theorem wpan_tx_fc_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_tx_fc_max = _root_.AlienTypedPrelude.aOfI64 (wpan_tx_fc_max) := by
  have _he0 : (_root_.Int64.ofInt 4294967294).toInt = 4294967294 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 4294967294 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 4294967294) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 4294967294) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_tx_fc_max, wpan_tx_fc_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_rx_fc_max : _root_.Int64 :=
  (_root_.Int64.ofInt ((4294967295 : _root_.Int)))

theorem wpan_rx_fc_max_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_rx_fc_max = _root_.AlienTypedPrelude.aOfI64 (wpan_rx_fc_max) := by
  have _he0 : (_root_.Int64.ofInt 4294967295).toInt = 4294967295 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 4294967295 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 4294967295) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 4294967295) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_rx_fc_max, wpan_rx_fc_max, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_tx_block_stride : _root_.Int64 :=
  (_root_.Int64.ofInt ((256 : _root_.Int)))

theorem wpan_tx_block_stride_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_tx_block_stride = _root_.AlienTypedPrelude.aOfI64 (wpan_tx_block_stride) := by
  have _he0 : (_root_.Int64.ofInt 256).toInt = 256 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 256 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 256) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 256) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_tx_block_stride, wpan_tx_block_stride, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_op_trx_off_set : _root_.Int64 :=
  (_root_.Int64.ofInt ((1 : _root_.Int)))

theorem wpan_op_trx_off_set_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_op_trx_off_set = _root_.AlienTypedPrelude.aOfI64 (wpan_op_trx_off_set) := by
  have _he0 : (_root_.Int64.ofInt 1).toInt = 1 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 1 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 1) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 1) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_op_trx_off_set, wpan_op_trx_off_set, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_op_phy_config_read : _root_.Int64 :=
  (_root_.Int64.ofInt ((2 : _root_.Int)))

theorem wpan_op_phy_config_read_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_op_phy_config_read = _root_.AlienTypedPrelude.aOfI64 (wpan_op_phy_config_read) := by
  have _he0 : (_root_.Int64.ofInt 2).toInt = 2 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 2 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 2) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 2) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_op_phy_config_read, wpan_op_phy_config_read, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_op_rx_fifo_flush : _root_.Int64 :=
  (_root_.Int64.ofInt ((3 : _root_.Int)))

theorem wpan_op_rx_fifo_flush_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_op_rx_fifo_flush = _root_.AlienTypedPrelude.aOfI64 (wpan_op_rx_fifo_flush) := by
  have _he0 : (_root_.Int64.ofInt 3).toInt = 3 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 3 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 3) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 3) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_op_rx_fifo_flush, wpan_op_rx_fifo_flush, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_op_key_ram_init : _root_.Int64 :=
  (_root_.Int64.ofInt ((4 : _root_.Int)))

theorem wpan_op_key_ram_init_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_op_key_ram_init = _root_.AlienTypedPrelude.aOfI64 (wpan_op_key_ram_init) := by
  have _he0 : (_root_.Int64.ofInt 4).toInt = 4 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 4 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 4) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 4) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_op_key_ram_init, wpan_op_key_ram_init, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_op_tx_enable : _root_.Int64 :=
  (_root_.Int64.ofInt ((10 : _root_.Int)))

theorem wpan_op_tx_enable_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_op_tx_enable = _root_.AlienTypedPrelude.aOfI64 (wpan_op_tx_enable) := by
  have _he0 : (_root_.Int64.ofInt 10).toInt = 10 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 10 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 10) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 10) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_op_tx_enable, wpan_op_tx_enable, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_op_rx_enable : _root_.Int64 :=
  (_root_.Int64.ofInt ((11 : _root_.Int)))

theorem wpan_op_rx_enable_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.wpan_op_rx_enable = _root_.AlienTypedPrelude.aOfI64 (wpan_op_rx_enable) := by
  have _he0 : (_root_.Int64.ofInt 11).toInt = 11 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 11 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 11) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 11) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_op_rx_enable, wpan_op_rx_enable, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def wpan_requal_init_op_allowed_p (__xal_var_op : _root_.Int64) : _root_.Bool :=
  (((_root_.AlienTypedPrelude.aFx61Eq (__xal_var_op) (_root_.OsNetHardeningTypedExtracted.AlienNative.wpan_op_trx_off_set))) || (((_root_.AlienTypedPrelude.aFx61Eq (__xal_var_op) (_root_.OsNetHardeningTypedExtracted.AlienNative.wpan_op_phy_config_read))) || (((_root_.AlienTypedPrelude.aFx61Eq (__xal_var_op) (_root_.OsNetHardeningTypedExtracted.AlienNative.wpan_op_rx_fifo_flush))) || ((_root_.AlienTypedPrelude.aFx61Eq (__xal_var_op) (_root_.OsNetHardeningTypedExtracted.AlienNative.wpan_op_key_ram_init))))))

-- [unbridged: manual conditional AVal bridge required; reason: wpan_requal_init_op_allowed_p outside total auto-bridge fragment]

def wpan_tag_len_for_sec_level (__xal_var_sec_45_level : _root_.Int64) : _root_.Int64 :=
  (_root_.Int64.ofInt ((if ((_root_.AlienTypedPrelude.aFx61Eq (__xal_var_sec_45_level) ((_root_.Int64.ofInt ((6 : _root_.Int)))))) then ((8 : _root_.Int)) else ((if ((_root_.AlienTypedPrelude.aFx61Eq (__xal_var_sec_45_level) ((_root_.Int64.ofInt ((7 : _root_.Int)))))) then ((16 : _root_.Int)) else ((0 : _root_.Int)))))))

theorem wpan_tag_len_for_sec_level_aval_bridge (__xal_var_sec_45_level : _root_.Int64) (_hfx0 : _root_.AlienTypedPrelude.alienInFix61I64 __xal_var_sec_45_level) :
    _root_.OsNetHardeningTypedExtracted.wpan_tag_len_for_sec_level (_root_.AlienTypedPrelude.aOfI64 __xal_var_sec_45_level) = _root_.AlienTypedPrelude.aOfI64 (wpan_tag_len_for_sec_level __xal_var_sec_45_level) := by
  have _he0 : (_root_.Int64.ofInt 6).toInt = 6 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 6 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 6) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 6) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  have _he1 : (_root_.Int64.ofInt 8).toInt = 8 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl1 : _root_.AlienPrelude.AVal.int 8 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 8) := by rw [_root_.AlienTypedPrelude.aOfI64, _he1]
  have _hb1 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 8) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  have _he2 : (_root_.Int64.ofInt 7).toInt = 7 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl2 : _root_.AlienPrelude.AVal.int 7 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 7) := by rw [_root_.AlienTypedPrelude.aOfI64, _he2]
  have _hb2 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 7) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  have _he3 : (_root_.Int64.ofInt 16).toInt = 16 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl3 : _root_.AlienPrelude.AVal.int 16 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 16) := by rw [_root_.AlienTypedPrelude.aOfI64, _he3]
  have _hb3 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 16) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  have _he4 : (_root_.Int64.ofInt 0).toInt = 0 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl4 : _root_.AlienPrelude.AVal.int 0 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 0) := by rw [_root_.AlienTypedPrelude.aOfI64, _he4]
  have _hb4 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 0) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.wpan_tag_len_for_sec_level, wpan_tag_len_for_sec_level, _hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _hl2, _he2, _hb2, _hl3, _he3, _hb3, _hl4, _he4, _hb4, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _hl2, _he2, _hb2, _hl3, _he3, _hb3, _hl4, _he4, _hb4, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _hl2, _he2, _hb2, _hl3, _he3, _hb3, _hl4, _he4, _hb4, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hfx0, _hl0, _he0, _hb0, _hl1, _he1, _hb1, _hl2, _he2, _hb2, _hl3, _he3, _hb3, _hl4, _he4, _hb4, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def fo_ifc_up : _root_.Int64 :=
  (_root_.Int64.ofInt ((0 : _root_.Int)))

theorem fo_ifc_up_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.fo_ifc_up = _root_.AlienTypedPrelude.aOfI64 (fo_ifc_up) := by
  have _he0 : (_root_.Int64.ofInt 0).toInt = 0 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 0 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 0) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 0) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.fo_ifc_up, fo_ifc_up, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def fo_ifc_fencing : _root_.Int64 :=
  (_root_.Int64.ofInt ((1 : _root_.Int)))

theorem fo_ifc_fencing_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.fo_ifc_fencing = _root_.AlienTypedPrelude.aOfI64 (fo_ifc_fencing) := by
  have _he0 : (_root_.Int64.ofInt 1).toInt = 1 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 1 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 1) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 1) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.fo_ifc_fencing, fo_ifc_fencing, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def fo_ifc_down : _root_.Int64 :=
  (_root_.Int64.ofInt ((2 : _root_.Int)))

theorem fo_ifc_down_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.fo_ifc_down = _root_.AlienTypedPrelude.aOfI64 (fo_ifc_down) := by
  have _he0 : (_root_.Int64.ofInt 2).toInt = 2 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 2 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 2) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 2) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.fo_ifc_down, fo_ifc_down, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def fo_ifc_starting : _root_.Int64 :=
  (_root_.Int64.ofInt ((3 : _root_.Int)))

theorem fo_ifc_starting_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.fo_ifc_starting = _root_.AlienTypedPrelude.aOfI64 (fo_ifc_starting) := by
  have _he0 : (_root_.Int64.ofInt 3).toInt = 3 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 3 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 3) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 3) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.fo_ifc_starting, fo_ifc_starting, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

def fo_ifc_dead : _root_.Int64 :=
  (_root_.Int64.ofInt ((4 : _root_.Int)))

theorem fo_ifc_dead_aval_bridge :
    _root_.OsNetHardeningTypedExtracted.fo_ifc_dead = _root_.AlienTypedPrelude.aOfI64 (fo_ifc_dead) := by
  have _he0 : (_root_.Int64.ofInt 4).toInt = 4 := _root_.AlienTypedPrelude.alien_i64_ofInt_toInt (by omega) (by omega)
  have _hl0 : _root_.AlienPrelude.AVal.int 4 = _root_.AlienTypedPrelude.aOfI64 (_root_.Int64.ofInt 4) := by rw [_root_.AlienTypedPrelude.aOfI64, _he0]
  have _hb0 : _root_.AlienTypedPrelude.alienInFix61I64 (_root_.Int64.ofInt 4) := _root_.AlienTypedPrelude.alien_inFix61I64_ofInt _ (by unfold _root_.AlienPrelude.aFxHalf; omega) (by unfold _root_.AlienPrelude.aFxHalf; omega)
  all_goals simp only [_root_.OsNetHardeningTypedExtracted.fo_ifc_dead, fo_ifc_dead, _hl0, _he0, _hb0, _root_.AlienTypedPrelude.aIn61_aOfI64, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aOfBool_or_let, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aOfI64_ofInt_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aNot_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aFxAdd_aOfI64, _root_.AlienTypedPrelude.aFxSub_aOfI64, _root_.AlienTypedPrelude.aFxMul_aOfI64, _root_.AlienTypedPrelude.aFxAnd_aOfI64, _root_.AlienTypedPrelude.aFxOr_aOfI64, _root_.AlienTypedPrelude.aFxXor_aOfI64, _root_.AlienTypedPrelude.aFxShl_aOfI64, _root_.AlienTypedPrelude.aFxShr_aOfI64, _root_.AlienTypedPrelude.aFxShlLit_aOfI64, _root_.AlienTypedPrelude.aFxShrLit_aOfI64, _root_.AlienTypedPrelude.aFxEq_aOfI64, _root_.AlienTypedPrelude.aFxLt_aOfI64, _root_.AlienTypedPrelude.aFxLe_aOfI64, _root_.AlienTypedPrelude.aFxGt_aOfI64, _root_.AlienTypedPrelude.aFxGe_aOfI64, _root_.AlienTypedPrelude.aFx61Shl, _root_.AlienTypedPrelude.aFx61Shr, _root_.AlienTypedPrelude.aFx61ShlLit, _root_.AlienTypedPrelude.aFx61ShrLit, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aGuard, _root_.AlienPrelude.aNot, _root_.ite_true, _root_.ite_false]
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))
  all_goals repeat (first | rfl | omega | (split <;> simp_all [_hl0, _he0, _hb0, _root_.AlienTypedPrelude.aRet61_aOfI64, _root_.AlienTypedPrelude.aRet61_ite, _root_.AlienTypedPrelude.aTruth_aOfBool, _root_.AlienTypedPrelude.aBool_and_aval, _root_.AlienTypedPrelude.aBool_or_aval, _root_.AlienTypedPrelude.aOfBool_and_ite, _root_.AlienTypedPrelude.aOfBool_or_ite, _root_.AlienTypedPrelude.aFx61OfInt_inFix61, _root_.AlienTypedPrelude.aFx61Add_inFix61, _root_.AlienTypedPrelude.aFx61Sub_inFix61, _root_.AlienTypedPrelude.aFx61Mul_inFix61, _root_.AlienTypedPrelude.aFx61And_inFix61, _root_.AlienTypedPrelude.aFx61Or_inFix61, _root_.AlienTypedPrelude.aFx61Xor_inFix61, _root_.AlienTypedPrelude.aFx61Shl_inFix61, _root_.AlienTypedPrelude.aFx61Shr_inFix61, _root_.AlienTypedPrelude.aFx61ShlLit_inFix61, _root_.AlienTypedPrelude.aFx61ShrLit_inFix61, _root_.AlienPrelude.aTruth_aBool]))

-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.valid_transition_p: unsupported body expression or callee
def compute_active_id (__xal_var_p : Dualstackifcctx) (__xal_var_b : Dualstackifcctx) : _root_.Int64 :=
  (_root_.Int64.ofInt ((if ((_root_.AlienTypedPrelude.aFx61Eq ((__xal_var_p).state) (_root_.OsNetHardeningTypedExtracted.AlienNative.fo_ifc_up))) then (((__xal_var_p).ifc_id).toInt) else ((if ((_root_.AlienTypedPrelude.aFx61Eq ((__xal_var_b).state) (_root_.OsNetHardeningTypedExtracted.AlienNative.fo_ifc_up))) then (((__xal_var_b).ifc_id).toInt) else ((0 : _root_.Int)))))))

-- [unbridged: manual conditional AVal bridge required; reason: compute_active_id outside total auto-bridge fragment]

def ctx_is_unauth_p (__xal_var_c : Dualstackifcctx) : _root_.Bool :=
  (((_root_.AlienTypedPrelude.aFx61Eq ((__xal_var_c).link_kind) ((_root_.Int64.ofInt ((2 : _root_.Int)))))) || ((__xal_var_c).owe_unauth_ap))

-- [unbridged: manual conditional AVal bridge required; reason: ctx_is_unauth_p outside total auto-bridge fragment]

def ct_eq_bytes (__xal_var_a : (_root_.Array _root_.UInt8)) (__xal_var_b : (_root_.Array _root_.UInt8)) (__xal_var_i : _root_.Int64) (__xal_var_n : _root_.Int64) (__xal_var_diff : _root_.Int64) : _root_.Bool :=
  if _h_wf : _root_.AlienPrelude.aFxWrap (__xal_var_i).toInt >= _root_.AlienPrelude.aFxWrap (__xal_var_n).toInt then (_root_.AlienTypedPrelude.aFx61Eq (__xal_var_diff) ((_root_.Int64.ofInt ((0 : _root_.Int)))))
  else (ct_eq_bytes __xal_var_a __xal_var_b (_root_.AlienTypedPrelude.aFx61Add (__xal_var_i) ((_root_.Int64.ofInt ((1 : _root_.Int))))) __xal_var_n (_root_.AlienTypedPrelude.aFx61Or (__xal_var_diff) ((_root_.AlienTypedPrelude.aFx61Xor ((_root_.Int64.ofInt ((_root_.Int.ofNat ((_root_.AlienTypedPrelude.aStrByteAtI (__xal_var_a) ((__xal_var_i).toInt))).toNat)))) ((_root_.Int64.ofInt ((_root_.Int.ofNat ((_root_.AlienTypedPrelude.aStrByteAtI (__xal_var_b) ((__xal_var_i).toInt))).toNat))))))))
termination_by (_root_.AlienPrelude.aFxWrap (__xal_var_n).toInt - _root_.AlienPrelude.aFxWrap (__xal_var_i).toInt).toNat
decreasing_by
  have _hb1 := _root_.AlienTypedPrelude.alien_fxWrap_bounds (__xal_var_i).toInt
  have _hb2 := _root_.AlienTypedPrelude.alien_fxWrap_bounds (__xal_var_n).toInt
  simp only [_root_.AlienTypedPrelude.aFx61Add, _root_.AlienTypedPrelude.aFx61OfInt_toInt, _root_.AlienPrelude.aFxAddInt, _root_.AlienTypedPrelude.alien_fxWrap_idemp]
  have _hk : _root_.AlienPrelude.aFxWrap (_root_.Int64.ofInt 1).toInt = 1 := by decide
  rw [_hk]
  exact _root_.AlienTypedPrelude.wf_fx61_countup (_root_.AlienPrelude.aFxWrap (__xal_var_i).toInt) (_root_.AlienPrelude.aFxWrap (__xal_var_n).toInt) 1 (by omega) (by omega) (by unfold _root_.AlienTypedPrelude.alienInFix61 _root_.AlienPrelude.aFxHalf at *; omega)

-- [unbridged: manual conditional fuel bridge required; loop-class: wf-fx-up ct_eq_bytes]

-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.ack_credit_loop: unsupported loop body or refined carrier
def sum_pkts_loop (__xal_var_pkts : (_root_.List (_root_.Prod _root_.Int64 _root_.Int64))) (__xal_var_acc : _root_.Int64) : _root_.Int64 :=
  match __xal_var_pkts with
  | [] => __xal_var_acc
  | ___xwf_h2 :: ___xwf_t3 => (sum_pkts_loop ___xwf_t3 (_root_.AlienTypedPrelude.aFx61Add (__xal_var_acc) ((___xwf_h2).2)))

-- [unbridged: manual conditional fuel bridge required; loop-class: list-rec sum_pkts_loop]

-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.dyn_evict_rev: unclassified or mutual recursive loop
-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.os_net_quic_ct_eq_str: unsupported body expression or callee
-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.os_net_quic_ack_credit_pkts: unsupported body expression or callee
def os_net_quic_sum_pkts (__xal_var_pkts : (_root_.List (_root_.Prod _root_.Int64 _root_.Int64))) : _root_.Int64 :=
  (_root_.OsNetHardeningTypedExtracted.AlienNative.sum_pkts_loop __xal_var_pkts (_root_.Int64.ofInt ((0 : _root_.Int))))

-- [unbridged: manual conditional AVal bridge required; reason: os_net_quic_sum_pkts outside total auto-bridge fragment]

-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.dyn_evict: unsupported body expression or callee
-- [alien-lean --typed] omitted OsNetHardeningTypedExtracted.AlienNative.os_net_h2_hpack_dyn_insert: unsupported body expression or callee
end AlienNative

end OsNetHardeningTypedExtracted
