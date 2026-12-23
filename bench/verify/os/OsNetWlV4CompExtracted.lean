-- Mechanically extracted from pure Alien by alien-lean (Lean 4 Init only)
import AlienPrelude

namespace OsNetWlV4CompExtracted

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open AlienPrelude
variable [AValModel]

inductive ResultOption (a : Type) where
  | result_none : ResultOption a
  | result_some (val : a) : ResultOption a
  deriving Repr, DecidableEq

inductive ResultResult (ok : Type) (err : Type) where
  | result_ok (val : ok) : ResultResult ok err
  | result_err (__xal_f_err : err) : ResultResult ok err
  deriving Repr, DecidableEq

structure OsAccessDomainstate where
  dom_id : Int
  name : List UInt8
  gen : Int
  untrusted : Bool
  hwm_cls : Int
  foreign_hwm : Int
  sinks_ceil : Int
  slot_count : Int
  deriving Repr, DecidableEq

@[simp] def os_access_make_domainstate (__xal_var_dom_45_id : AVal) (__xal_var_name : AVal) (__xal_var_gen : AVal) (__xal_var_untrusted : AVal) (__xal_var_hwm_45_cls : AVal) (__xal_var_foreign_45_hwm : AVal) (__xal_var_sinks_45_ceil : AVal) (__xal_var_slot_45_count : AVal) : AVal := (aGuard (aIn61 __xal_var_dom_45_id) (aGuardTy (aIsStr __xal_var_name) __xal_var_name (aGuard (aIn61 __xal_var_gen) (aGuard (aIn61 __xal_var_hwm_45_cls) (aGuard (aIn61 __xal_var_foreign_45_hwm) (aGuard (aIn61 __xal_var_sinks_45_ceil) (aGuard (aIn61 __xal_var_slot_45_count) (AVal.vec [AVal.sym "__struct_os.access/domainstate", __xal_var_dom_45_id, __xal_var_name, __xal_var_gen, __xal_var_untrusted, __xal_var_hwm_45_cls, __xal_var_foreign_45_hwm, __xal_var_sinks_45_ceil, __xal_var_slot_45_count]))))))))
@[simp] def os_access_domainstate_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.access/domainstate", _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_access_domainstate_dom_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_access_domainstate_with_dom_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_access_domainstate_name (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (let __xal_ret := (aVecRef v (AVal.int 2)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_domainstate_with_name (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 2) nv))
@[simp] def os_access_domainstate_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_access_domainstate_with_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_access_domainstate_untrusted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aVecRef v (AVal.int 4))
@[simp] def os_access_domainstate_with_untrusted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aVecSet v (AVal.int 4) nv)
@[simp] def os_access_domainstate_hwm_cls (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_access_domainstate_with_hwm_cls (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_access_domainstate_foreign_hwm (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_access_domainstate_with_foreign_hwm (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_access_domainstate_sinks_ceil (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_access_domainstate_with_sinks_ceil (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_access_domainstate_slot_count (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_access_domainstate_with_slot_count (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))

structure OsAccessCaprecord where
  slot_id : Int
  cap_kind : Int
  parent_slot_id : Int
  parent_slot_epoch : Int
  depth : Int
  boot_id : Int
  space_id : Int
  obj_id : Int
  grantor_dom : Int
  policy_epoch : Int
  pinned_cid : List UInt8
  owner_dom : Int
  owner_gen : Int
  obj_epoch : Int
  slot_epoch : Int
  op_mask : Int
  type_mask : Int
  sink_mask : Int
  meta_mask : Int
  flags : Int
  max_cls : Int
  req_tag : List UInt8
  lease_exp : Int
  active : Bool
  deriving Repr, DecidableEq

@[simp] def os_access_make_caprecord (__xal_var_slot_45_id : AVal) (__xal_var_cap_45_kind : AVal) (__xal_var_parent_45_slot_45_id : AVal) (__xal_var_parent_45_slot_45_epoch : AVal) (__xal_var_depth : AVal) (__xal_var_boot_45_id : AVal) (__xal_var_space_45_id : AVal) (__xal_var_obj_45_id : AVal) (__xal_var_grantor_45_dom : AVal) (__xal_var_policy_45_epoch : AVal) (__xal_var_pinned_45_cid : AVal) (__xal_var_owner_45_dom : AVal) (__xal_var_owner_45_gen : AVal) (__xal_var_obj_45_epoch : AVal) (__xal_var_slot_45_epoch : AVal) (__xal_var_op_45_mask : AVal) (__xal_var_type_45_mask : AVal) (__xal_var_sink_45_mask : AVal) (__xal_var_meta_45_mask : AVal) (__xal_var_flags : AVal) (__xal_var_max_45_cls : AVal) (__xal_var_req_45_tag : AVal) (__xal_var_lease_45_exp : AVal) (__xal_var_active : AVal) : AVal := (aGuard (aIn61 __xal_var_slot_45_id) (aGuard (aIn61 __xal_var_cap_45_kind) (aGuard (aIn61 __xal_var_parent_45_slot_45_id) (aGuard (aIn61 __xal_var_parent_45_slot_45_epoch) (aGuard (aIn61 __xal_var_depth) (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_space_45_id) (aGuard (aIn61 __xal_var_obj_45_id) (aGuard (aIn61 __xal_var_grantor_45_dom) (aGuard (aIn61 __xal_var_policy_45_epoch) (aGuardTy (aIsStr __xal_var_pinned_45_cid) __xal_var_pinned_45_cid (aGuard (aIn61 __xal_var_owner_45_dom) (aGuard (aIn61 __xal_var_owner_45_gen) (aGuard (aIn61 __xal_var_obj_45_epoch) (aGuard (aIn61 __xal_var_slot_45_epoch) (aGuard (aIn61 __xal_var_op_45_mask) (aGuard (aIn61 __xal_var_type_45_mask) (aGuard (aIn61 __xal_var_sink_45_mask) (aGuard (aIn61 __xal_var_meta_45_mask) (aGuard (aIn61 __xal_var_flags) (aGuard (aIn61 __xal_var_max_45_cls) (aGuardTy (aIsStr __xal_var_req_45_tag) __xal_var_req_45_tag (aGuard (aIn61 __xal_var_lease_45_exp) (AVal.vec [AVal.sym "__struct_os.access/caprecord", __xal_var_slot_45_id, __xal_var_cap_45_kind, __xal_var_parent_45_slot_45_id, __xal_var_parent_45_slot_45_epoch, __xal_var_depth, __xal_var_boot_45_id, __xal_var_space_45_id, __xal_var_obj_45_id, __xal_var_grantor_45_dom, __xal_var_policy_45_epoch, __xal_var_pinned_45_cid, __xal_var_owner_45_dom, __xal_var_owner_45_gen, __xal_var_obj_45_epoch, __xal_var_slot_45_epoch, __xal_var_op_45_mask, __xal_var_type_45_mask, __xal_var_sink_45_mask, __xal_var_meta_45_mask, __xal_var_flags, __xal_var_max_45_cls, __xal_var_req_45_tag, __xal_var_lease_45_exp, __xal_var_active]))))))))))))))))))))))))
@[simp] def os_access_caprecord_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.access/caprecord", _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_access_caprecord_slot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_access_caprecord_with_slot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_access_caprecord_cap_kind (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_access_caprecord_with_cap_kind (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_access_caprecord_parent_slot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_access_caprecord_with_parent_slot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_access_caprecord_parent_slot_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_access_caprecord_with_parent_slot_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_access_caprecord_depth (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_access_caprecord_with_depth (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_access_caprecord_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_access_caprecord_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_access_caprecord_space_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_access_caprecord_with_space_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_access_caprecord_obj_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_access_caprecord_with_obj_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_access_caprecord_grantor_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_access_caprecord_with_grantor_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_access_caprecord_policy_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_access_caprecord_with_policy_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_access_caprecord_pinned_cid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (let __xal_ret := (aVecRef v (AVal.int 11)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_caprecord_with_pinned_cid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 11) nv))
@[simp] def os_access_caprecord_owner_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 12)))
@[simp] def os_access_caprecord_with_owner_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 12) nv))
@[simp] def os_access_caprecord_owner_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 13) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 13)))
@[simp] def os_access_caprecord_with_owner_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 13) nv))
@[simp] def os_access_caprecord_obj_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 14) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 14)))
@[simp] def os_access_caprecord_with_obj_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 14) nv))
@[simp] def os_access_caprecord_slot_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 15) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 15)))
@[simp] def os_access_caprecord_with_slot_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 15) nv))
@[simp] def os_access_caprecord_op_mask (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 16) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 16)))
@[simp] def os_access_caprecord_with_op_mask (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 16) nv))
@[simp] def os_access_caprecord_type_mask (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 17) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 17)))
@[simp] def os_access_caprecord_with_type_mask (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 17) nv))
@[simp] def os_access_caprecord_sink_mask (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 18) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 18)))
@[simp] def os_access_caprecord_with_sink_mask (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 18) nv))
@[simp] def os_access_caprecord_meta_mask (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 19) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 19)))
@[simp] def os_access_caprecord_with_meta_mask (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 19) nv))
@[simp] def os_access_caprecord_flags (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 20) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 20)))
@[simp] def os_access_caprecord_with_flags (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 20) nv))
@[simp] def os_access_caprecord_max_cls (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 21) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 21)))
@[simp] def os_access_caprecord_with_max_cls (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 21) nv))
@[simp] def os_access_caprecord_req_tag (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 22) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (let __xal_ret := (aVecRef v (AVal.int 22)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_caprecord_with_req_tag (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 22) nv))
@[simp] def os_access_caprecord_lease_exp (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 23) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aRet61 (aVecRef v (AVal.int 23)))
@[simp] def os_access_caprecord_with_lease_exp (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 23) nv))
@[simp] def os_access_caprecord_active (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 24) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aVecRef v (AVal.int 24))
@[simp] def os_access_caprecord_with_active (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) v) v (aVecSet v (AVal.int 24) nv)

structure OsAccessStreamhandle where
  stream_id : Int
  slot_id : Int
  slot_epoch : Int
  oneshot : Int
  boot_id : Int
  owner_dom : Int
  owner_gen : Int
  space_id : Int
  obj_id : Int
  snap_id : Int
  obj_epoch : Int
  policy_epoch : Int
  req_tag : List UInt8
  pinned_cid : List UInt8
  lease_exp : Int
  anc_slots : List AVal
  deriving Repr, DecidableEq

@[simp] def os_access_make_streamhandle (__xal_var_stream_45_id : AVal) (__xal_var_slot_45_id : AVal) (__xal_var_slot_45_epoch : AVal) (__xal_var_oneshot : AVal) (__xal_var_boot_45_id : AVal) (__xal_var_owner_45_dom : AVal) (__xal_var_owner_45_gen : AVal) (__xal_var_space_45_id : AVal) (__xal_var_obj_45_id : AVal) (__xal_var_snap_45_id : AVal) (__xal_var_obj_45_epoch : AVal) (__xal_var_policy_45_epoch : AVal) (__xal_var_req_45_tag : AVal) (__xal_var_pinned_45_cid : AVal) (__xal_var_lease_45_exp : AVal) (__xal_var_anc_45_slots : AVal) : AVal := (aGuard (aIn61 __xal_var_stream_45_id) (aGuard (aIn61 __xal_var_slot_45_id) (aGuard (aIn61 __xal_var_slot_45_epoch) (aGuard (aIn61 __xal_var_oneshot) (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_owner_45_dom) (aGuard (aIn61 __xal_var_owner_45_gen) (aGuard (aIn61 __xal_var_space_45_id) (aGuard (aIn61 __xal_var_obj_45_id) (aGuard (aIn61 __xal_var_snap_45_id) (aGuard (aIn61 __xal_var_obj_45_epoch) (aGuard (aIn61 __xal_var_policy_45_epoch) (aGuardTy (aIsStr __xal_var_req_45_tag) __xal_var_req_45_tag (aGuardTy (aIsStr __xal_var_pinned_45_cid) __xal_var_pinned_45_cid (aGuard (aIn61 __xal_var_lease_45_exp) (aGuardTy (aIsList __xal_var_anc_45_slots) __xal_var_anc_45_slots (AVal.vec [AVal.sym "__struct_os.access/streamhandle", __xal_var_stream_45_id, __xal_var_slot_45_id, __xal_var_slot_45_epoch, __xal_var_oneshot, __xal_var_boot_45_id, __xal_var_owner_45_dom, __xal_var_owner_45_gen, __xal_var_space_45_id, __xal_var_obj_45_id, __xal_var_snap_45_id, __xal_var_obj_45_epoch, __xal_var_policy_45_epoch, __xal_var_req_45_tag, __xal_var_pinned_45_cid, __xal_var_lease_45_exp, __xal_var_anc_45_slots])))))))))))))))))
@[simp] def os_access_streamhandle_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.access/streamhandle", _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_access_streamhandle_stream_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_access_streamhandle_with_stream_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_access_streamhandle_slot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_access_streamhandle_with_slot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_access_streamhandle_slot_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_access_streamhandle_with_slot_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_access_streamhandle_oneshot (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_access_streamhandle_with_oneshot (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_access_streamhandle_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_access_streamhandle_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_access_streamhandle_owner_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_access_streamhandle_with_owner_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_access_streamhandle_owner_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_access_streamhandle_with_owner_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_access_streamhandle_space_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_access_streamhandle_with_space_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_access_streamhandle_obj_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_access_streamhandle_with_obj_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_access_streamhandle_snap_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_access_streamhandle_with_snap_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_access_streamhandle_obj_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def os_access_streamhandle_with_obj_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))
@[simp] def os_access_streamhandle_policy_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 12)))
@[simp] def os_access_streamhandle_with_policy_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 12) nv))
@[simp] def os_access_streamhandle_req_tag (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 13) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (let __xal_ret := (aVecRef v (AVal.int 13)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_streamhandle_with_req_tag (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 13) nv))
@[simp] def os_access_streamhandle_pinned_cid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 14) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (let __xal_ret := (aVecRef v (AVal.int 14)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_streamhandle_with_pinned_cid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 14) nv))
@[simp] def os_access_streamhandle_lease_exp (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 15) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aRet61 (aVecRef v (AVal.int 15)))
@[simp] def os_access_streamhandle_with_lease_exp (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 15) nv))
@[simp] def os_access_streamhandle_anc_slots (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 16) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (let __xal_ret := (aVecRef v (AVal.int 16)); (aGuardTy (aIsList __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_streamhandle_with_anc_slots (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) v) v (aGuardTy (aIsList nv) nv (aVecSet v (AVal.int 16) nv))

structure OsAccessAccobject where
  space_id : Int
  obj_id : Int
  conf_cls : Int
  sealed : Int
  owner_dom : Int
  type_bit : Int
  allowed_sinks : Int
  origin_foreign : Int
  policy_epoch : Int
  erased : Int
  cid : List UInt8
  tags : List (List UInt8)
  deriving Repr, DecidableEq

@[simp] def os_access_make_accobject (__xal_var_space_45_id : AVal) (__xal_var_obj_45_id : AVal) (__xal_var_conf_45_cls : AVal) (__xal_var_sealed : AVal) (__xal_var_owner_45_dom : AVal) (__xal_var_type_45_bit : AVal) (__xal_var_allowed_45_sinks : AVal) (__xal_var_origin_45_foreign : AVal) (__xal_var_policy_45_epoch : AVal) (__xal_var_erased : AVal) (__xal_var_cid : AVal) (__xal_var_tags : AVal) : AVal := (aGuard (aIn61 __xal_var_space_45_id) (aGuard (aIn61 __xal_var_obj_45_id) (aGuard (aIn61 __xal_var_conf_45_cls) (aGuard (aIn61 __xal_var_sealed) (aGuard (aIn61 __xal_var_owner_45_dom) (aGuard (aIn61 __xal_var_type_45_bit) (aGuard (aIn61 __xal_var_allowed_45_sinks) (aGuard (aIn61 __xal_var_origin_45_foreign) (aGuard (aIn61 __xal_var_policy_45_epoch) (aGuard (aIn61 __xal_var_erased) (aGuardTy (aIsStr __xal_var_cid) __xal_var_cid (aGuardTy (aIsList __xal_var_tags) __xal_var_tags (AVal.vec [AVal.sym "__struct_os.access/accobject", __xal_var_space_45_id, __xal_var_obj_45_id, __xal_var_conf_45_cls, __xal_var_sealed, __xal_var_owner_45_dom, __xal_var_type_45_bit, __xal_var_allowed_45_sinks, __xal_var_origin_45_foreign, __xal_var_policy_45_epoch, __xal_var_erased, __xal_var_cid, __xal_var_tags])))))))))))))
@[simp] def os_access_accobject_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.access/accobject", _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_access_accobject_space_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_access_accobject_with_space_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_access_accobject_obj_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_access_accobject_with_obj_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_access_accobject_conf_cls (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_access_accobject_with_conf_cls (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_access_accobject_sealed (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_access_accobject_with_sealed (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_access_accobject_owner_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_access_accobject_with_owner_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_access_accobject_type_bit (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_access_accobject_with_type_bit (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_access_accobject_allowed_sinks (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_access_accobject_with_allowed_sinks (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_access_accobject_origin_foreign (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_access_accobject_with_origin_foreign (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_access_accobject_policy_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_access_accobject_with_policy_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_access_accobject_erased (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_access_accobject_with_erased (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_access_accobject_cid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (let __xal_ret := (aVecRef v (AVal.int 11)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_accobject_with_cid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 11) nv))
@[simp] def os_access_accobject_tags (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (let __xal_ret := (aVecRef v (AVal.int 12)); (aGuardTy (aIsList __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_accobject_with_tags (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/accobject" 12) v) v (aGuardTy (aIsList nv) nv (aVecSet v (AVal.int 12) nv))

structure OsAccessAccctx where
  live_boot : Int
  now_ms : Int
  live_obj_ep : Int
  anc_alive : Int
  deriving Repr, DecidableEq

@[simp] def os_access_make_accctx (__xal_var_live_45_boot : AVal) (__xal_var_now_45_ms : AVal) (__xal_var_live_45_obj_45_ep : AVal) (__xal_var_anc_45_alive : AVal) : AVal := (aGuard (aIn64 __xal_var_live_45_boot) (aGuard (aIn64 __xal_var_now_45_ms) (aGuard (aIn64 __xal_var_live_45_obj_45_ep) (aGuard (aIn64 __xal_var_anc_45_alive) (AVal.rawStruct 0 "__struct_os.access/accctx" [__xal_var_live_45_boot, __xal_var_now_45_ms, __xal_var_live_45_obj_45_ep, __xal_var_anc_45_alive])))))
@[simp] def os_access_accctx_p : AVal -> AVal
  | AVal.rawStruct 0 "__struct_os.access/accctx" [_, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_access_accctx_live_boot (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aVecRef v (AVal.int 1))
@[simp] def os_access_accctx_with_live_boot (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_access_accctx_now_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aVecRef v (AVal.int 2))
@[simp] def os_access_accctx_with_now_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_access_accctx_live_obj_ep (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aVecRef v (AVal.int 3))
@[simp] def os_access_accctx_with_live_obj_ep (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_access_accctx_anc_alive (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aVecRef v (AVal.int 4))
@[simp] def os_access_accctx_with_anc_alive (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.access/accctx" 4) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 4) nv))

structure OsAccessStreamopenresult where
  cap : OsAccessCaprecord
  table : AVal
  dom : OsAccessDomainstate
  handle : OsAccessStreamhandle
  deriving Repr, DecidableEq

@[simp] def os_access_make_streamopenresult (__xal_var_cap : AVal) (__xal_var_table : AVal) (__xal_var_dom : AVal) (__xal_var_handle : AVal) : AVal := (aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) __xal_var_cap) __xal_var_cap (aGuardTy (aIsMap __xal_var_table) __xal_var_table (aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) __xal_var_dom) __xal_var_dom (aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) __xal_var_handle) __xal_var_handle (AVal.vec [AVal.sym "__struct_os.access/streamopenresult", __xal_var_cap, __xal_var_table, __xal_var_dom, __xal_var_handle])))))
@[simp] def os_access_streamopenresult_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.access/streamopenresult", _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_access_streamopenresult_cap (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (let __xal_ret := (aVecRef v (AVal.int 1)); (aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_streamopenresult_with_cap (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (aGuardTy ((aIsBoxedStruct "__struct_os.access/caprecord" 24) nv) nv (aVecSet v (AVal.int 1) nv))
@[simp] def os_access_streamopenresult_table (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (let __xal_ret := (aVecRef v (AVal.int 2)); (aGuardTy (aIsMap __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_streamopenresult_with_table (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (aGuardTy (aIsMap nv) nv (aVecSet v (AVal.int 2) nv))
@[simp] def os_access_streamopenresult_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (let __xal_ret := (aVecRef v (AVal.int 3)); (aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_streamopenresult_with_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (aGuardTy ((aIsBoxedStruct "__struct_os.access/domainstate" 8) nv) nv (aVecSet v (AVal.int 3) nv))
@[simp] def os_access_streamopenresult_handle (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (let __xal_ret := (aVecRef v (AVal.int 4)); (aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_access_streamopenresult_with_handle (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.access/streamopenresult" 4) v) v (aGuardTy ((aIsBoxedStruct "__struct_os.access/streamhandle" 16) nv) nv (aVecSet v (AVal.int 4) nv))

inductive OsNetAbiNetresult where
  | os_net_abi_netok : OsNetAbiNetresult
  | os_net_abi_netpending : OsNetAbiNetresult
  | os_net_abi_neterrcall : OsNetAbiNetresult
  | os_net_abi_neterrclean : OsNetAbiNetresult
  | os_net_abi_neterrreset : OsNetAbiNetresult
  | os_net_abi_neterrindeterminate : OsNetAbiNetresult
  deriving Repr, DecidableEq

structure OsNetAbiNetoutcome where
  res : OsNetAbiNetresult
  code : List UInt8
  milestone : Int
  status : Int
  payload_claimed : Int
  payload_delivered : Int
  idem_key : List UInt8
  handle : Int
  handle_gen : Int
  quarantined : Bool
  deriving Repr, DecidableEq

@[simp] def os_net_abi_make_netoutcome (__xal_var_res : AVal) (__xal_var_code : AVal) (__xal_var_milestone : AVal) (__xal_var_status : AVal) (__xal_var_payload_45_claimed : AVal) (__xal_var_payload_45_delivered : AVal) (__xal_var_idem_45_key : AVal) (__xal_var_handle : AVal) (__xal_var_handle_45_gen : AVal) (__xal_var_quarantined : AVal) : AVal := (aGuardTy ((fun __xal_v => aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netok" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netpending" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrcall" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrclean" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrreset" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrindeterminate" __xal_v) __xal_var_res) __xal_var_res (aGuardTy (aIsStr __xal_var_code) __xal_var_code (aGuard (aIn61 __xal_var_milestone) (aGuard (aIn61 __xal_var_status) (aGuard (aIn61 __xal_var_payload_45_claimed) (aGuard (aIn61 __xal_var_payload_45_delivered) (aGuardTy (aIsStr __xal_var_idem_45_key) __xal_var_idem_45_key (aGuard (aIn61 __xal_var_handle) (aGuard (aIn61 __xal_var_handle_45_gen) (AVal.vec [AVal.sym "__struct_os.net_abi/netoutcome", __xal_var_res, __xal_var_code, __xal_var_milestone, __xal_var_status, __xal_var_payload_45_claimed, __xal_var_payload_45_delivered, __xal_var_idem_45_key, __xal_var_handle, __xal_var_handle_45_gen, __xal_var_quarantined]))))))))))
@[simp] def os_net_abi_netoutcome_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_abi/netoutcome", _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_abi_netoutcome_res (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (let __xal_ret := (aVecRef v (AVal.int 1)); (aGuardTy ((fun __xal_v => aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netok" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netpending" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrcall" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrclean" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrreset" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrindeterminate" __xal_v) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_netoutcome_with_res (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuardTy ((fun __xal_v => aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netok" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netpending" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrcall" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrclean" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrreset" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrindeterminate" __xal_v) nv) nv (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_abi_netoutcome_code (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (let __xal_ret := (aVecRef v (AVal.int 2)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_netoutcome_with_code (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_abi_netoutcome_milestone (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_abi_netoutcome_with_milestone (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_abi_netoutcome_status (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_abi_netoutcome_with_status (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_abi_netoutcome_payload_claimed (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_abi_netoutcome_with_payload_claimed (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_abi_netoutcome_payload_delivered (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_abi_netoutcome_with_payload_delivered (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_abi_netoutcome_idem_key (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (let __xal_ret := (aVecRef v (AVal.int 7)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_netoutcome_with_idem_key (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_abi_netoutcome_handle (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_net_abi_netoutcome_with_handle (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_abi_netoutcome_handle_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_abi_netoutcome_with_handle_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_abi_netoutcome_quarantined (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aVecRef v (AVal.int 10))
@[simp] def os_net_abi_netoutcome_with_quarantined (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netoutcome" 10) v) v (aVecSet v (AVal.int 10) nv)

structure OsNetAbiNetresponsehead where
  status : Int
  headers : List AVal
  content_length : Int
  deriving Repr, DecidableEq

@[simp] def os_net_abi_make_netresponsehead (__xal_var_status : AVal) (__xal_var_headers : AVal) (__xal_var_content_45_length : AVal) : AVal := (aGuard (aIn61 __xal_var_status) (aGuardTy (aIsList __xal_var_headers) __xal_var_headers (aGuard (aIn61 __xal_var_content_45_length) (AVal.vec [AVal.sym "__struct_os.net_abi/netresponsehead", __xal_var_status, __xal_var_headers, __xal_var_content_45_length]))))
@[simp] def os_net_abi_netresponsehead_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_abi/netresponsehead", _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_abi_netresponsehead_status (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netresponsehead" 3) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_abi_netresponsehead_with_status (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netresponsehead" 3) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_abi_netresponsehead_headers (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netresponsehead" 3) v) v (let __xal_ret := (aVecRef v (AVal.int 2)); (aGuardTy (aIsList __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_netresponsehead_with_headers (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netresponsehead" 3) v) v (aGuardTy (aIsList nv) nv (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_abi_netresponsehead_content_length (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netresponsehead" 3) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_abi_netresponsehead_with_content_length (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/netresponsehead" 3) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))

structure OsNetAbiFlowsnapshot where
  cid : List UInt8
  obj_size : Int
  obj_cls : Int
  obj_owner : Int
  origin_foreign : Int
  obj_sinks : Int
  method : Int
  host : List UInt8
  port : Int
  path : List UInt8
  deriving Repr, DecidableEq

@[simp] def os_net_abi_make_flowsnapshot (__xal_var_cid : AVal) (__xal_var_obj_45_size : AVal) (__xal_var_obj_45_cls : AVal) (__xal_var_obj_45_owner : AVal) (__xal_var_origin_45_foreign : AVal) (__xal_var_obj_45_sinks : AVal) (__xal_var_method : AVal) (__xal_var_host : AVal) (__xal_var_port : AVal) (__xal_var_path : AVal) : AVal := (aGuardTy (aIsStr __xal_var_cid) __xal_var_cid (aGuard (aIn61 __xal_var_obj_45_size) (aGuard (aIn61 __xal_var_obj_45_cls) (aGuard (aIn61 __xal_var_obj_45_owner) (aGuard (aIn61 __xal_var_origin_45_foreign) (aGuard (aIn61 __xal_var_obj_45_sinks) (aGuard (aIn61 __xal_var_method) (aGuardTy (aIsStr __xal_var_host) __xal_var_host (aGuard (aIn61 __xal_var_port) (aGuardTy (aIsStr __xal_var_path) __xal_var_path (AVal.vec [AVal.sym "__struct_os.net_abi/flowsnapshot", __xal_var_cid, __xal_var_obj_45_size, __xal_var_obj_45_cls, __xal_var_obj_45_owner, __xal_var_origin_45_foreign, __xal_var_obj_45_sinks, __xal_var_method, __xal_var_host, __xal_var_port, __xal_var_path])))))))))))
@[simp] def os_net_abi_flowsnapshot_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_abi/flowsnapshot", _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_abi_flowsnapshot_cid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (let __xal_ret := (aVecRef v (AVal.int 1)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_flowsnapshot_with_cid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_abi_flowsnapshot_obj_size (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_abi_flowsnapshot_with_obj_size (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_abi_flowsnapshot_obj_cls (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_abi_flowsnapshot_with_obj_cls (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_abi_flowsnapshot_obj_owner (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_abi_flowsnapshot_with_obj_owner (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_abi_flowsnapshot_origin_foreign (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_abi_flowsnapshot_with_origin_foreign (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_abi_flowsnapshot_obj_sinks (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_abi_flowsnapshot_with_obj_sinks (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_abi_flowsnapshot_method (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_abi_flowsnapshot_with_method (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_abi_flowsnapshot_host (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (let __xal_ret := (aVecRef v (AVal.int 8)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_flowsnapshot_with_host (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_abi_flowsnapshot_port (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_abi_flowsnapshot_with_port (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_abi_flowsnapshot_path (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (let __xal_ret := (aVecRef v (AVal.int 10)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_flowsnapshot_with_path (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowsnapshot" 10) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 10) nv))

structure OsNetAbiFlowpreflight where
  space_id : Int
  obj_id : Int
  obj_cls : Int
  origin_foreign : Int
  obj_sinks : Int
  obj_owner : Int
  obj_size : Int
  cid : List UInt8
  cap_kind : Int
  cap_flags : Int
  cid_pinned : Int
  deriving Repr, DecidableEq

@[simp] def os_net_abi_make_flowpreflight (__xal_var_space_45_id : AVal) (__xal_var_obj_45_id : AVal) (__xal_var_obj_45_cls : AVal) (__xal_var_origin_45_foreign : AVal) (__xal_var_obj_45_sinks : AVal) (__xal_var_obj_45_owner : AVal) (__xal_var_obj_45_size : AVal) (__xal_var_cid : AVal) (__xal_var_cap_45_kind : AVal) (__xal_var_cap_45_flags : AVal) (__xal_var_cid_45_pinned : AVal) : AVal := (aGuard (aIn61 __xal_var_space_45_id) (aGuard (aIn61 __xal_var_obj_45_id) (aGuard (aIn61 __xal_var_obj_45_cls) (aGuard (aIn61 __xal_var_origin_45_foreign) (aGuard (aIn61 __xal_var_obj_45_sinks) (aGuard (aIn61 __xal_var_obj_45_owner) (aGuard (aIn61 __xal_var_obj_45_size) (aGuardTy (aIsStr __xal_var_cid) __xal_var_cid (aGuard (aIn61 __xal_var_cap_45_kind) (aGuard (aIn61 __xal_var_cap_45_flags) (aGuard (aIn61 __xal_var_cid_45_pinned) (AVal.vec [AVal.sym "__struct_os.net_abi/flowpreflight", __xal_var_space_45_id, __xal_var_obj_45_id, __xal_var_obj_45_cls, __xal_var_origin_45_foreign, __xal_var_obj_45_sinks, __xal_var_obj_45_owner, __xal_var_obj_45_size, __xal_var_cid, __xal_var_cap_45_kind, __xal_var_cap_45_flags, __xal_var_cid_45_pinned]))))))))))))
@[simp] def os_net_abi_flowpreflight_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_abi/flowpreflight", _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_abi_flowpreflight_space_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_abi_flowpreflight_with_space_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_abi_flowpreflight_obj_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_abi_flowpreflight_with_obj_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_abi_flowpreflight_obj_cls (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_abi_flowpreflight_with_obj_cls (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_abi_flowpreflight_origin_foreign (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_abi_flowpreflight_with_origin_foreign (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_abi_flowpreflight_obj_sinks (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_abi_flowpreflight_with_obj_sinks (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_abi_flowpreflight_obj_owner (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_abi_flowpreflight_with_obj_owner (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_abi_flowpreflight_obj_size (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_abi_flowpreflight_with_obj_size (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_abi_flowpreflight_cid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (let __xal_ret := (aVecRef v (AVal.int 8)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_abi_flowpreflight_with_cid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_abi_flowpreflight_cap_kind (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_abi_flowpreflight_with_cap_kind (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_abi_flowpreflight_cap_flags (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_net_abi_flowpreflight_with_cap_flags (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_net_abi_flowpreflight_cid_pinned (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def os_net_abi_flowpreflight_with_cid_pinned (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_abi/flowpreflight" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))

inductive OsNetAbiFsexportcmd where
  | os_net_abi_fsownerlookup (boot_id : Int) (caller_dom : Int) (caller_gen : Int) (picker_slot : Int) : OsNetAbiFsexportcmd
  | os_net_abi_fspreflight (op_id : Int) (op_gen : Int) (picker_slot : Int) (picker_epoch : Int) (req_sink : Int) : OsNetAbiFsexportcmd
  | os_net_abi_fsopen (op_id : Int) (op_gen : Int) (picker_slot : Int) (picker_epoch : Int) (req_sink : Int) (expected : OsNetAbiFlowpreflight) : OsNetAbiFsexportcmd
  | os_net_abi_fschunkcheck (op_id : Int) (op_gen : Int) (stream_id : Int) : OsNetAbiFsexportcmd
  | os_net_abi_fsread (op_id : Int) (op_gen : Int) (stream_id : Int) (max_bytes : Int) : OsNetAbiFsexportcmd
  | os_net_abi_fsclose (op_id : Int) (op_gen : Int) (stream_id : Int) : OsNetAbiFsexportcmd
  | os_net_abi_fslatch (op_id : Int) (op_gen : Int) : OsNetAbiFsexportcmd
  deriving Repr, DecidableEq

inductive OsNetAbiFsexportresult where
  | os_net_abi_fsowned (live : Bool) (guard_locator : Int) : OsNetAbiFsexportresult
  | os_net_abi_fspreflightok (snapshot : OsNetAbiFlowpreflight) : OsNetAbiFsexportresult
  | os_net_abi_fspreflightdenied : OsNetAbiFsexportresult
  | os_net_abi_fschunkok : OsNetAbiFsexportresult
  | os_net_abi_fschunkdenied (code : List UInt8) : OsNetAbiFsexportresult
  | os_net_abi_fsopened (stream_id : Int) (cid : List UInt8) (obj_size : Int) (obj_cls : Int) (obj_owner : Int) (origin_foreign : Int) (obj_sinks : Int) : OsNetAbiFsexportresult
  | os_net_abi_fsopenfailed (code : List UInt8) : OsNetAbiFsexportresult
  | os_net_abi_fschunk (bytes : List UInt8) : OsNetAbiFsexportresult
  | os_net_abi_fsend : OsNetAbiFsexportresult
  | os_net_abi_fsfailed (code : List UInt8) : OsNetAbiFsexportresult
  | os_net_abi_fsclosed : OsNetAbiFsexportresult
  | os_net_abi_fslatched (won : Bool) : OsNetAbiFsexportresult
  deriving Repr, DecidableEq

inductive OsNetAbiFramecmd where
  | os_net_abi_frameposttx (ifc_epoch : Int) (buf_id : Int) (gen : Int) (frame : List UInt8) : OsNetAbiFramecmd
  | os_net_abi_framerepostrx (ifc_epoch : Int) (buf_id : Int) (gen : Int) : OsNetAbiFramecmd
  deriving Repr, DecidableEq

inductive OsNetAbiFrameevent where
  | os_net_abi_framerxdone (ifc_epoch : Int) (buf_id : Int) (gen : Int) (frame : List UInt8) : OsNetAbiFrameevent
  | os_net_abi_frametxdone (ifc_epoch : Int) (buf_id : Int) (gen : Int) : OsNetAbiFrameevent
  deriving Repr, DecidableEq

structure OsNetAbiNettimeinterval where
  quality : Int
  lo_ms : Int
  hi_ms : Int
  deriving Repr, DecidableEq

@[simp] def os_net_abi_make_nettimeinterval (__xal_var_quality : AVal) (__xal_var_lo_45_ms : AVal) (__xal_var_hi_45_ms : AVal) : AVal := (aGuard (aIn64 __xal_var_quality) (aGuard (aIn64 __xal_var_lo_45_ms) (aGuard (aIn64 __xal_var_hi_45_ms) (AVal.rawStruct 0 "__struct_os.net_abi/nettimeinterval" [__xal_var_quality, __xal_var_lo_45_ms, __xal_var_hi_45_ms]))))
@[simp] def os_net_abi_nettimeinterval_p : AVal -> AVal
  | AVal.rawStruct 0 "__struct_os.net_abi/nettimeinterval" [_, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_abi_nettimeinterval_quality (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.net_abi/nettimeinterval" 3) v) v (aVecRef v (AVal.int 1))
@[simp] def os_net_abi_nettimeinterval_with_quality (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.net_abi/nettimeinterval" 3) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_abi_nettimeinterval_lo_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.net_abi/nettimeinterval" 3) v) v (aVecRef v (AVal.int 2))
@[simp] def os_net_abi_nettimeinterval_with_lo_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.net_abi/nettimeinterval" 3) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_abi_nettimeinterval_hi_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.net_abi/nettimeinterval" 3) v) v (aVecRef v (AVal.int 3))
@[simp] def os_net_abi_nettimeinterval_with_hi_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.net_abi/nettimeinterval" 3) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 3) nv))

structure OsNetWlAbiScanpermitpage where
  seq : Int
  boot_id : Int
  radio_id : Int
  attachment_id : Int
  permit_gen : Int
  sess_id : Int
  sess_epoch : Int
  rf_power_epoch : Int
  display_epoch : Int
  expires_ms : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_scanpermitpage (__xal_var_seq : AVal) (__xal_var_boot_45_id : AVal) (__xal_var_radio_45_id : AVal) (__xal_var_attachment_45_id : AVal) (__xal_var_permit_45_gen : AVal) (__xal_var_sess_45_id : AVal) (__xal_var_sess_45_epoch : AVal) (__xal_var_rf_45_power_45_epoch : AVal) (__xal_var_display_45_epoch : AVal) (__xal_var_expires_45_ms : AVal) : AVal := (aGuard (aIn61 __xal_var_seq) (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_radio_45_id) (aGuard (aIn61 __xal_var_attachment_45_id) (aGuard (aIn61 __xal_var_permit_45_gen) (aGuard (aIn61 __xal_var_sess_45_id) (aGuard (aIn61 __xal_var_sess_45_epoch) (aGuard (aIn61 __xal_var_rf_45_power_45_epoch) (aGuard (aIn61 __xal_var_display_45_epoch) (aGuard (aIn61 __xal_var_expires_45_ms) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/scanpermitpage", __xal_var_seq, __xal_var_boot_45_id, __xal_var_radio_45_id, __xal_var_attachment_45_id, __xal_var_permit_45_gen, __xal_var_sess_45_id, __xal_var_sess_45_epoch, __xal_var_rf_45_power_45_epoch, __xal_var_display_45_epoch, __xal_var_expires_45_ms])))))))))))
@[simp] def os_net_wl_abi_scanpermitpage_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/scanpermitpage", _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_scanpermitpage_seq (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_wl_abi_scanpermitpage_with_seq (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_scanpermitpage_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_scanpermitpage_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_scanpermitpage_radio_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_scanpermitpage_with_radio_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_scanpermitpage_attachment_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_scanpermitpage_with_attachment_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_scanpermitpage_permit_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_wl_abi_scanpermitpage_with_permit_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_wl_abi_scanpermitpage_sess_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_wl_abi_scanpermitpage_with_sess_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_wl_abi_scanpermitpage_sess_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_wl_abi_scanpermitpage_with_sess_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_wl_abi_scanpermitpage_rf_power_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_net_wl_abi_scanpermitpage_with_rf_power_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_wl_abi_scanpermitpage_display_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_wl_abi_scanpermitpage_with_display_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_wl_abi_scanpermitpage_expires_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_net_wl_abi_scanpermitpage_with_expires_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))

structure OsNetWlAbiScanticket where
  boot_id : Int
  radio_id : Int
  attachment_id : Int
  rf_power_epoch : Int
  permit_gen : Int
  scan_txn_id : Int
  sess_id : Int
  sess_epoch : Int
  display_epoch : Int
  owner_dom : Int
  owner_gen : Int
  expires_ms : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_scanticket (__xal_var_boot_45_id : AVal) (__xal_var_radio_45_id : AVal) (__xal_var_attachment_45_id : AVal) (__xal_var_rf_45_power_45_epoch : AVal) (__xal_var_permit_45_gen : AVal) (__xal_var_scan_45_txn_45_id : AVal) (__xal_var_sess_45_id : AVal) (__xal_var_sess_45_epoch : AVal) (__xal_var_display_45_epoch : AVal) (__xal_var_owner_45_dom : AVal) (__xal_var_owner_45_gen : AVal) (__xal_var_expires_45_ms : AVal) : AVal := (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_radio_45_id) (aGuard (aIn61 __xal_var_attachment_45_id) (aGuard (aIn61 __xal_var_rf_45_power_45_epoch) (aGuard (aIn61 __xal_var_permit_45_gen) (aGuard (aIn61 __xal_var_scan_45_txn_45_id) (aGuard (aIn61 __xal_var_sess_45_id) (aGuard (aIn61 __xal_var_sess_45_epoch) (aGuard (aIn61 __xal_var_display_45_epoch) (aGuard (aIn61 __xal_var_owner_45_dom) (aGuard (aIn61 __xal_var_owner_45_gen) (aGuard (aIn61 __xal_var_expires_45_ms) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/scanticket", __xal_var_boot_45_id, __xal_var_radio_45_id, __xal_var_attachment_45_id, __xal_var_rf_45_power_45_epoch, __xal_var_permit_45_gen, __xal_var_scan_45_txn_45_id, __xal_var_sess_45_id, __xal_var_sess_45_epoch, __xal_var_display_45_epoch, __xal_var_owner_45_dom, __xal_var_owner_45_gen, __xal_var_expires_45_ms])))))))))))))
@[simp] def os_net_wl_abi_scanticket_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/scanticket", _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_scanticket_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_wl_abi_scanticket_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_scanticket_radio_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_scanticket_with_radio_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_scanticket_attachment_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_scanticket_with_attachment_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_scanticket_rf_power_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_scanticket_with_rf_power_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_scanticket_permit_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_wl_abi_scanticket_with_permit_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_wl_abi_scanticket_scan_txn_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_wl_abi_scanticket_with_scan_txn_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_wl_abi_scanticket_sess_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_wl_abi_scanticket_with_sess_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_wl_abi_scanticket_sess_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_net_wl_abi_scanticket_with_sess_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_wl_abi_scanticket_display_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_wl_abi_scanticket_with_display_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_wl_abi_scanticket_owner_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_net_wl_abi_scanticket_with_owner_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_net_wl_abi_scanticket_owner_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def os_net_wl_abi_scanticket_with_owner_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))
@[simp] def os_net_wl_abi_scanticket_expires_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aRet61 (aVecRef v (AVal.int 12)))
@[simp] def os_net_wl_abi_scanticket_with_expires_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 12) nv))

structure OsNetWlAbiScanpubcommit where
  quarantined : Bool
  term_latch : Bool
  rfkill_or_requal : Bool
  permit_invalid : Bool
  seq_exhausted : Bool
  pub_seq : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_scanpubcommit (__xal_var_quarantined : AVal) (__xal_var_term_45_latch : AVal) (__xal_var_rfkill_45_or_45_requal : AVal) (__xal_var_permit_45_invalid : AVal) (__xal_var_seq_45_exhausted : AVal) (__xal_var_pub_45_seq : AVal) : AVal := (aGuard (aIn61 __xal_var_pub_45_seq) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/scanpubcommit", __xal_var_quarantined, __xal_var_term_45_latch, __xal_var_rfkill_45_or_45_requal, __xal_var_permit_45_invalid, __xal_var_seq_45_exhausted, __xal_var_pub_45_seq]))
@[simp] def os_net_wl_abi_scanpubcommit_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/scanpubcommit", _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_scanpubcommit_quarantined (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecRef v (AVal.int 1))
@[simp] def os_net_wl_abi_scanpubcommit_with_quarantined (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def os_net_wl_abi_scanpubcommit_term_latch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecRef v (AVal.int 2))
@[simp] def os_net_wl_abi_scanpubcommit_with_term_latch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecSet v (AVal.int 2) nv)
@[simp] def os_net_wl_abi_scanpubcommit_rfkill_or_requal (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecRef v (AVal.int 3))
@[simp] def os_net_wl_abi_scanpubcommit_with_rfkill_or_requal (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecSet v (AVal.int 3) nv)
@[simp] def os_net_wl_abi_scanpubcommit_permit_invalid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecRef v (AVal.int 4))
@[simp] def os_net_wl_abi_scanpubcommit_with_permit_invalid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecSet v (AVal.int 4) nv)
@[simp] def os_net_wl_abi_scanpubcommit_seq_exhausted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecRef v (AVal.int 5))
@[simp] def os_net_wl_abi_scanpubcommit_with_seq_exhausted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aVecSet v (AVal.int 5) nv)
@[simp] def os_net_wl_abi_scanpubcommit_pub_seq (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_wl_abi_scanpubcommit_with_pub_seq (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/scanpubcommit" 6) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))

structure OsNetWlAbiRadiogateword where
  gate_closed : Bool
  pending_closes : Int
  gate_dead : Bool
  gate_epoch : Int
  active_cuts : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_radiogateword (__xal_var_gate_45_closed : AVal) (__xal_var_pending_45_closes : AVal) (__xal_var_gate_45_dead : AVal) (__xal_var_gate_45_epoch : AVal) (__xal_var_active_45_cuts : AVal) : AVal := (aGuard (aIn61 __xal_var_pending_45_closes) (aGuard (aIn61 __xal_var_gate_45_epoch) (aGuard (aIn61 __xal_var_active_45_cuts) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/radiogateword", __xal_var_gate_45_closed, __xal_var_pending_45_closes, __xal_var_gate_45_dead, __xal_var_gate_45_epoch, __xal_var_active_45_cuts]))))
@[simp] def os_net_wl_abi_radiogateword_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/radiogateword", _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_radiogateword_gate_closed (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aVecRef v (AVal.int 1))
@[simp] def os_net_wl_abi_radiogateword_with_gate_closed (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def os_net_wl_abi_radiogateword_pending_closes (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_radiogateword_with_pending_closes (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_radiogateword_gate_dead (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aVecRef v (AVal.int 3))
@[simp] def os_net_wl_abi_radiogateword_with_gate_dead (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aVecSet v (AVal.int 3) nv)
@[simp] def os_net_wl_abi_radiogateword_gate_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_radiogateword_with_gate_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_radiogateword_active_cuts (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_wl_abi_radiogateword_with_active_cuts (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/radiogateword" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))

structure OsNetWlAbiBlehandleword where
  fencing : Bool
  seq_exhausted : Bool
  handle_epoch : Int
  att_pub_seq : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_blehandleword (__xal_var_fencing : AVal) (__xal_var_seq_45_exhausted : AVal) (__xal_var_handle_45_epoch : AVal) (__xal_var_att_45_pub_45_seq : AVal) : AVal := (aGuard (aIn61 __xal_var_handle_45_epoch) (aGuard (aIn61 __xal_var_att_45_pub_45_seq) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/blehandleword", __xal_var_fencing, __xal_var_seq_45_exhausted, __xal_var_handle_45_epoch, __xal_var_att_45_pub_45_seq])))
@[simp] def os_net_wl_abi_blehandleword_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/blehandleword", _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_blehandleword_fencing (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aVecRef v (AVal.int 1))
@[simp] def os_net_wl_abi_blehandleword_with_fencing (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def os_net_wl_abi_blehandleword_seq_exhausted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aVecRef v (AVal.int 2))
@[simp] def os_net_wl_abi_blehandleword_with_seq_exhausted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aVecSet v (AVal.int 2) nv)
@[simp] def os_net_wl_abi_blehandleword_handle_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_blehandleword_with_handle_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_blehandleword_att_pub_seq (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_blehandleword_with_att_pub_seq (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/blehandleword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))

structure OsNetWlAbiBletxgateword where
  tx_fenced : Bool
  tx_exhausted : Bool
  tx_gate_epoch : Int
  active_tx_submits : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_bletxgateword (__xal_var_tx_45_fenced : AVal) (__xal_var_tx_45_exhausted : AVal) (__xal_var_tx_45_gate_45_epoch : AVal) (__xal_var_active_45_tx_45_submits : AVal) : AVal := (aGuard (aIn61 __xal_var_tx_45_gate_45_epoch) (aGuard (aIn61 __xal_var_active_45_tx_45_submits) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/bletxgateword", __xal_var_tx_45_fenced, __xal_var_tx_45_exhausted, __xal_var_tx_45_gate_45_epoch, __xal_var_active_45_tx_45_submits])))
@[simp] def os_net_wl_abi_bletxgateword_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/bletxgateword", _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_bletxgateword_tx_fenced (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aVecRef v (AVal.int 1))
@[simp] def os_net_wl_abi_bletxgateword_with_tx_fenced (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def os_net_wl_abi_bletxgateword_tx_exhausted (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aVecRef v (AVal.int 2))
@[simp] def os_net_wl_abi_bletxgateword_with_tx_exhausted (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aVecSet v (AVal.int 2) nv)
@[simp] def os_net_wl_abi_bletxgateword_tx_gate_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_bletxgateword_with_tx_gate_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_bletxgateword_active_tx_submits (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_bletxgateword_with_active_tx_submits (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/bletxgateword" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))

structure OsNetWlAbiWlconsentreservation where
  boot_id : Int
  consumer_dom : Int
  consumer_epoch : Int
  action_kind : Int
  radio_id : Int
  attach_gen : Int
  sess_epoch : Int
  rf_power_epoch : Int
  expires_ms : Int
  target_digest : List UInt8
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_wlconsentreservation (__xal_var_boot_45_id : AVal) (__xal_var_consumer_45_dom : AVal) (__xal_var_consumer_45_epoch : AVal) (__xal_var_action_45_kind : AVal) (__xal_var_radio_45_id : AVal) (__xal_var_attach_45_gen : AVal) (__xal_var_sess_45_epoch : AVal) (__xal_var_rf_45_power_45_epoch : AVal) (__xal_var_expires_45_ms : AVal) (__xal_var_target_45_digest : AVal) : AVal := (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_consumer_45_dom) (aGuard (aIn61 __xal_var_consumer_45_epoch) (aGuard (aIn61 __xal_var_action_45_kind) (aGuard (aIn61 __xal_var_radio_45_id) (aGuard (aIn61 __xal_var_attach_45_gen) (aGuard (aIn61 __xal_var_sess_45_epoch) (aGuard (aIn61 __xal_var_rf_45_power_45_epoch) (aGuard (aIn61 __xal_var_expires_45_ms) (aGuardTy (aIsStr __xal_var_target_45_digest) __xal_var_target_45_digest (AVal.vec [AVal.sym "__struct_os.net_wl_abi/wlconsentreservation", __xal_var_boot_45_id, __xal_var_consumer_45_dom, __xal_var_consumer_45_epoch, __xal_var_action_45_kind, __xal_var_radio_45_id, __xal_var_attach_45_gen, __xal_var_sess_45_epoch, __xal_var_rf_45_power_45_epoch, __xal_var_expires_45_ms, __xal_var_target_45_digest])))))))))))
@[simp] def os_net_wl_abi_wlconsentreservation_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/wlconsentreservation", _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_wlconsentreservation_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_consumer_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_consumer_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_consumer_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_consumer_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_action_kind (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_action_kind (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_radio_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_radio_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_attach_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_attach_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_sess_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_sess_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_rf_power_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_rf_power_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_expires_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_wl_abi_wlconsentreservation_with_expires_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_wl_abi_wlconsentreservation_target_digest (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (let __xal_ret := (aVecRef v (AVal.int 10)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_wlconsentreservation_with_target_digest (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlconsentreservation" 10) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 10) nv))

structure OsNetWlAbiAttsealedop where
  op_id : Int
  boot_id : Int
  radio_id : Int
  att_gen : Int
  rf_ep : Int
  conn_gen : Int
  sec_gen : Int
  cap_slot_id : Int
  cap_slot_epoch : Int
  cap_lease_exp_ms : Int
  db_gen : Int
  owner_dom : Int
  owner_gen : Int
  total_att_bytes : Int
  total_frags : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_attsealedop (__xal_var_op_45_id : AVal) (__xal_var_boot_45_id : AVal) (__xal_var_radio_45_id : AVal) (__xal_var_att_45_gen : AVal) (__xal_var_rf_45_ep : AVal) (__xal_var_conn_45_gen : AVal) (__xal_var_sec_45_gen : AVal) (__xal_var_cap_45_slot_45_id : AVal) (__xal_var_cap_45_slot_45_epoch : AVal) (__xal_var_cap_45_lease_45_exp_45_ms : AVal) (__xal_var_db_45_gen : AVal) (__xal_var_owner_45_dom : AVal) (__xal_var_owner_45_gen : AVal) (__xal_var_total_45_att_45_bytes : AVal) (__xal_var_total_45_frags : AVal) : AVal := (aGuard (aIn61 __xal_var_op_45_id) (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_radio_45_id) (aGuard (aIn61 __xal_var_att_45_gen) (aGuard (aIn61 __xal_var_rf_45_ep) (aGuard (aIn61 __xal_var_conn_45_gen) (aGuard (aIn61 __xal_var_sec_45_gen) (aGuard (aIn61 __xal_var_cap_45_slot_45_id) (aGuard (aIn61 __xal_var_cap_45_slot_45_epoch) (aGuard (aIn61 __xal_var_cap_45_lease_45_exp_45_ms) (aGuard (aIn61 __xal_var_db_45_gen) (aGuard (aIn61 __xal_var_owner_45_dom) (aGuard (aIn61 __xal_var_owner_45_gen) (aGuard (aIn61 __xal_var_total_45_att_45_bytes) (aGuard (aIn61 __xal_var_total_45_frags) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/attsealedop", __xal_var_op_45_id, __xal_var_boot_45_id, __xal_var_radio_45_id, __xal_var_att_45_gen, __xal_var_rf_45_ep, __xal_var_conn_45_gen, __xal_var_sec_45_gen, __xal_var_cap_45_slot_45_id, __xal_var_cap_45_slot_45_epoch, __xal_var_cap_45_lease_45_exp_45_ms, __xal_var_db_45_gen, __xal_var_owner_45_dom, __xal_var_owner_45_gen, __xal_var_total_45_att_45_bytes, __xal_var_total_45_frags]))))))))))))))))
@[simp] def os_net_wl_abi_attsealedop_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/attsealedop", _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_attsealedop_op_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_wl_abi_attsealedop_with_op_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_attsealedop_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_attsealedop_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_attsealedop_radio_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_attsealedop_with_radio_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_attsealedop_att_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_attsealedop_with_att_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_attsealedop_rf_ep (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_wl_abi_attsealedop_with_rf_ep (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_wl_abi_attsealedop_conn_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_wl_abi_attsealedop_with_conn_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_wl_abi_attsealedop_sec_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_wl_abi_attsealedop_with_sec_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_wl_abi_attsealedop_cap_slot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_net_wl_abi_attsealedop_with_cap_slot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_wl_abi_attsealedop_cap_slot_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_wl_abi_attsealedop_with_cap_slot_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_wl_abi_attsealedop_cap_lease_exp_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_net_wl_abi_attsealedop_with_cap_lease_exp_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_net_wl_abi_attsealedop_db_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def os_net_wl_abi_attsealedop_with_db_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))
@[simp] def os_net_wl_abi_attsealedop_owner_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 12)))
@[simp] def os_net_wl_abi_attsealedop_with_owner_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 12) nv))
@[simp] def os_net_wl_abi_attsealedop_owner_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 13) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 13)))
@[simp] def os_net_wl_abi_attsealedop_with_owner_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 13) nv))
@[simp] def os_net_wl_abi_attsealedop_total_att_bytes (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 14) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 14)))
@[simp] def os_net_wl_abi_attsealedop_with_total_att_bytes (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 14) nv))
@[simp] def os_net_wl_abi_attsealedop_total_frags (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 15) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aRet61 (aVecRef v (AVal.int 15)))
@[simp] def os_net_wl_abi_attsealedop_with_total_frags (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/attsealedop" 15) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 15) nv))

structure OsNetWlAbiWltxticket where
  boot_id : Int
  radio_id : Int
  att_gen : Int
  rf_ep : Int
  link_gen : Int
  reset_inc : Int
  tx_phase : Int
  cmd_class : Int
  func_id : Int
  ep_or_q : Int
  op_kind : Int
  op_id : Int
  frag_idx : Int
  total_frags : Int
  sec_gen : Int
  reg_gen : Int
  pdn_gen : Int
  ifc_epoch : Int
  scan_ticket : AVal
  bytes_sha256 : List UInt8
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_wltxticket (__xal_var_boot_45_id : AVal) (__xal_var_radio_45_id : AVal) (__xal_var_att_45_gen : AVal) (__xal_var_rf_45_ep : AVal) (__xal_var_link_45_gen : AVal) (__xal_var_reset_45_inc : AVal) (__xal_var_tx_45_phase : AVal) (__xal_var_cmd_45_class : AVal) (__xal_var_func_45_id : AVal) (__xal_var_ep_45_or_45_q : AVal) (__xal_var_op_45_kind : AVal) (__xal_var_op_45_id : AVal) (__xal_var_frag_45_idx : AVal) (__xal_var_total_45_frags : AVal) (__xal_var_sec_45_gen : AVal) (__xal_var_reg_45_gen : AVal) (__xal_var_pdn_45_gen : AVal) (__xal_var_ifc_45_epoch : AVal) (__xal_var_scan_45_ticket : AVal) (__xal_var_bytes_45_sha256 : AVal) : AVal := (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_radio_45_id) (aGuard (aIn61 __xal_var_att_45_gen) (aGuard (aIn61 __xal_var_rf_45_ep) (aGuard (aIn61 __xal_var_link_45_gen) (aGuard (aIn61 __xal_var_reset_45_inc) (aGuard (aIn61 __xal_var_tx_45_phase) (aGuard (aIn61 __xal_var_cmd_45_class) (aGuard (aIn61 __xal_var_func_45_id) (aGuard (aIn61 __xal_var_ep_45_or_45_q) (aGuard (aIn61 __xal_var_op_45_kind) (aGuard (aIn61 __xal_var_op_45_id) (aGuard (aIn61 __xal_var_frag_45_idx) (aGuard (aIn61 __xal_var_total_45_frags) (aGuard (aIn61 __xal_var_sec_45_gen) (aGuard (aIn61 __xal_var_reg_45_gen) (aGuard (aIn61 __xal_var_pdn_45_gen) (aGuard (aIn61 __xal_var_ifc_45_epoch) (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) __xal_var_scan_45_ticket) __xal_var_scan_45_ticket (aGuardTy (aIsStr __xal_var_bytes_45_sha256) __xal_var_bytes_45_sha256 (AVal.vec [AVal.sym "__struct_os.net_wl_abi/wltxticket", __xal_var_boot_45_id, __xal_var_radio_45_id, __xal_var_att_45_gen, __xal_var_rf_45_ep, __xal_var_link_45_gen, __xal_var_reset_45_inc, __xal_var_tx_45_phase, __xal_var_cmd_45_class, __xal_var_func_45_id, __xal_var_ep_45_or_45_q, __xal_var_op_45_kind, __xal_var_op_45_id, __xal_var_frag_45_idx, __xal_var_total_45_frags, __xal_var_sec_45_gen, __xal_var_reg_45_gen, __xal_var_pdn_45_gen, __xal_var_ifc_45_epoch, __xal_var_scan_45_ticket, __xal_var_bytes_45_sha256])))))))))))))))))))))
@[simp] def os_net_wl_abi_wltxticket_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/wltxticket", _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_wltxticket_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_wl_abi_wltxticket_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_wltxticket_radio_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_wltxticket_with_radio_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_wltxticket_att_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_wltxticket_with_att_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_wltxticket_rf_ep (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_wltxticket_with_rf_ep (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_wltxticket_link_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_wl_abi_wltxticket_with_link_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_wl_abi_wltxticket_reset_inc (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_wl_abi_wltxticket_with_reset_inc (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_wl_abi_wltxticket_tx_phase (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_wl_abi_wltxticket_with_tx_phase (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_wl_abi_wltxticket_cmd_class (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_net_wl_abi_wltxticket_with_cmd_class (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_wl_abi_wltxticket_func_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_wl_abi_wltxticket_with_func_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_wl_abi_wltxticket_ep_or_q (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_net_wl_abi_wltxticket_with_ep_or_q (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_net_wl_abi_wltxticket_op_kind (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def os_net_wl_abi_wltxticket_with_op_kind (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))
@[simp] def os_net_wl_abi_wltxticket_op_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 12)))
@[simp] def os_net_wl_abi_wltxticket_with_op_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 12) nv))
@[simp] def os_net_wl_abi_wltxticket_frag_idx (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 13) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 13)))
@[simp] def os_net_wl_abi_wltxticket_with_frag_idx (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 13) nv))
@[simp] def os_net_wl_abi_wltxticket_total_frags (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 14) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 14)))
@[simp] def os_net_wl_abi_wltxticket_with_total_frags (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 14) nv))
@[simp] def os_net_wl_abi_wltxticket_sec_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 15) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 15)))
@[simp] def os_net_wl_abi_wltxticket_with_sec_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 15) nv))
@[simp] def os_net_wl_abi_wltxticket_reg_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 16) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 16)))
@[simp] def os_net_wl_abi_wltxticket_with_reg_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 16) nv))
@[simp] def os_net_wl_abi_wltxticket_pdn_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 17) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 17)))
@[simp] def os_net_wl_abi_wltxticket_with_pdn_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 17) nv))
@[simp] def os_net_wl_abi_wltxticket_ifc_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 18) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aRet61 (aVecRef v (AVal.int 18)))
@[simp] def os_net_wl_abi_wltxticket_with_ifc_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 18) nv))
@[simp] def os_net_wl_abi_wltxticket_scan_ticket (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 19) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (let __xal_ret := (aVecRef v (AVal.int 19)); (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_wltxticket_with_scan_ticket (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) nv) nv (aVecSet v (AVal.int 19) nv))
@[simp] def os_net_wl_abi_wltxticket_bytes_sha256 (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 20) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (let __xal_ret := (aVecRef v (AVal.int 20)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_wltxticket_with_bytes_sha256 (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wltxticket" 20) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 20) nv))

structure OsNetWlAbiWlrxcompletion where
  boot_id : Int
  radio_id : Int
  att_gen : Int
  rf_ep : Int
  permit_gen : Int
  scan_txn_id : Int
  sess_id : Int
  sess_epoch : Int
  display_epoch : Int
  conn_gen : Int
  sec_gen : Int
  cid : Int
  sdu_seq : Int
  att_req_gen : Int
  reg_gen : Int
  pdn_gen : Int
  ifc_epoch : Int
  payload : List UInt8
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_wlrxcompletion (__xal_var_boot_45_id : AVal) (__xal_var_radio_45_id : AVal) (__xal_var_att_45_gen : AVal) (__xal_var_rf_45_ep : AVal) (__xal_var_permit_45_gen : AVal) (__xal_var_scan_45_txn_45_id : AVal) (__xal_var_sess_45_id : AVal) (__xal_var_sess_45_epoch : AVal) (__xal_var_display_45_epoch : AVal) (__xal_var_conn_45_gen : AVal) (__xal_var_sec_45_gen : AVal) (__xal_var_cid : AVal) (__xal_var_sdu_45_seq : AVal) (__xal_var_att_45_req_45_gen : AVal) (__xal_var_reg_45_gen : AVal) (__xal_var_pdn_45_gen : AVal) (__xal_var_ifc_45_epoch : AVal) (__xal_var_payload : AVal) : AVal := (aGuard (aIn61 __xal_var_boot_45_id) (aGuard (aIn61 __xal_var_radio_45_id) (aGuard (aIn61 __xal_var_att_45_gen) (aGuard (aIn61 __xal_var_rf_45_ep) (aGuard (aIn61 __xal_var_permit_45_gen) (aGuard (aIn61 __xal_var_scan_45_txn_45_id) (aGuard (aIn61 __xal_var_sess_45_id) (aGuard (aIn61 __xal_var_sess_45_epoch) (aGuard (aIn61 __xal_var_display_45_epoch) (aGuard (aIn61 __xal_var_conn_45_gen) (aGuard (aIn61 __xal_var_sec_45_gen) (aGuard (aIn61 __xal_var_cid) (aGuard (aIn61 __xal_var_sdu_45_seq) (aGuard (aIn61 __xal_var_att_45_req_45_gen) (aGuard (aIn61 __xal_var_reg_45_gen) (aGuard (aIn61 __xal_var_pdn_45_gen) (aGuard (aIn61 __xal_var_ifc_45_epoch) (aGuardTy (aIsStr __xal_var_payload) __xal_var_payload (AVal.vec [AVal.sym "__struct_os.net_wl_abi/wlrxcompletion", __xal_var_boot_45_id, __xal_var_radio_45_id, __xal_var_att_45_gen, __xal_var_rf_45_ep, __xal_var_permit_45_gen, __xal_var_scan_45_txn_45_id, __xal_var_sess_45_id, __xal_var_sess_45_epoch, __xal_var_display_45_epoch, __xal_var_conn_45_gen, __xal_var_sec_45_gen, __xal_var_cid, __xal_var_sdu_45_seq, __xal_var_att_45_req_45_gen, __xal_var_reg_45_gen, __xal_var_pdn_45_gen, __xal_var_ifc_45_epoch, __xal_var_payload])))))))))))))))))))
@[simp] def os_net_wl_abi_wlrxcompletion_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/wlrxcompletion", _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_wlrxcompletion_boot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_boot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_radio_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_radio_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_att_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_att_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_rf_ep (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_rf_ep (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_permit_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_permit_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_scan_txn_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_scan_txn_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_sess_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_sess_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_sess_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_sess_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_display_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_display_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_conn_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_conn_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_sec_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_sec_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_cid (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 12)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_cid (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 12) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_sdu_seq (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 13) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 13)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_sdu_seq (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 13) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_att_req_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 14) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 14)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_att_req_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 14) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_reg_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 15) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 15)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_reg_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 15) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_pdn_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 16) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 16)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_pdn_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 16) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_ifc_epoch (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 17) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aRet61 (aVecRef v (AVal.int 17)))
@[simp] def os_net_wl_abi_wlrxcompletion_with_ifc_epoch (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 17) nv))
@[simp] def os_net_wl_abi_wlrxcompletion_payload (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 18) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (let __xal_ret := (aVecRef v (AVal.int 18)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_wlrxcompletion_with_payload (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wlrxcompletion" 18) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 18) nv))

structure OsNetWlAbiKeyslotid where
  slot_id : Int
  gen : Int
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_keyslotid (__xal_var_slot_45_id : AVal) (__xal_var_gen : AVal) : AVal := (aGuard (aIn64 __xal_var_slot_45_id) (aGuard (aIn64 __xal_var_gen) (AVal.rawStruct 0 "__struct_os.net_wl_abi/keyslotid" [__xal_var_slot_45_id, __xal_var_gen])))
@[simp] def os_net_wl_abi_keyslotid_p : AVal -> AVal
  | AVal.rawStruct 0 "__struct_os.net_wl_abi/keyslotid" [_, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_keyslotid_slot_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.net_wl_abi/keyslotid" 2) v) v (aVecRef v (AVal.int 1))
@[simp] def os_net_wl_abi_keyslotid_with_slot_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.net_wl_abi/keyslotid" 2) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_keyslotid_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsRawStruct 0 "__struct_os.net_wl_abi/keyslotid" 2) v) v (aVecRef v (AVal.int 2))
@[simp] def os_net_wl_abi_keyslotid_with_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsRawStruct 0 "__struct_os.net_wl_abi/keyslotid" 2) v) v (aGuard (aIn64 nv) (aVecSet v (AVal.int 2) nv))

inductive OsNetWlAbiWlcryptoop where
  | os_net_wl_abi_wlopp256ecdh (priv : OsNetWlAbiKeyslotid) (peer_pub : List UInt8) (dst : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopsaeh2ept (pass : OsNetWlAbiKeyslotid) (ssid : List UInt8) (identifier : List UInt8) (dst : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopaes128cmac (key : OsNetWlAbiKeyslotid) (msg : List UInt8) (tag_len : Int) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopaes128ccmseal (key : OsNetWlAbiKeyslotid) (nonce : List UInt8) (aad : List UInt8) (pt : List UInt8) (tag_len : Int) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopaes128ccmopen (key : OsNetWlAbiKeyslotid) (nonce : List UInt8) (aad : List UInt8) (ct : List UInt8) (tag_len : Int) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopaes128kwunwrap (kek : OsNetWlAbiKeyslotid) (wrapped : List UInt8) (dst : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlophmacsha256 (key : OsNetWlAbiKeyslotid) (msg : List UInt8) (dst : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlophkdfextract (salt : List UInt8) (ikm : OsNetWlAbiKeyslotid) (dst : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlophkdfexpand (prk : OsNetWlAbiKeyslotid) (info : List UInt8) (out_len : Int) (dst : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopkdfsha256_512 (keyseed : OsNetWlAbiKeyslotid) (label : List UInt8) (ctx : List UInt8) (dst_kck : OsNetWlAbiKeyslotid) (dst_pmk : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopkdfsha256_384 (pmk : OsNetWlAbiKeyslotid) (label : List UInt8) (ctx : List UInt8) (dst_kck : OsNetWlAbiKeyslotid) (dst_kek : OsNetWlAbiKeyslotid) (dst_tk : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopaes128block (key : OsNetWlAbiKeyslotid) (block16 : List UInt8) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopkeyfingerprint (key : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  | os_net_wl_abi_wlopwipeslot (slot : OsNetWlAbiKeyslotid) : OsNetWlAbiWlcryptoop
  deriving Repr, DecidableEq

structure OsNetWlAbiWloutcome where
  res : OsNetAbiNetresult
  code : List UInt8
  radio_id : Int
  bytes : Int
  quarantined : Bool
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_wloutcome (__xal_var_res : AVal) (__xal_var_code : AVal) (__xal_var_radio_45_id : AVal) (__xal_var_bytes : AVal) (__xal_var_quarantined : AVal) : AVal := (aGuardTy ((fun __xal_v => aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netok" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netpending" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrcall" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrclean" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrreset" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrindeterminate" __xal_v) __xal_var_res) __xal_var_res (aGuardTy (aIsStr __xal_var_code) __xal_var_code (aGuard (aIn61 __xal_var_radio_45_id) (aGuard (aIn61 __xal_var_bytes) (AVal.vec [AVal.sym "__struct_os.net_wl_abi/wloutcome", __xal_var_res, __xal_var_code, __xal_var_radio_45_id, __xal_var_bytes, __xal_var_quarantined])))))
@[simp] def os_net_wl_abi_wloutcome_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/wloutcome", _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_wloutcome_res (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (let __xal_ret := (aVecRef v (AVal.int 1)); (aGuardTy ((fun __xal_v => aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netok" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netpending" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrcall" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrclean" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrreset" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrindeterminate" __xal_v) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_wloutcome_with_res (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aGuardTy ((fun __xal_v => aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netok" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/netpending" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrcall" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrclean" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrreset" __xal_v || aIsDataTag "__data_20:os.net_abi/netresult:os.net_abi/neterrindeterminate" __xal_v) nv) nv (aVecSet v (AVal.int 1) nv))
@[simp] def os_net_wl_abi_wloutcome_code (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (let __xal_ret := (aVecRef v (AVal.int 2)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_wloutcome_with_code (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_wloutcome_radio_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_net_wl_abi_wloutcome_with_radio_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_wloutcome_bytes (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_net_wl_abi_wloutcome_with_bytes (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_net_wl_abi_wloutcome_quarantined (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aVecRef v (AVal.int 5))
@[simp] def os_net_wl_abi_wloutcome_with_quarantined (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/wloutcome" 5) v) v (aVecSet v (AVal.int 5) nv)

structure OsNetWlAbiPermittableentry where
  active : Bool
  permit_gen : Int
  page : AVal
  ticket : AVal
  deriving Repr, DecidableEq

@[simp] def os_net_wl_abi_make_permittableentry (__xal_var_active : AVal) (__xal_var_permit_45_gen : AVal) (__xal_var_page : AVal) (__xal_var_ticket : AVal) : AVal := (aGuard (aIn61 __xal_var_permit_45_gen) (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) __xal_var_page) __xal_var_page (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) __xal_var_ticket) __xal_var_ticket (AVal.vec [AVal.sym "__struct_os.net_wl_abi/permittableentry", __xal_var_active, __xal_var_permit_45_gen, __xal_var_page, __xal_var_ticket]))))
@[simp] def os_net_wl_abi_permittableentry_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.net_wl_abi/permittableentry", _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_net_wl_abi_permittableentry_active (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (aVecRef v (AVal.int 1))
@[simp] def os_net_wl_abi_permittableentry_with_active (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (aVecSet v (AVal.int 1) nv)
@[simp] def os_net_wl_abi_permittableentry_permit_gen (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_net_wl_abi_permittableentry_with_permit_gen (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_net_wl_abi_permittableentry_page (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (let __xal_ret := (aVecRef v (AVal.int 3)); (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_permittableentry_with_page (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanpermitpage" 10) nv) nv (aVecSet v (AVal.int 3) nv))
@[simp] def os_net_wl_abi_permittableentry_ticket (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (let __xal_ret := (aVecRef v (AVal.int 4)); (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) __xal_ret) __xal_ret __xal_ret))
@[simp] def os_net_wl_abi_permittableentry_with_ticket (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.net_wl_abi/permittableentry" 4) v) v (aGuardTy (aIsOpt (aIsBoxedStruct "__struct_os.net_wl_abi/scanticket" 12) nv) nv (aVecSet v (AVal.int 4) nv))

structure OsVaultUiAbiVaultentrysummary where
  entry_id : Int
  policy_ver : Int
  group_id : Int
  category : Int
  cred_kind : Int
  label : List UInt8
  username : List UInt8
  target : List UInt8
  path : List UInt8
  delegable : Bool
  health_flags : Int
  updated_ms : Int
  active_leases : Int
  deriving Repr, DecidableEq

@[simp] def os_vault_ui_abi_make_vaultentrysummary (__xal_var_entry_45_id : AVal) (__xal_var_policy_45_ver : AVal) (__xal_var_group_45_id : AVal) (__xal_var_category : AVal) (__xal_var_cred_45_kind : AVal) (__xal_var_label : AVal) (__xal_var_username : AVal) (__xal_var_target : AVal) (__xal_var_path : AVal) (__xal_var_delegable : AVal) (__xal_var_health_45_flags : AVal) (__xal_var_updated_45_ms : AVal) (__xal_var_active_45_leases : AVal) : AVal := (aGuard (aIn61 __xal_var_entry_45_id) (aGuard (aIn61 __xal_var_policy_45_ver) (aGuard (aIn61 __xal_var_group_45_id) (aGuard (aIn61 __xal_var_category) (aGuard (aIn61 __xal_var_cred_45_kind) (aGuardTy (aIsStr __xal_var_label) __xal_var_label (aGuardTy (aIsStr __xal_var_username) __xal_var_username (aGuardTy (aIsStr __xal_var_target) __xal_var_target (aGuardTy (aIsStr __xal_var_path) __xal_var_path (aGuard (aIn61 __xal_var_health_45_flags) (aGuard (aIn61 __xal_var_updated_45_ms) (aGuard (aIn61 __xal_var_active_45_leases) (AVal.vec [AVal.sym "__struct_os.vault_ui_abi/vaultentrysummary", __xal_var_entry_45_id, __xal_var_policy_45_ver, __xal_var_group_45_id, __xal_var_category, __xal_var_cred_45_kind, __xal_var_label, __xal_var_username, __xal_var_target, __xal_var_path, __xal_var_delegable, __xal_var_health_45_flags, __xal_var_updated_45_ms, __xal_var_active_45_leases])))))))))))))
@[simp] def os_vault_ui_abi_vaultentrysummary_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.vault_ui_abi/vaultentrysummary", _, _, _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_vault_ui_abi_vaultentrysummary_entry_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_entry_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_policy_ver (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_policy_ver (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_group_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_group_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_category (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_category (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_cred_kind (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_cred_kind (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_label (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (let __xal_ret := (aVecRef v (AVal.int 6)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_label (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 6) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_username (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (let __xal_ret := (aVecRef v (AVal.int 7)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_username (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 7) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_target (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (let __xal_ret := (aVecRef v (AVal.int 8)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_target (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 8) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_path (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (let __xal_ret := (aVecRef v (AVal.int 9)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_path (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 9) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_delegable (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aVecRef v (AVal.int 10))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_delegable (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aVecSet v (AVal.int 10) nv)
@[simp] def os_vault_ui_abi_vaultentrysummary_health_flags (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 11)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_health_flags (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 11) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_updated_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 12) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 12)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_updated_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 12) nv))
@[simp] def os_vault_ui_abi_vaultentrysummary_active_leases (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 13) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aRet61 (aVecRef v (AVal.int 13)))
@[simp] def os_vault_ui_abi_vaultentrysummary_with_active_leases (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultentrysummary" 13) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 13) nv))

structure OsVaultUiAbiVaultleasesummary where
  lease_id : Int
  agent_dom : Int
  agent_name : List UInt8
  entry_id : Int
  label : List UInt8
  target : List UInt8
  auth_mode : Int
  used_cnt : Int
  max_uses : Int
  expires_ms : Int
  active : Bool
  deriving Repr, DecidableEq

@[simp] def os_vault_ui_abi_make_vaultleasesummary (__xal_var_lease_45_id : AVal) (__xal_var_agent_45_dom : AVal) (__xal_var_agent_45_name : AVal) (__xal_var_entry_45_id : AVal) (__xal_var_label : AVal) (__xal_var_target : AVal) (__xal_var_auth_45_mode : AVal) (__xal_var_used_45_cnt : AVal) (__xal_var_max_45_uses : AVal) (__xal_var_expires_45_ms : AVal) (__xal_var_active : AVal) : AVal := (aGuard (aIn61 __xal_var_lease_45_id) (aGuard (aIn61 __xal_var_agent_45_dom) (aGuardTy (aIsStr __xal_var_agent_45_name) __xal_var_agent_45_name (aGuard (aIn61 __xal_var_entry_45_id) (aGuardTy (aIsStr __xal_var_label) __xal_var_label (aGuardTy (aIsStr __xal_var_target) __xal_var_target (aGuard (aIn61 __xal_var_auth_45_mode) (aGuard (aIn61 __xal_var_used_45_cnt) (aGuard (aIn61 __xal_var_max_45_uses) (aGuard (aIn61 __xal_var_expires_45_ms) (AVal.vec [AVal.sym "__struct_os.vault_ui_abi/vaultleasesummary", __xal_var_lease_45_id, __xal_var_agent_45_dom, __xal_var_agent_45_name, __xal_var_entry_45_id, __xal_var_label, __xal_var_target, __xal_var_auth_45_mode, __xal_var_used_45_cnt, __xal_var_max_45_uses, __xal_var_expires_45_ms, __xal_var_active])))))))))))
@[simp] def os_vault_ui_abi_vaultleasesummary_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.vault_ui_abi/vaultleasesummary", _, _, _, _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_vault_ui_abi_vaultleasesummary_lease_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_lease_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_agent_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_agent_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_agent_name (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (let __xal_ret := (aVecRef v (AVal.int 3)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_agent_name (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 3) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_entry_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_entry_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_label (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (let __xal_ret := (aVecRef v (AVal.int 5)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_label (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 5) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_target (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (let __xal_ret := (aVecRef v (AVal.int 6)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_target (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 6) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_auth_mode (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aRet61 (aVecRef v (AVal.int 7)))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_auth_mode (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 7) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_used_cnt (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aRet61 (aVecRef v (AVal.int 8)))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_used_cnt (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 8) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_max_uses (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 9) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aRet61 (aVecRef v (AVal.int 9)))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_max_uses (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 9) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_expires_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 10) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aRet61 (aVecRef v (AVal.int 10)))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_expires_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 10) nv))
@[simp] def os_vault_ui_abi_vaultleasesummary_active (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 11) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aVecRef v (AVal.int 11))
@[simp] def os_vault_ui_abi_vaultleasesummary_with_active (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultleasesummary" 11) v) v (aVecSet v (AVal.int 11) nv)

structure OsVaultUiAbiVaultauditsummary where
  seq : Int
  now_ms : Int
  event_kind : Int
  agent_dom : Int
  entry_id : Int
  lease_id : Int
  target_display : List UInt8
  outcome_tag : List UInt8
  deriving Repr, DecidableEq

@[simp] def os_vault_ui_abi_make_vaultauditsummary (__xal_var_seq : AVal) (__xal_var_now_45_ms : AVal) (__xal_var_event_45_kind : AVal) (__xal_var_agent_45_dom : AVal) (__xal_var_entry_45_id : AVal) (__xal_var_lease_45_id : AVal) (__xal_var_target_45_display : AVal) (__xal_var_outcome_45_tag : AVal) : AVal := (aGuard (aIn61 __xal_var_seq) (aGuard (aIn61 __xal_var_now_45_ms) (aGuard (aIn61 __xal_var_event_45_kind) (aGuard (aIn61 __xal_var_agent_45_dom) (aGuard (aIn61 __xal_var_entry_45_id) (aGuard (aIn61 __xal_var_lease_45_id) (aGuardTy (aIsStr __xal_var_target_45_display) __xal_var_target_45_display (aGuardTy (aIsStr __xal_var_outcome_45_tag) __xal_var_outcome_45_tag (AVal.vec [AVal.sym "__struct_os.vault_ui_abi/vaultauditsummary", __xal_var_seq, __xal_var_now_45_ms, __xal_var_event_45_kind, __xal_var_agent_45_dom, __xal_var_entry_45_id, __xal_var_lease_45_id, __xal_var_target_45_display, __xal_var_outcome_45_tag])))))))))
@[simp] def os_vault_ui_abi_vaultauditsummary_p : AVal -> AVal
  | AVal.vec [AVal.sym "__struct_os.vault_ui_abi/vaultauditsummary", _, _, _, _, _, _, _, _] => aTrue
  | _ => AVal.nil
@[simp] def os_vault_ui_abi_vaultauditsummary_seq (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 1) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aRet61 (aVecRef v (AVal.int 1)))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_seq (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 1) nv))
@[simp] def os_vault_ui_abi_vaultauditsummary_now_ms (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 2) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aRet61 (aVecRef v (AVal.int 2)))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_now_ms (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 2) nv))
@[simp] def os_vault_ui_abi_vaultauditsummary_event_kind (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 3) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aRet61 (aVecRef v (AVal.int 3)))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_event_kind (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 3) nv))
@[simp] def os_vault_ui_abi_vaultauditsummary_agent_dom (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 4) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aRet61 (aVecRef v (AVal.int 4)))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_agent_dom (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 4) nv))
@[simp] def os_vault_ui_abi_vaultauditsummary_entry_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 5) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aRet61 (aVecRef v (AVal.int 5)))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_entry_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 5) nv))
@[simp] def os_vault_ui_abi_vaultauditsummary_lease_id (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 6) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aRet61 (aVecRef v (AVal.int 6)))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_lease_id (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuard (aIn61 nv) (aVecSet v (AVal.int 6) nv))
@[simp] def os_vault_ui_abi_vaultauditsummary_target_display (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 7) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (let __xal_ret := (aVecRef v (AVal.int 7)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_target_display (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 7) nv))
@[simp] def os_vault_ui_abi_vaultauditsummary_outcome_tag (v : AVal) : AVal := match v with | AVal.err _ => aVecRef v (AVal.int 8) | _ => aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (let __xal_ret := (aVecRef v (AVal.int 8)); (aGuardTy (aIsStr __xal_ret) __xal_ret __xal_ret))
@[simp] def os_vault_ui_abi_vaultauditsummary_with_outcome_tag (v : AVal) (nv : AVal) : AVal := aGuardTy ((aIsBoxedStruct "__struct_os.vault_ui_abi/vaultauditsummary" 8) v) v (aGuardTy (aIsStr nv) nv (aVecSet v (AVal.int 8) nv))

/-- Alien type: (x : Int) -> Bool -/
def os_vault_access_os_vlt_valid_id_p (__xal_var_x : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_x) (if aTruth (aFxGe __xal_var_x (AVal.int 1)) then (aFxLe __xal_var_x (AVal.int 4503599627370495)) else AVal.nil))

@[simp] def os_vault_access_os_vlt_valid_id_p_typed (__xal_var_x : Int) : Bool :=
  ((decide ((aFxWrap __xal_var_x) >= (aFxWrap 1))) && (decide ((aFxWrap __xal_var_x) <= (aFxWrap 4503599627370495))))

/-- Alien type: (boot : Int) -> (live_boot : Int) -> (desktop_state : Int) -> (vault_state : Int) -> (lock_ep : Int) -> (live_lock_ep : Int) -> (qstate : Int) -> (framed_ro : Int) -> Bool -/
def os_vault_access_os_vlt_state_unlocked_ok (__xal_var_boot : AVal) (__xal_var_live_45_boot : AVal) (__xal_var_desktop_45_state : AVal) (__xal_var_vault_45_state : AVal) (__xal_var_lock_45_ep : AVal) (__xal_var_live_45_lock_45_ep : AVal) (__xal_var_qstate : AVal) (__xal_var_framed_45_ro : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_boot) (aGuard (aIn61 __xal_var_live_45_boot) (aGuard (aIn61 __xal_var_desktop_45_state) (aGuard (aIn61 __xal_var_vault_45_state) (aGuard (aIn61 __xal_var_lock_45_ep) (aGuard (aIn61 __xal_var_live_45_lock_45_ep) (aGuard (aIn61 __xal_var_qstate) (aGuard (aIn61 __xal_var_framed_45_ro) (if aTruth (os_vault_access_os_vlt_valid_id_p __xal_var_boot) then (if aTruth (aFxEq __xal_var_boot __xal_var_live_45_boot) then (if aTruth (aFxEq __xal_var_desktop_45_state (AVal.int 1)) then (if aTruth (aFxEq __xal_var_vault_45_state (AVal.int 1)) then (if aTruth (os_vault_access_os_vlt_valid_id_p __xal_var_lock_45_ep) then (if aTruth (aFxEq __xal_var_lock_45_ep __xal_var_live_45_lock_45_ep) then (if aTruth (aFxEq __xal_var_qstate (AVal.int 0)) then (aFxEq __xal_var_framed_45_ro (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))

def os_vault_access_os_vlt_state_unlocked_ok_typed (__xal_var_boot : Int) (__xal_var_live_45_boot : Int) (__xal_var_desktop_45_state : Int) (__xal_var_vault_45_state : Int) (__xal_var_lock_45_ep : Int) (__xal_var_live_45_lock_45_ep : Int) (__xal_var_qstate : Int) (__xal_var_framed_45_ro : Int) : Bool :=
  (if _h : (os_vault_access_os_vlt_valid_id_p_typed __xal_var_boot) then (if _h : (aFxWrap __xal_var_boot) = (aFxWrap __xal_var_live_45_boot) then (if _h : (aFxWrap __xal_var_desktop_45_state) = (aFxWrap 1) then (if _h : (aFxWrap __xal_var_vault_45_state) = (aFxWrap 1) then (if _h : (os_vault_access_os_vlt_valid_id_p_typed __xal_var_lock_45_ep) then (if _h : (aFxWrap __xal_var_lock_45_ep) = (aFxWrap __xal_var_live_45_lock_45_ep) then (if _h : (aFxWrap __xal_var_qstate) = (aFxWrap 0) then (decide ((aFxWrap __xal_var_framed_45_ro) = (aFxWrap 0))) else false) else false) else false) else false) else false) else false) else false)

/-- Alien type: Int -/
def os_whole_access_wc_held_wl_radio : AVal :=
  (aRet61 (AVal.int 262144))

def os_whole_access_wc_held_wl_radio_int : Int :=
  262144

@[simp] def os_whole_access_wc_held_wl_radio_typed : Int :=
  262144

/-- Alien type: Int -/
def os_whole_access_wc_held_wl_ble_att : AVal :=
  (aRet61 (AVal.int 1048576))

def os_whole_access_wc_held_wl_ble_att_int : Int :=
  1048576

@[simp] def os_whole_access_wc_held_wl_ble_att_typed : Int :=
  1048576

/-- Alien type: (held_v3 : Int) -> Bool -/
def os_whole_access_os_wc_held_v3_valid_p (__xal_var_held_45_v3 : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_held_45_v3) (if aTruth (aFxGe __xal_var_held_45_v3 (AVal.int 0)) then (aFxLe __xal_var_held_45_v3 (AVal.int 268435455)) else AVal.nil))

@[simp] def os_whole_access_os_wc_held_v3_valid_p_typed (__xal_var_held_45_v3 : Int) : Bool :=
  ((decide ((aFxWrap __xal_var_held_45_v3) >= (aFxWrap 0))) && (decide ((aFxWrap __xal_var_held_45_v3) <= (aFxWrap 268435455))))

/-- Alien type: Int -/
def os_net_wl_abi_dom_wwand : AVal :=
  (aRet61 (AVal.int 39))

def os_net_wl_abi_dom_wwand_int : Int :=
  39

@[simp] def os_net_wl_abi_dom_wwand_typed : Int :=
  39

/-- Alien type: Int -/
def os_net_wl_abi_dom_wland : AVal :=
  (aRet61 (AVal.int 43))

def os_net_wl_abi_dom_wland_int : Int :=
  43

@[simp] def os_net_wl_abi_dom_wland_typed : Int :=
  43

/-- Alien type: Int -/
def os_net_wl_abi_dom_bled : AVal :=
  (aRet61 (AVal.int 45))

def os_net_wl_abi_dom_bled_int : Int :=
  45

@[simp] def os_net_wl_abi_dom_bled_typed : Int :=
  45

/-- Alien type: (max_conns : Int) -> (slot_idx : Int) -> (hci_handle : Int) -> (h0 : Int) -> (h1 : Int) -> (h2 : Int) -> (h3 : Int) -> (qual_no_early_realloc : Int) -> (quarantined_hit : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_ble_slot_ok (__xal_var_max_45_conns : AVal) (__xal_var_slot_45_idx : AVal) (__xal_var_hci_45_handle : AVal) (__xal_var_h0 : AVal) (__xal_var_h1 : AVal) (__xal_var_h2 : AVal) (__xal_var_h3 : AVal) (__xal_var_qual_45_no_45_early_45_realloc : AVal) (__xal_var_quarantined_45_hit : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_max_45_conns) (aGuard (aIn61 __xal_var_slot_45_idx) (aGuard (aIn61 __xal_var_hci_45_handle) (aGuard (aIn61 __xal_var_h0) (aGuard (aIn61 __xal_var_h1) (aGuard (aIn61 __xal_var_h2) (aGuard (aIn61 __xal_var_h3) (aGuard (aIn61 __xal_var_qual_45_no_45_early_45_realloc) (aGuard (aIn61 __xal_var_quarantined_45_hit) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (aFxGe __xal_var_max_45_conns (AVal.int 1)) then (if aTruth (aFxLe __xal_var_max_45_conns (AVal.int 4)) then (if aTruth (aFxGe __xal_var_slot_45_idx (AVal.int 0)) then (if aTruth (aFxLt __xal_var_slot_45_idx __xal_var_max_45_conns) then (if aTruth (aFxGe __xal_var_hci_45_handle (AVal.int 0)) then (if aTruth (aFxLe __xal_var_hci_45_handle (AVal.int 3839)) then (if aTruth (let __xal_or := (aFxEq __xal_var_max_45_conns (AVal.int 1)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_qual_45_no_45_early_45_realloc (AVal.int 1))) then (if aTruth (let __xal_or := (aFxEq __xal_var_slot_45_idx (AVal.int 0)); if aTruth __xal_or then __xal_or else (aNot (aFxEq __xal_var_h0 __xal_var_hci_45_handle))) then (if aTruth (let __xal_or := (aFxEq __xal_var_slot_45_idx (AVal.int 1)); if aTruth __xal_or then __xal_or else (aNot (aFxEq __xal_var_h1 __xal_var_hci_45_handle))) then (if aTruth (let __xal_or := (aFxEq __xal_var_slot_45_idx (AVal.int 2)); if aTruth __xal_or then __xal_or else (aNot (aFxEq __xal_var_h2 __xal_var_hci_45_handle))) then (if aTruth (let __xal_or := (aFxEq __xal_var_slot_45_idx (AVal.int 3)); if aTruth __xal_or then __xal_or else (aNot (aFxEq __xal_var_h3 __xal_var_hci_45_handle))) then (if aTruth (aFxEq __xal_var_quarantined_45_hit (AVal.int 0)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (aFxEq __xal_var_quarantined (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))))))))))

def os_net_wl_v4_access_os_wl_v4_ble_slot_ok_typed (__xal_var_max_45_conns : Int) (__xal_var_slot_45_idx : Int) (__xal_var_hci_45_handle : Int) (__xal_var_h0 : Int) (__xal_var_h1 : Int) (__xal_var_h2 : Int) (__xal_var_h3 : Int) (__xal_var_qual_45_no_45_early_45_realloc : Int) (__xal_var_quarantined_45_hit : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  ((((((((((((((decide ((aFxWrap __xal_var_max_45_conns) >= (aFxWrap 1))) && (decide ((aFxWrap __xal_var_max_45_conns) <= (aFxWrap 4)))) && (decide ((aFxWrap __xal_var_slot_45_idx) >= (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_slot_45_idx) < (aFxWrap __xal_var_max_45_conns)))) && (decide ((aFxWrap __xal_var_hci_45_handle) >= (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_hci_45_handle) <= (aFxWrap 3839)))) && ((decide ((aFxWrap __xal_var_max_45_conns) = (aFxWrap 1))) || (decide ((aFxWrap __xal_var_qual_45_no_45_early_45_realloc) = (aFxWrap 1))))) && ((decide ((aFxWrap __xal_var_slot_45_idx) = (aFxWrap 0))) || (!(decide ((aFxWrap __xal_var_h0) = (aFxWrap __xal_var_hci_45_handle)))))) && ((decide ((aFxWrap __xal_var_slot_45_idx) = (aFxWrap 1))) || (!(decide ((aFxWrap __xal_var_h1) = (aFxWrap __xal_var_hci_45_handle)))))) && ((decide ((aFxWrap __xal_var_slot_45_idx) = (aFxWrap 2))) || (!(decide ((aFxWrap __xal_var_h2) = (aFxWrap __xal_var_hci_45_handle)))))) && ((decide ((aFxWrap __xal_var_slot_45_idx) = (aFxWrap 3))) || (!(decide ((aFxWrap __xal_var_h3) = (aFxWrap __xal_var_hci_45_handle)))))) && (decide ((aFxWrap __xal_var_quarantined_45_hit) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_rfkill) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_quarantined) = (aFxWrap 0))))

/-- Alien type: (bond_active : Int) -> (bond_epoch_eq : Int) -> (peer_id_eq : Int) -> (grant_eq : Int) -> (key_slot_bound : Int) -> (key_bytes : Int) -> (hci_key_bytes : Int) -> (sc_origin : Int) -> (mitm_origin : Int) -> (vault_unlocked : Int) -> (entropy_ok : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_ble_bond_resume_ok (__xal_var_bond_45_active : AVal) (__xal_var_bond_45_epoch_45_eq : AVal) (__xal_var_peer_45_id_45_eq : AVal) (__xal_var_grant_45_eq : AVal) (__xal_var_key_45_slot_45_bound : AVal) (__xal_var_key_45_bytes : AVal) (__xal_var_hci_45_key_45_bytes : AVal) (__xal_var_sc_45_origin : AVal) (__xal_var_mitm_45_origin : AVal) (__xal_var_vault_45_unlocked : AVal) (__xal_var_entropy_45_ok : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_bond_45_active) (aGuard (aIn61 __xal_var_bond_45_epoch_45_eq) (aGuard (aIn61 __xal_var_peer_45_id_45_eq) (aGuard (aIn61 __xal_var_grant_45_eq) (aGuard (aIn61 __xal_var_key_45_slot_45_bound) (aGuard (aIn61 __xal_var_key_45_bytes) (aGuard (aIn61 __xal_var_hci_45_key_45_bytes) (aGuard (aIn61 __xal_var_sc_45_origin) (aGuard (aIn61 __xal_var_mitm_45_origin) (aGuard (aIn61 __xal_var_vault_45_unlocked) (aGuard (aIn61 __xal_var_entropy_45_ok) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (aFxEq __xal_var_bond_45_active (AVal.int 1)) then (if aTruth (aFxEq __xal_var_bond_45_epoch_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_peer_45_id_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_grant_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_key_45_slot_45_bound (AVal.int 1)) then (if aTruth (aFxEq __xal_var_key_45_bytes (AVal.int 16)) then (if aTruth (aFxEq __xal_var_hci_45_key_45_bytes (AVal.int 16)) then (if aTruth (aFxEq __xal_var_sc_45_origin (AVal.int 1)) then (if aTruth (aFxEq __xal_var_mitm_45_origin (AVal.int 1)) then (if aTruth (aFxEq __xal_var_vault_45_unlocked (AVal.int 1)) then (if aTruth (aFxEq __xal_var_entropy_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (aFxEq __xal_var_quarantined (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))))))))))))

def os_net_wl_v4_access_os_wl_v4_ble_bond_resume_ok_typed (__xal_var_bond_45_active : Int) (__xal_var_bond_45_epoch_45_eq : Int) (__xal_var_peer_45_id_45_eq : Int) (__xal_var_grant_45_eq : Int) (__xal_var_key_45_slot_45_bound : Int) (__xal_var_key_45_bytes : Int) (__xal_var_hci_45_key_45_bytes : Int) (__xal_var_sc_45_origin : Int) (__xal_var_mitm_45_origin : Int) (__xal_var_vault_45_unlocked : Int) (__xal_var_entropy_45_ok : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  (((((((((((((decide ((aFxWrap __xal_var_bond_45_active) = (aFxWrap 1))) && (decide ((aFxWrap __xal_var_bond_45_epoch_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_peer_45_id_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_grant_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_key_45_slot_45_bound) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_key_45_bytes) = (aFxWrap 16)))) && (decide ((aFxWrap __xal_var_hci_45_key_45_bytes) = (aFxWrap 16)))) && (decide ((aFxWrap __xal_var_sc_45_origin) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_mitm_45_origin) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_vault_45_unlocked) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_entropy_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_rfkill) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_quarantined) = (aFxWrap 0))))

/-- Alien type: (prev_akm : Int) -> (roam_akm : Int) -> (pw_cipher : Int) -> (grp_cipher : Int) -> (bip_cipher : Int) -> (mfpr : Int) -> (mfpc : Int) -> (mdid : Int) -> (mdid_eq : Int) -> (r0kh_id_nonzero : Int) -> (r0kh_id_eq : Int) -> (r1kh_id_nonzero : Int) -> (target_bssid_eq : Int) -> (rsne_match : Int) -> (ft_mic_ok : Int) -> (fresh_snonce : Int) -> (fresh_anonce : Int) -> (snonce_ne_anonce : Int) -> (pmk_r1_slot_bound : Int) -> (target_gtk_kde_ok : Int) -> (target_igtk_kde_ok : Int) -> (qual_no_fw_roam : Int) -> (qual_ft_tx_flush : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_ft_roam_ok (__xal_var_prev_45_akm : AVal) (__xal_var_roam_45_akm : AVal) (__xal_var_pw_45_cipher : AVal) (__xal_var_grp_45_cipher : AVal) (__xal_var_bip_45_cipher : AVal) (__xal_var_mfpr : AVal) (__xal_var_mfpc : AVal) (__xal_var_mdid : AVal) (__xal_var_mdid_45_eq : AVal) (__xal_var_r0kh_45_id_45_nonzero : AVal) (__xal_var_r0kh_45_id_45_eq : AVal) (__xal_var_r1kh_45_id_45_nonzero : AVal) (__xal_var_target_45_bssid_45_eq : AVal) (__xal_var_rsne_45_match : AVal) (__xal_var_ft_45_mic_45_ok : AVal) (__xal_var_fresh_45_snonce : AVal) (__xal_var_fresh_45_anonce : AVal) (__xal_var_snonce_45_ne_45_anonce : AVal) (__xal_var_pmk_45_r1_45_slot_45_bound : AVal) (__xal_var_target_45_gtk_45_kde_45_ok : AVal) (__xal_var_target_45_igtk_45_kde_45_ok : AVal) (__xal_var_qual_45_no_45_fw_45_roam : AVal) (__xal_var_qual_45_ft_45_tx_45_flush : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_prev_45_akm) (aGuard (aIn61 __xal_var_roam_45_akm) (aGuard (aIn61 __xal_var_pw_45_cipher) (aGuard (aIn61 __xal_var_grp_45_cipher) (aGuard (aIn61 __xal_var_bip_45_cipher) (aGuard (aIn61 __xal_var_mfpr) (aGuard (aIn61 __xal_var_mfpc) (aGuard (aIn61 __xal_var_mdid) (aGuard (aIn61 __xal_var_mdid_45_eq) (aGuard (aIn61 __xal_var_r0kh_45_id_45_nonzero) (aGuard (aIn61 __xal_var_r0kh_45_id_45_eq) (aGuard (aIn61 __xal_var_r1kh_45_id_45_nonzero) (aGuard (aIn61 __xal_var_target_45_bssid_45_eq) (aGuard (aIn61 __xal_var_rsne_45_match) (aGuard (aIn61 __xal_var_ft_45_mic_45_ok) (aGuard (aIn61 __xal_var_fresh_45_snonce) (aGuard (aIn61 __xal_var_fresh_45_anonce) (aGuard (aIn61 __xal_var_snonce_45_ne_45_anonce) (aGuard (aIn61 __xal_var_pmk_45_r1_45_slot_45_bound) (aGuard (aIn61 __xal_var_target_45_gtk_45_kde_45_ok) (aGuard (aIn61 __xal_var_target_45_igtk_45_kde_45_ok) (aGuard (aIn61 __xal_var_qual_45_no_45_fw_45_roam) (aGuard (aIn61 __xal_var_qual_45_ft_45_tx_45_flush) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (aFxEq __xal_var_prev_45_akm (AVal.int 9)) then (if aTruth (aFxEq __xal_var_roam_45_akm (AVal.int 9)) then (if aTruth (aFxEq __xal_var_pw_45_cipher (AVal.int 4)) then (if aTruth (aFxEq __xal_var_grp_45_cipher (AVal.int 4)) then (if aTruth (aFxEq __xal_var_bip_45_cipher (AVal.int 6)) then (if aTruth (aFxEq __xal_var_mfpr (AVal.int 1)) then (if aTruth (aFxEq __xal_var_mfpc (AVal.int 1)) then (if aTruth (aFxGe __xal_var_mdid (AVal.int 1)) then (if aTruth (aFxLe __xal_var_mdid (AVal.int 65535)) then (if aTruth (aFxEq __xal_var_mdid_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_r0kh_45_id_45_nonzero (AVal.int 1)) then (if aTruth (aFxEq __xal_var_r0kh_45_id_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_r1kh_45_id_45_nonzero (AVal.int 1)) then (if aTruth (aFxEq __xal_var_target_45_bssid_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_rsne_45_match (AVal.int 1)) then (if aTruth (aFxEq __xal_var_ft_45_mic_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_fresh_45_snonce (AVal.int 1)) then (if aTruth (aFxEq __xal_var_fresh_45_anonce (AVal.int 1)) then (if aTruth (aFxEq __xal_var_snonce_45_ne_45_anonce (AVal.int 1)) then (if aTruth (aFxEq __xal_var_pmk_45_r1_45_slot_45_bound (AVal.int 1)) then (if aTruth (aFxEq __xal_var_target_45_gtk_45_kde_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_target_45_igtk_45_kde_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_qual_45_no_45_fw_45_roam (AVal.int 1)) then (if aTruth (aFxEq __xal_var_qual_45_ft_45_tx_45_flush (AVal.int 1)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (aFxEq __xal_var_quarantined (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))))))))))))))))))))))))

def os_net_wl_v4_access_os_wl_v4_ft_roam_ok_typed (__xal_var_prev_45_akm : Int) (__xal_var_roam_45_akm : Int) (__xal_var_pw_45_cipher : Int) (__xal_var_grp_45_cipher : Int) (__xal_var_bip_45_cipher : Int) (__xal_var_mfpr : Int) (__xal_var_mfpc : Int) (__xal_var_mdid : Int) (__xal_var_mdid_45_eq : Int) (__xal_var_r0kh_45_id_45_nonzero : Int) (__xal_var_r0kh_45_id_45_eq : Int) (__xal_var_r1kh_45_id_45_nonzero : Int) (__xal_var_target_45_bssid_45_eq : Int) (__xal_var_rsne_45_match : Int) (__xal_var_ft_45_mic_45_ok : Int) (__xal_var_fresh_45_snonce : Int) (__xal_var_fresh_45_anonce : Int) (__xal_var_snonce_45_ne_45_anonce : Int) (__xal_var_pmk_45_r1_45_slot_45_bound : Int) (__xal_var_target_45_gtk_45_kde_45_ok : Int) (__xal_var_target_45_igtk_45_kde_45_ok : Int) (__xal_var_qual_45_no_45_fw_45_roam : Int) (__xal_var_qual_45_ft_45_tx_45_flush : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  ((((((((((((((((((((((((((decide ((aFxWrap __xal_var_prev_45_akm) = (aFxWrap 9))) && (decide ((aFxWrap __xal_var_roam_45_akm) = (aFxWrap 9)))) && (decide ((aFxWrap __xal_var_pw_45_cipher) = (aFxWrap 4)))) && (decide ((aFxWrap __xal_var_grp_45_cipher) = (aFxWrap 4)))) && (decide ((aFxWrap __xal_var_bip_45_cipher) = (aFxWrap 6)))) && (decide ((aFxWrap __xal_var_mfpr) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_mfpc) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_mdid) >= (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_mdid) <= (aFxWrap 65535)))) && (decide ((aFxWrap __xal_var_mdid_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_r0kh_45_id_45_nonzero) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_r0kh_45_id_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_r1kh_45_id_45_nonzero) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_target_45_bssid_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_rsne_45_match) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_ft_45_mic_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_fresh_45_snonce) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_fresh_45_anonce) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_snonce_45_ne_45_anonce) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_pmk_45_r1_45_slot_45_bound) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_target_45_gtk_45_kde_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_target_45_igtk_45_kde_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_qual_45_no_45_fw_45_roam) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_qual_45_ft_45_tx_45_flush) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_rfkill) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_quarantined) = (aFxWrap 0))))

/-- Alien type: (failover_enabled : Int) -> (unauth_backup : Int) -> (allow_failover_to_unauth : Int) -> (eff_zone : Int) -> (tls_mode : Int) -> (tls_engine_bound : Int) -> (resolver_count : Int) -> (dir_inbound_new : Int) -> (route_table_epoch_eq : Int) -> (failover_epoch_eq : Int) -> (old_conns_fenced : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_failover_route_ok (__xal_var_failover_45_enabled : AVal) (__xal_var_unauth_45_backup : AVal) (__xal_var_allow_45_failover_45_to_45_unauth : AVal) (__xal_var_eff_45_zone : AVal) (__xal_var_tls_45_mode : AVal) (__xal_var_tls_45_engine_45_bound : AVal) (__xal_var_resolver_45_count : AVal) (__xal_var_dir_45_inbound_45_new : AVal) (__xal_var_route_45_table_45_epoch_45_eq : AVal) (__xal_var_failover_45_epoch_45_eq : AVal) (__xal_var_old_45_conns_45_fenced : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_failover_45_enabled) (aGuard (aIn61 __xal_var_unauth_45_backup) (aGuard (aIn61 __xal_var_allow_45_failover_45_to_45_unauth) (aGuard (aIn61 __xal_var_eff_45_zone) (aGuard (aIn61 __xal_var_tls_45_mode) (aGuard (aIn61 __xal_var_tls_45_engine_45_bound) (aGuard (aIn61 __xal_var_resolver_45_count) (aGuard (aIn61 __xal_var_dir_45_inbound_45_new) (aGuard (aIn61 __xal_var_route_45_table_45_epoch_45_eq) (aGuard (aIn61 __xal_var_failover_45_epoch_45_eq) (aGuard (aIn61 __xal_var_old_45_conns_45_fenced) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (aFxEq __xal_var_failover_45_enabled (AVal.int 1)) then (if aTruth (let __xal_or := (aFxEq __xal_var_unauth_45_backup (AVal.int 0)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_unauth_45_backup (AVal.int 1))) then (if aTruth (aFxGe __xal_var_eff_45_zone (AVal.int 1)) then (if aTruth (aFxLe __xal_var_eff_45_zone (AVal.int 3)) then (if aTruth (aFxEq __xal_var_route_45_table_45_epoch_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_failover_45_epoch_45_eq (AVal.int 1)) then (if aTruth (aFxEq __xal_var_old_45_conns_45_fenced (AVal.int 1)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (if aTruth (aFxEq __xal_var_quarantined (AVal.int 0)) then (let __xal_or := (aFxEq __xal_var_unauth_45_backup (AVal.int 0)); if aTruth __xal_or then __xal_or else (if aTruth (aFxEq __xal_var_allow_45_failover_45_to_45_unauth (AVal.int 1)) then (if aTruth (aFxEq __xal_var_eff_45_zone (AVal.int 3)) then (if aTruth (aFxGe __xal_var_tls_45_mode (AVal.int 1)) then (if aTruth (aFxLe __xal_var_tls_45_mode (AVal.int 2)) then (if aTruth (aFxEq __xal_var_tls_45_engine_45_bound (AVal.int 1)) then (if aTruth (aFxEq __xal_var_resolver_45_count (AVal.int 0)) then (aFxEq __xal_var_dir_45_inbound_45_new (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))))))))))))

def os_net_wl_v4_access_os_wl_v4_failover_route_ok_typed (__xal_var_failover_45_enabled : Int) (__xal_var_unauth_45_backup : Int) (__xal_var_allow_45_failover_45_to_45_unauth : Int) (__xal_var_eff_45_zone : Int) (__xal_var_tls_45_mode : Int) (__xal_var_tls_45_engine_45_bound : Int) (__xal_var_resolver_45_count : Int) (__xal_var_dir_45_inbound_45_new : Int) (__xal_var_route_45_table_45_epoch_45_eq : Int) (__xal_var_failover_45_epoch_45_eq : Int) (__xal_var_old_45_conns_45_fenced : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  ((((((((((decide ((aFxWrap __xal_var_failover_45_enabled) = (aFxWrap 1))) && ((decide ((aFxWrap __xal_var_unauth_45_backup) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_unauth_45_backup) = (aFxWrap 1))))) && (decide ((aFxWrap __xal_var_eff_45_zone) >= (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_eff_45_zone) <= (aFxWrap 3)))) && (decide ((aFxWrap __xal_var_route_45_table_45_epoch_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_failover_45_epoch_45_eq) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_old_45_conns_45_fenced) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_rfkill) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_quarantined) = (aFxWrap 0)))) && ((decide ((aFxWrap __xal_var_unauth_45_backup) = (aFxWrap 0))) || (((((((decide ((aFxWrap __xal_var_allow_45_failover_45_to_45_unauth) = (aFxWrap 1))) && (decide ((aFxWrap __xal_var_eff_45_zone) = (aFxWrap 3)))) && (decide ((aFxWrap __xal_var_tls_45_mode) >= (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_tls_45_mode) <= (aFxWrap 2)))) && (decide ((aFxWrap __xal_var_tls_45_engine_45_bound) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_resolver_45_count) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_dir_45_inbound_45_new) = (aFxWrap 0))))))

/-- Alien type: (bond_id : Int) -> (receipt_ok : Int) -> (durable_committed : Int) -> (epoch_advanced : Int) -> (crypto_wiped : Int) -> (slots_refenced : Int) -> (op_owner_clear : Int) -> (revoke_queued_clear : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_bond_revoke_ok (__xal_var_bond_45_id : AVal) (__xal_var_receipt_45_ok : AVal) (__xal_var_durable_45_committed : AVal) (__xal_var_epoch_45_advanced : AVal) (__xal_var_crypto_45_wiped : AVal) (__xal_var_slots_45_refenced : AVal) (__xal_var_op_45_owner_45_clear : AVal) (__xal_var_revoke_45_queued_45_clear : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_bond_45_id) (aGuard (aIn61 __xal_var_receipt_45_ok) (aGuard (aIn61 __xal_var_durable_45_committed) (aGuard (aIn61 __xal_var_epoch_45_advanced) (aGuard (aIn61 __xal_var_crypto_45_wiped) (aGuard (aIn61 __xal_var_slots_45_refenced) (aGuard (aIn61 __xal_var_op_45_owner_45_clear) (aGuard (aIn61 __xal_var_revoke_45_queued_45_clear) (if aTruth (aFxGe __xal_var_bond_45_id (AVal.int 1)) then (if aTruth (aFxLe __xal_var_bond_45_id (AVal.int 4294967295)) then (if aTruth (aFxEq __xal_var_receipt_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_durable_45_committed (AVal.int 1)) then (if aTruth (aFxEq __xal_var_epoch_45_advanced (AVal.int 1)) then (if aTruth (aFxEq __xal_var_crypto_45_wiped (AVal.int 1)) then (if aTruth (aFxEq __xal_var_slots_45_refenced (AVal.int 1)) then (if aTruth (aFxEq __xal_var_op_45_owner_45_clear (AVal.int 1)) then (aFxEq __xal_var_revoke_45_queued_45_clear (AVal.int 1)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))

def os_net_wl_v4_access_os_wl_v4_bond_revoke_ok_typed (__xal_var_bond_45_id : Int) (__xal_var_receipt_45_ok : Int) (__xal_var_durable_45_committed : Int) (__xal_var_epoch_45_advanced : Int) (__xal_var_crypto_45_wiped : Int) (__xal_var_slots_45_refenced : Int) (__xal_var_op_45_owner_45_clear : Int) (__xal_var_revoke_45_queued_45_clear : Int) : Bool :=
  (((((((((decide ((aFxWrap __xal_var_bond_45_id) >= (aFxWrap 1))) && (decide ((aFxWrap __xal_var_bond_45_id) <= (aFxWrap 4294967295)))) && (decide ((aFxWrap __xal_var_receipt_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_durable_45_committed) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_epoch_45_advanced) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_crypto_45_wiped) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_slots_45_refenced) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_op_45_owner_45_clear) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_revoke_45_queued_45_clear) = (aFxWrap 1))))

/-- Alien type: (owe_unauth_ap : Int) -> (has_v4 : Int) -> (has_v6 : Int) -> (gw_on_link : Int) -> (gw_mac_pinned : Int) -> (src_mac_is_pinned_gw : Int) -> (is_group_addr : Int) -> (eff_zone : Int) -> (tls_mode : Int) -> (tls_engine_bound : Int) -> (resolver_count : Int) -> (dir_inbound_new : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_owe_v4_ok (__xal_var_owe_45_unauth_45_ap : AVal) (__xal_var_has_45_v4 : AVal) (__xal_var_has_45_v6 : AVal) (__xal_var_gw_45_on_45_link : AVal) (__xal_var_gw_45_mac_45_pinned : AVal) (__xal_var_src_45_mac_45_is_45_pinned_45_gw : AVal) (__xal_var_is_45_group_45_addr : AVal) (__xal_var_eff_45_zone : AVal) (__xal_var_tls_45_mode : AVal) (__xal_var_tls_45_engine_45_bound : AVal) (__xal_var_resolver_45_count : AVal) (__xal_var_dir_45_inbound_45_new : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_owe_45_unauth_45_ap) (aGuard (aIn61 __xal_var_has_45_v4) (aGuard (aIn61 __xal_var_has_45_v6) (aGuard (aIn61 __xal_var_gw_45_on_45_link) (aGuard (aIn61 __xal_var_gw_45_mac_45_pinned) (aGuard (aIn61 __xal_var_src_45_mac_45_is_45_pinned_45_gw) (aGuard (aIn61 __xal_var_is_45_group_45_addr) (aGuard (aIn61 __xal_var_eff_45_zone) (aGuard (aIn61 __xal_var_tls_45_mode) (aGuard (aIn61 __xal_var_tls_45_engine_45_bound) (aGuard (aIn61 __xal_var_resolver_45_count) (aGuard (aIn61 __xal_var_dir_45_inbound_45_new) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (aFxEq __xal_var_owe_45_unauth_45_ap (AVal.int 1)) then (if aTruth (aFxEq __xal_var_has_45_v4 (AVal.int 1)) then (if aTruth (aFxEq __xal_var_has_45_v6 (AVal.int 0)) then (if aTruth (aFxEq __xal_var_gw_45_on_45_link (AVal.int 1)) then (if aTruth (aFxEq __xal_var_gw_45_mac_45_pinned (AVal.int 1)) then (if aTruth (aFxEq __xal_var_src_45_mac_45_is_45_pinned_45_gw (AVal.int 1)) then (if aTruth (aFxEq __xal_var_is_45_group_45_addr (AVal.int 0)) then (if aTruth (aFxEq __xal_var_eff_45_zone (AVal.int 3)) then (if aTruth (aFxGe __xal_var_tls_45_mode (AVal.int 1)) then (if aTruth (aFxLe __xal_var_tls_45_mode (AVal.int 2)) then (if aTruth (aFxEq __xal_var_tls_45_engine_45_bound (AVal.int 1)) then (if aTruth (aFxEq __xal_var_resolver_45_count (AVal.int 0)) then (if aTruth (aFxEq __xal_var_dir_45_inbound_45_new (AVal.int 0)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (aFxEq __xal_var_quarantined (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))))))))

def os_net_wl_v4_access_os_wl_v4_owe_v4_ok_typed (__xal_var_owe_45_unauth_45_ap : Int) (__xal_var_has_45_v4 : Int) (__xal_var_has_45_v6 : Int) (__xal_var_gw_45_on_45_link : Int) (__xal_var_gw_45_mac_45_pinned : Int) (__xal_var_src_45_mac_45_is_45_pinned_45_gw : Int) (__xal_var_is_45_group_45_addr : Int) (__xal_var_eff_45_zone : Int) (__xal_var_tls_45_mode : Int) (__xal_var_tls_45_engine_45_bound : Int) (__xal_var_resolver_45_count : Int) (__xal_var_dir_45_inbound_45_new : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  (((((((((((((((decide ((aFxWrap __xal_var_owe_45_unauth_45_ap) = (aFxWrap 1))) && (decide ((aFxWrap __xal_var_has_45_v4) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_has_45_v6) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_gw_45_on_45_link) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_gw_45_mac_45_pinned) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_src_45_mac_45_is_45_pinned_45_gw) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_is_45_group_45_addr) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_eff_45_zone) = (aFxWrap 3)))) && (decide ((aFxWrap __xal_var_tls_45_mode) >= (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_tls_45_mode) <= (aFxWrap 2)))) && (decide ((aFxWrap __xal_var_tls_45_engine_45_bound) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_resolver_45_count) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_dir_45_inbound_45_new) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_rfkill) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_quarantined) = (aFxWrap 0))))

/-- Alien type: (tier : Int) -> (version : Int) -> (has_akm24 : Int) -> (has_multi_ble : Int) -> (has_ble_bond : Int) -> (has_ft_sae : Int) -> (has_owe_v4 : Int) -> (has_failover : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_policy_v2_ok (__xal_var_tier : AVal) (__xal_var_version : AVal) (__xal_var_has_45_akm24 : AVal) (__xal_var_has_45_multi_45_ble : AVal) (__xal_var_has_45_ble_45_bond : AVal) (__xal_var_has_45_ft_45_sae : AVal) (__xal_var_has_45_owe_45_v4 : AVal) (__xal_var_has_45_failover : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_tier) (aGuard (aIn61 __xal_var_version) (aGuard (aIn61 __xal_var_has_45_akm24) (aGuard (aIn61 __xal_var_has_45_multi_45_ble) (aGuard (aIn61 __xal_var_has_45_ble_45_bond) (aGuard (aIn61 __xal_var_has_45_ft_45_sae) (aGuard (aIn61 __xal_var_has_45_owe_45_v4) (aGuard (aIn61 __xal_var_has_45_failover) (if aTruth (aFxGe __xal_var_tier (AVal.int 0)) then (if aTruth (aFxLe __xal_var_tier (AVal.int 9)) then (if aTruth (let __xal_or := (aFxEq __xal_var_version (AVal.int 1)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_version (AVal.int 2))) then (if aTruth (let __xal_or := (aFxEq __xal_var_has_45_akm24 (AVal.int 0)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_has_45_akm24 (AVal.int 1))) then (if aTruth (let __xal_or := (aFxEq __xal_var_has_45_multi_45_ble (AVal.int 0)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_has_45_multi_45_ble (AVal.int 1))) then (if aTruth (let __xal_or := (aFxEq __xal_var_has_45_ble_45_bond (AVal.int 0)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_has_45_ble_45_bond (AVal.int 1))) then (if aTruth (let __xal_or := (aFxEq __xal_var_has_45_ft_45_sae (AVal.int 0)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_has_45_ft_45_sae (AVal.int 1))) then (if aTruth (let __xal_or := (aFxEq __xal_var_has_45_owe_45_v4 (AVal.int 0)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_has_45_owe_45_v4 (AVal.int 1))) then (if aTruth (let __xal_or := (aFxEq __xal_var_has_45_failover (AVal.int 0)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_has_45_failover (AVal.int 1))) then (let __xal_or := (if aTruth (aFxEq __xal_var_version (AVal.int 1)) then (if aTruth (aFxEq __xal_var_has_45_akm24 (AVal.int 0)) then (if aTruth (aFxEq __xal_var_has_45_multi_45_ble (AVal.int 0)) then (if aTruth (aFxEq __xal_var_has_45_ble_45_bond (AVal.int 0)) then (if aTruth (aFxEq __xal_var_has_45_ft_45_sae (AVal.int 0)) then (if aTruth (aFxEq __xal_var_has_45_owe_45_v4 (AVal.int 0)) then (aFxEq __xal_var_has_45_failover (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil); if aTruth __xal_or then __xal_or else (if aTruth (aFxEq __xal_var_version (AVal.int 2)) then (let __xal_or := (if aTruth (aFxEq __xal_var_tier (AVal.int 7)) then (if aTruth (aFxEq __xal_var_has_45_akm24 (AVal.int 1)) then (if aTruth (aFxEq __xal_var_has_45_multi_45_ble (AVal.int 0)) then (if aTruth (aFxEq __xal_var_has_45_ble_45_bond (AVal.int 0)) then (if aTruth (aFxEq __xal_var_has_45_ft_45_sae (AVal.int 0)) then (if aTruth (aFxEq __xal_var_has_45_owe_45_v4 (AVal.int 0)) then (aFxEq __xal_var_has_45_failover (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil); if aTruth __xal_or then __xal_or else (if aTruth (let __xal_or := (aFxEq __xal_var_tier (AVal.int 5)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_tier (AVal.int 8)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_tier (AVal.int 9)))) then (let __xal_or := (aFxEq __xal_var_has_45_akm24 (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_has_45_multi_45_ble (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_has_45_ble_45_bond (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_has_45_ft_45_sae (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_has_45_owe_45_v4 (AVal.int 1)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_has_45_failover (AVal.int 1))))))) else AVal.nil)) else AVal.nil)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))

def os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed (__xal_var_tier : Int) (__xal_var_version : Int) (__xal_var_has_45_akm24 : Int) (__xal_var_has_45_multi_45_ble : Int) (__xal_var_has_45_ble_45_bond : Int) (__xal_var_has_45_ft_45_sae : Int) (__xal_var_has_45_owe_45_v4 : Int) (__xal_var_has_45_failover : Int) : Bool :=
  ((((((((((decide ((aFxWrap __xal_var_tier) >= (aFxWrap 0))) && (decide ((aFxWrap __xal_var_tier) <= (aFxWrap 9)))) && ((decide ((aFxWrap __xal_var_version) = (aFxWrap 1))) || (decide ((aFxWrap __xal_var_version) = (aFxWrap 2))))) && ((decide ((aFxWrap __xal_var_has_45_akm24) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_has_45_akm24) = (aFxWrap 1))))) && ((decide ((aFxWrap __xal_var_has_45_multi_45_ble) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_has_45_multi_45_ble) = (aFxWrap 1))))) && ((decide ((aFxWrap __xal_var_has_45_ble_45_bond) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_has_45_ble_45_bond) = (aFxWrap 1))))) && ((decide ((aFxWrap __xal_var_has_45_ft_45_sae) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_has_45_ft_45_sae) = (aFxWrap 1))))) && ((decide ((aFxWrap __xal_var_has_45_owe_45_v4) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_has_45_owe_45_v4) = (aFxWrap 1))))) && ((decide ((aFxWrap __xal_var_has_45_failover) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_has_45_failover) = (aFxWrap 1))))) && ((((((((decide ((aFxWrap __xal_var_version) = (aFxWrap 1))) && (decide ((aFxWrap __xal_var_has_45_akm24) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_multi_45_ble) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_ble_45_bond) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_ft_45_sae) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_owe_45_v4) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_failover) = (aFxWrap 0)))) || ((decide ((aFxWrap __xal_var_version) = (aFxWrap 2))) && ((((((((decide ((aFxWrap __xal_var_tier) = (aFxWrap 7))) && (decide ((aFxWrap __xal_var_has_45_akm24) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_has_45_multi_45_ble) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_ble_45_bond) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_ft_45_sae) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_owe_45_v4) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_has_45_failover) = (aFxWrap 0)))) || ((((decide ((aFxWrap __xal_var_tier) = (aFxWrap 5))) || (decide ((aFxWrap __xal_var_tier) = (aFxWrap 8)))) || (decide ((aFxWrap __xal_var_tier) = (aFxWrap 9)))) && ((((((decide ((aFxWrap __xal_var_has_45_akm24) = (aFxWrap 1))) || (decide ((aFxWrap __xal_var_has_45_multi_45_ble) = (aFxWrap 1)))) || (decide ((aFxWrap __xal_var_has_45_ble_45_bond) = (aFxWrap 1)))) || (decide ((aFxWrap __xal_var_has_45_ft_45_sae) = (aFxWrap 1)))) || (decide ((aFxWrap __xal_var_has_45_owe_45_v4) = (aFxWrap 1)))) || (decide ((aFxWrap __xal_var_has_45_failover) = (aFxWrap 1)))))))))

/-- Alien type: (sc_flag : Int) -> (mitm_flag : Int) -> (bonding_flag : Int) -> (key_size : Int) -> (hci_key_size : Int) -> (pubkey_on_curve : Int) -> (peer_x_diff : Int) -> (dhkey_nonzero : Int) -> (consent_ok : Int) -> (peer_eb_ok : Int) -> (rfkill : Int) -> (quarantined : Int) -> (entropy_ok : Int) -> (allow_bond : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_ble_bond_pair_ok (__xal_var_sc_45_flag : AVal) (__xal_var_mitm_45_flag : AVal) (__xal_var_bonding_45_flag : AVal) (__xal_var_key_45_size : AVal) (__xal_var_hci_45_key_45_size : AVal) (__xal_var_pubkey_45_on_45_curve : AVal) (__xal_var_peer_45_x_45_diff : AVal) (__xal_var_dhkey_45_nonzero : AVal) (__xal_var_consent_45_ok : AVal) (__xal_var_peer_45_eb_45_ok : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) (__xal_var_entropy_45_ok : AVal) (__xal_var_allow_45_bond : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_sc_45_flag) (aGuard (aIn61 __xal_var_mitm_45_flag) (aGuard (aIn61 __xal_var_bonding_45_flag) (aGuard (aIn61 __xal_var_key_45_size) (aGuard (aIn61 __xal_var_hci_45_key_45_size) (aGuard (aIn61 __xal_var_pubkey_45_on_45_curve) (aGuard (aIn61 __xal_var_peer_45_x_45_diff) (aGuard (aIn61 __xal_var_dhkey_45_nonzero) (aGuard (aIn61 __xal_var_consent_45_ok) (aGuard (aIn61 __xal_var_peer_45_eb_45_ok) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (aGuard (aIn61 __xal_var_entropy_45_ok) (aGuard (aIn61 __xal_var_allow_45_bond) (if aTruth (aFxEq __xal_var_sc_45_flag (AVal.int 1)) then (if aTruth (aFxEq __xal_var_mitm_45_flag (AVal.int 1)) then (if aTruth (aFxEq __xal_var_bonding_45_flag (AVal.int 1)) then (if aTruth (aFxEq __xal_var_allow_45_bond (AVal.int 1)) then (if aTruth (aFxEq __xal_var_key_45_size (AVal.int 16)) then (if aTruth (aFxEq __xal_var_hci_45_key_45_size (AVal.int 16)) then (if aTruth (aFxEq __xal_var_pubkey_45_on_45_curve (AVal.int 1)) then (if aTruth (aFxEq __xal_var_peer_45_x_45_diff (AVal.int 1)) then (if aTruth (aFxEq __xal_var_dhkey_45_nonzero (AVal.int 1)) then (if aTruth (aFxEq __xal_var_consent_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_peer_45_eb_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_entropy_45_ok (AVal.int 1)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (aFxEq __xal_var_quarantined (AVal.int 0)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))))))))

def os_net_wl_v4_access_os_wl_v4_ble_bond_pair_ok_typed (__xal_var_sc_45_flag : Int) (__xal_var_mitm_45_flag : Int) (__xal_var_bonding_45_flag : Int) (__xal_var_key_45_size : Int) (__xal_var_hci_45_key_45_size : Int) (__xal_var_pubkey_45_on_45_curve : Int) (__xal_var_peer_45_x_45_diff : Int) (__xal_var_dhkey_45_nonzero : Int) (__xal_var_consent_45_ok : Int) (__xal_var_peer_45_eb_45_ok : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) (__xal_var_entropy_45_ok : Int) (__xal_var_allow_45_bond : Int) : Bool :=
  ((((((((((((((decide ((aFxWrap __xal_var_sc_45_flag) = (aFxWrap 1))) && (decide ((aFxWrap __xal_var_mitm_45_flag) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_bonding_45_flag) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_allow_45_bond) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_key_45_size) = (aFxWrap 16)))) && (decide ((aFxWrap __xal_var_hci_45_key_45_size) = (aFxWrap 16)))) && (decide ((aFxWrap __xal_var_pubkey_45_on_45_curve) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_peer_45_x_45_diff) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_dhkey_45_nonzero) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_consent_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_peer_45_eb_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_entropy_45_ok) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_rfkill) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_quarantined) = (aFxWrap 0))))

/-- Alien type: (key_kind : Int) -> (key_bytes : Int) -> (key_nonzero : Int) -> (already_installed : Int) -> (key_rsc_valid : Int) -> (auth_accepted : Int) -> (rfkill : Int) -> (quarantined : Int) -> (suite_id : Int) -> (auth_origin : Int) -> Bool -/
def os_net_wl_v4_access_os_wl_v4_key_install_ok (__xal_var_key_45_kind : AVal) (__xal_var_key_45_bytes : AVal) (__xal_var_key_45_nonzero : AVal) (__xal_var_already_45_installed : AVal) (__xal_var_key_45_rsc_45_valid : AVal) (__xal_var_auth_45_accepted : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) (__xal_var_suite_45_id : AVal) (__xal_var_auth_45_origin : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_key_45_kind) (aGuard (aIn61 __xal_var_key_45_bytes) (aGuard (aIn61 __xal_var_key_45_nonzero) (aGuard (aIn61 __xal_var_already_45_installed) (aGuard (aIn61 __xal_var_key_45_rsc_45_valid) (aGuard (aIn61 __xal_var_auth_45_accepted) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (aGuard (aIn61 __xal_var_suite_45_id) (aGuard (aIn61 __xal_var_auth_45_origin) (if aTruth (aFxGe __xal_var_key_45_kind (AVal.int 1)) then (if aTruth (aFxLe __xal_var_key_45_kind (AVal.int 3)) then (if aTruth (aFxEq __xal_var_key_45_nonzero (AVal.int 1)) then (if aTruth (aFxEq __xal_var_already_45_installed (AVal.int 0)) then (if aTruth (aFxEq __xal_var_key_45_rsc_45_valid (AVal.int 1)) then (if aTruth (aFxEq __xal_var_auth_45_accepted (AVal.int 1)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (if aTruth (aFxEq __xal_var_quarantined (AVal.int 0)) then (let __xal_or := (if aTruth (aFxEq __xal_var_suite_45_id (AVal.int 1)) then (if aTruth (aFxEq __xal_var_key_45_bytes (AVal.int 16)) then (aFxEq __xal_var_auth_45_origin (AVal.int 1)) else AVal.nil) else AVal.nil); if aTruth __xal_or then __xal_or else (let __xal_or := (if aTruth (aFxEq __xal_var_suite_45_id (AVal.int 2)) then (if aTruth (aFxEq __xal_var_key_45_bytes (AVal.int 16)) then (let __xal_or := (aFxEq __xal_var_auth_45_origin (AVal.int 1)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_auth_45_origin (AVal.int 2))) else AVal.nil) else AVal.nil); if aTruth __xal_or then __xal_or else (if aTruth (aFxEq __xal_var_suite_45_id (AVal.int 3)) then (if aTruth (aFxEq __xal_var_key_45_bytes (AVal.int 32)) then (aFxEq __xal_var_auth_45_origin (AVal.int 1)) else AVal.nil) else AVal.nil))) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))))

def os_net_wl_v4_access_os_wl_v4_key_install_ok_typed (__xal_var_key_45_kind : Int) (__xal_var_key_45_bytes : Int) (__xal_var_key_45_nonzero : Int) (__xal_var_already_45_installed : Int) (__xal_var_key_45_rsc_45_valid : Int) (__xal_var_auth_45_accepted : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) (__xal_var_suite_45_id : Int) (__xal_var_auth_45_origin : Int) : Bool :=
  (((((((((decide ((aFxWrap __xal_var_key_45_kind) >= (aFxWrap 1))) && (decide ((aFxWrap __xal_var_key_45_kind) <= (aFxWrap 3)))) && (decide ((aFxWrap __xal_var_key_45_nonzero) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_already_45_installed) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_key_45_rsc_45_valid) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_auth_45_accepted) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_rfkill) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_quarantined) = (aFxWrap 0)))) && (((((decide ((aFxWrap __xal_var_suite_45_id) = (aFxWrap 1))) && (decide ((aFxWrap __xal_var_key_45_bytes) = (aFxWrap 16)))) && (decide ((aFxWrap __xal_var_auth_45_origin) = (aFxWrap 1)))) || (((decide ((aFxWrap __xal_var_suite_45_id) = (aFxWrap 2))) && (decide ((aFxWrap __xal_var_key_45_bytes) = (aFxWrap 16)))) && ((decide ((aFxWrap __xal_var_auth_45_origin) = (aFxWrap 1))) || (decide ((aFxWrap __xal_var_auth_45_origin) = (aFxWrap 2)))))) || (((decide ((aFxWrap __xal_var_suite_45_id) = (aFxWrap 3))) && (decide ((aFxWrap __xal_var_key_45_bytes) = (aFxWrap 32)))) && (decide ((aFxWrap __xal_var_auth_45_origin) = (aFxWrap 1))))))

/-- Alien type: Int -/
def os_vault_ui_abi_vlt_kind_os_ble_bond : AVal :=
  (aRet61 (AVal.int 12))

def os_vault_ui_abi_vlt_kind_os_ble_bond_int : Int :=
  12

@[simp] def os_vault_ui_abi_vlt_kind_os_ble_bond_typed : Int :=
  12

/-- Alien type: Int -/
def os_vault_ui_abi_vlt_op_create : AVal :=
  (aRet61 (AVal.int 1))

def os_vault_ui_abi_vlt_op_create_int : Int :=
  1

@[simp] def os_vault_ui_abi_vlt_op_create_typed : Int :=
  1

/-- Alien type: Int -/
def os_vault_ui_abi_vlt_op_sign : AVal :=
  (aRet61 (AVal.int 32))

def os_vault_ui_abi_vlt_op_sign_int : Int :=
  32

@[simp] def os_vault_ui_abi_vlt_op_sign_typed : Int :=
  32

/-- Alien type: (k : Int) -> Bool -/
def os_vault_ui_abi_vlt_kind_revealable_p (__xal_var_k : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_k) (let __xal_or := (aFxEq __xal_var_k (AVal.int 5)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 6)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 7)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 8)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 10)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_k (AVal.int 11))))))))

@[simp] def os_vault_ui_abi_vlt_kind_revealable_p_typed (__xal_var_k : Int) : Bool :=
  ((((((decide ((aFxWrap __xal_var_k) = (aFxWrap 5))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 6)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 7)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 8)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 10)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 11))))

/-- Alien type: (k : Int) -> Bool -/
def os_vault_ui_abi_vlt_kind_exportable_p (__xal_var_k : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_k) (let __xal_or := (aFxEq __xal_var_k (AVal.int 6)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 7)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 8)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 10)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_k (AVal.int 11)))))))

@[simp] def os_vault_ui_abi_vlt_kind_exportable_p_typed (__xal_var_k : Int) : Bool :=
  (((((decide ((aFxWrap __xal_var_k) = (aFxWrap 6))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 7)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 8)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 10)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 11))))

/-- Alien type: (k : Int) -> Bool -/
def os_vault_ui_abi_vlt_kind_delegable_p (__xal_var_k : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_k) (let __xal_or := (aFxEq __xal_var_k (AVal.int 6)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 7)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 8)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 9)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_k (AVal.int 10)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_k (AVal.int 11))))))))

@[simp] def os_vault_ui_abi_vlt_kind_delegable_p_typed (__xal_var_k : Int) : Bool :=
  ((((((decide ((aFxWrap __xal_var_k) = (aFxWrap 6))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 7)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 8)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 9)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 10)))) || (decide ((aFxWrap __xal_var_k) = (aFxWrap 11))))

/-- Alien type: Int -/
def os_whole_wl_v4_access_wc_wl4_bond_mode_pair : AVal :=
  (aRet61 (AVal.int 1))

def os_whole_wl_v4_access_wc_wl4_bond_mode_pair_int : Int :=
  1

@[simp] def os_whole_wl_v4_access_wc_wl4_bond_mode_pair_typed : Int :=
  1

/-- Alien type: Int -/
def os_whole_wl_v4_access_wc_wl4_bond_mode_resume : AVal :=
  (aRet61 (AVal.int 2))

def os_whole_wl_v4_access_wc_wl4_bond_mode_resume_int : Int :=
  2

@[simp] def os_whole_wl_v4_access_wc_wl4_bond_mode_resume_typed : Int :=
  2

/-- Alien type: Int -/
def os_whole_wl_v4_access_wc_wl4_broker_forbid : AVal :=
  (aRet61 (AVal.int 266534903))

def os_whole_wl_v4_access_wc_wl4_broker_forbid_int : Int :=
  266534903

@[simp] def os_whole_wl_v4_access_wc_wl4_broker_forbid_typed : Int :=
  266534903

/-- Alien type: (held_v3 : Int) -> (req_bit : Int) -> Bool -/
def os_whole_wl_v4_access_broker_held_ok_p (__xal_var_held_45_v3 : AVal) (__xal_var_req_45_bit : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_held_45_v3) (aGuard (aIn61 __xal_var_req_45_bit) (if aTruth (os_whole_access_os_wc_held_v3_valid_p __xal_var_held_45_v3) then (if aTruth (aFxEq (aFxAnd __xal_var_held_45_v3 __xal_var_req_45_bit) __xal_var_req_45_bit) then (aFxEq (aFxAnd __xal_var_held_45_v3 os_whole_wl_v4_access_wc_wl4_broker_forbid) (AVal.int 0)) else AVal.nil) else AVal.nil)))

@[simp] def os_whole_wl_v4_access_broker_held_ok_p_typed (__xal_var_held_45_v3 : Int) (__xal_var_req_45_bit : Int) : Bool :=
  (if _h : (os_whole_access_os_wc_held_v3_valid_p_typed __xal_var_held_45_v3) then (if _h : (aFxWrap (aFxAndInt __xal_var_held_45_v3 __xal_var_req_45_bit)) = (aFxWrap __xal_var_req_45_bit) then (decide ((aFxWrap (aFxAndInt __xal_var_held_45_v3 os_whole_wl_v4_access_wc_wl4_broker_forbid_typed)) = (aFxWrap 0))) else false) else false)

/-- Alien type: (caller_dom : Int) -> (held_v3 : Int) -> (tier : Int) -> (max_conns : Int) -> (slot_idx : Int) -> (hci_handle : Int) -> (h0 : Int) -> (h1 : Int) -> (h2 : Int) -> (h3 : Int) -> (qual_no_early_realloc : Int) -> (quarantined_hit : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok (__xal_var_caller_45_dom : AVal) (__xal_var_held_45_v3 : AVal) (__xal_var_tier : AVal) (__xal_var_max_45_conns : AVal) (__xal_var_slot_45_idx : AVal) (__xal_var_hci_45_handle : AVal) (__xal_var_h0 : AVal) (__xal_var_h1 : AVal) (__xal_var_h2 : AVal) (__xal_var_h3 : AVal) (__xal_var_qual_45_no_45_early_45_realloc : AVal) (__xal_var_quarantined_45_hit : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_caller_45_dom) (aGuard (aIn61 __xal_var_held_45_v3) (aGuard (aIn61 __xal_var_tier) (aGuard (aIn61 __xal_var_max_45_conns) (aGuard (aIn61 __xal_var_slot_45_idx) (aGuard (aIn61 __xal_var_hci_45_handle) (aGuard (aIn61 __xal_var_h0) (aGuard (aIn61 __xal_var_h1) (aGuard (aIn61 __xal_var_h2) (aGuard (aIn61 __xal_var_h3) (aGuard (aIn61 __xal_var_qual_45_no_45_early_45_realloc) (aGuard (aIn61 __xal_var_quarantined_45_hit) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) ((fun __xal_var_multi_45_ble __xal_var_pol_45_ver => (if aTruth (aFxEq __xal_var_caller_45_dom os_net_wl_abi_dom_bled) then (if aTruth (os_whole_wl_v4_access_broker_held_ok_p __xal_var_held_45_v3 os_whole_access_wc_held_wl_ble_att) then (if aTruth (let __xal_or := (aFxEq __xal_var_tier (AVal.int 5)); if aTruth __xal_or then __xal_or else (let __xal_or := (aFxEq __xal_var_tier (AVal.int 8)); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_tier (AVal.int 9)))) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (if aTruth (aFxEq __xal_var_quarantined (AVal.int 0)) then (if aTruth (os_net_wl_v4_access_os_wl_v4_policy_v2_ok __xal_var_tier __xal_var_pol_45_ver (AVal.int 0) __xal_var_multi_45_ble (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0)) then (os_net_wl_v4_access_os_wl_v4_ble_slot_ok __xal_var_max_45_conns __xal_var_slot_45_idx __xal_var_hci_45_handle __xal_var_h0 __xal_var_h1 __xal_var_h2 __xal_var_h3 __xal_var_qual_45_no_45_early_45_realloc __xal_var_quarantined_45_hit __xal_var_rfkill __xal_var_quarantined) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)) (if aTruth (aFxGt __xal_var_max_45_conns (AVal.int 1)) then (AVal.int 1) else (AVal.int 0)) (if aTruth (aFxGt __xal_var_max_45_conns (AVal.int 1)) then (AVal.int 2) else (AVal.int 1)))))))))))))))))

def os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed (__xal_var_caller_45_dom : Int) (__xal_var_held_45_v3 : Int) (__xal_var_tier : Int) (__xal_var_max_45_conns : Int) (__xal_var_slot_45_idx : Int) (__xal_var_hci_45_handle : Int) (__xal_var_h0 : Int) (__xal_var_h1 : Int) (__xal_var_h2 : Int) (__xal_var_h3 : Int) (__xal_var_qual_45_no_45_early_45_realloc : Int) (__xal_var_quarantined_45_hit : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  (let __xal_pb_0 := (if _h : (aFxWrap __xal_var_max_45_conns) > (aFxWrap 1) then 1 else 0); (let __xal_pb_1 := (if _h : (aFxWrap __xal_var_max_45_conns) > (aFxWrap 1) then 2 else 1); (let __xal_var_multi_45_ble := __xal_pb_0; (let __xal_var_pol_45_ver := __xal_pb_1; (if _h : (aFxWrap __xal_var_caller_45_dom) = (aFxWrap os_net_wl_abi_dom_bled_typed) then (if _h : (os_whole_wl_v4_access_broker_held_ok_p_typed __xal_var_held_45_v3 os_whole_access_wc_held_wl_ble_att_typed) then (if _h : (((decide ((aFxWrap __xal_var_tier) = (aFxWrap 5))) || (decide ((aFxWrap __xal_var_tier) = (aFxWrap 8)))) || (decide ((aFxWrap __xal_var_tier) = (aFxWrap 9)))) then (if _h : (aFxWrap __xal_var_rfkill) = (aFxWrap 0) then (if _h : (aFxWrap __xal_var_quarantined) = (aFxWrap 0) then (if _h : (os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed __xal_var_tier __xal_var_pol_45_ver 0 __xal_var_multi_45_ble 0 0 0 0) then (os_net_wl_v4_access_os_wl_v4_ble_slot_ok_typed __xal_var_max_45_conns __xal_var_slot_45_idx __xal_var_hci_45_handle __xal_var_h0 __xal_var_h1 __xal_var_h2 __xal_var_h3 __xal_var_qual_45_no_45_early_45_realloc __xal_var_quarantined_45_hit __xal_var_rfkill __xal_var_quarantined) else false) else false) else false) else false) else false) else false)))))

/-- Alien type: (bond_mode : Int) -> (caller_dom : Int) -> (held_v3 : Int) -> (tier : Int) -> (cred_kind : Int) -> (op_bit : Int) -> (boot : Int) -> (live_boot : Int) -> (desktop_state : Int) -> (vault_state : Int) -> (lock_ep : Int) -> (live_lock_ep : Int) -> (vault_qstate : Int) -> (framed_ro : Int) -> (sc_flag : Int) -> (mitm_flag : Int) -> (bonding_flag : Int) -> (key_size : Int) -> (hci_key_size : Int) -> (pubkey_on_curve : Int) -> (peer_x_diff : Int) -> (dhkey_nonzero : Int) -> (consent_ok : Int) -> (peer_eb_ok : Int) -> (allow_bond : Int) -> (bond_active : Int) -> (bond_epoch_eq : Int) -> (peer_id_eq : Int) -> (grant_eq : Int) -> (key_slot_bound : Int) -> (entropy_ok : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok (__xal_var_bond_45_mode : AVal) (__xal_var_caller_45_dom : AVal) (__xal_var_held_45_v3 : AVal) (__xal_var_tier : AVal) (__xal_var_cred_45_kind : AVal) (__xal_var_op_45_bit : AVal) (__xal_var_boot : AVal) (__xal_var_live_45_boot : AVal) (__xal_var_desktop_45_state : AVal) (__xal_var_vault_45_state : AVal) (__xal_var_lock_45_ep : AVal) (__xal_var_live_45_lock_45_ep : AVal) (__xal_var_vault_45_qstate : AVal) (__xal_var_framed_45_ro : AVal) (__xal_var_sc_45_flag : AVal) (__xal_var_mitm_45_flag : AVal) (__xal_var_bonding_45_flag : AVal) (__xal_var_key_45_size : AVal) (__xal_var_hci_45_key_45_size : AVal) (__xal_var_pubkey_45_on_45_curve : AVal) (__xal_var_peer_45_x_45_diff : AVal) (__xal_var_dhkey_45_nonzero : AVal) (__xal_var_consent_45_ok : AVal) (__xal_var_peer_45_eb_45_ok : AVal) (__xal_var_allow_45_bond : AVal) (__xal_var_bond_45_active : AVal) (__xal_var_bond_45_epoch_45_eq : AVal) (__xal_var_peer_45_id_45_eq : AVal) (__xal_var_grant_45_eq : AVal) (__xal_var_key_45_slot_45_bound : AVal) (__xal_var_entropy_45_ok : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_bond_45_mode) (aGuard (aIn61 __xal_var_caller_45_dom) (aGuard (aIn61 __xal_var_held_45_v3) (aGuard (aIn61 __xal_var_tier) (aGuard (aIn61 __xal_var_cred_45_kind) (aGuard (aIn61 __xal_var_op_45_bit) (aGuard (aIn61 __xal_var_boot) (aGuard (aIn61 __xal_var_live_45_boot) (aGuard (aIn61 __xal_var_desktop_45_state) (aGuard (aIn61 __xal_var_vault_45_state) (aGuard (aIn61 __xal_var_lock_45_ep) (aGuard (aIn61 __xal_var_live_45_lock_45_ep) (aGuard (aIn61 __xal_var_vault_45_qstate) (aGuard (aIn61 __xal_var_framed_45_ro) (aGuard (aIn61 __xal_var_sc_45_flag) (aGuard (aIn61 __xal_var_mitm_45_flag) (aGuard (aIn61 __xal_var_bonding_45_flag) (aGuard (aIn61 __xal_var_key_45_size) (aGuard (aIn61 __xal_var_hci_45_key_45_size) (aGuard (aIn61 __xal_var_pubkey_45_on_45_curve) (aGuard (aIn61 __xal_var_peer_45_x_45_diff) (aGuard (aIn61 __xal_var_dhkey_45_nonzero) (aGuard (aIn61 __xal_var_consent_45_ok) (aGuard (aIn61 __xal_var_peer_45_eb_45_ok) (aGuard (aIn61 __xal_var_allow_45_bond) (aGuard (aIn61 __xal_var_bond_45_active) (aGuard (aIn61 __xal_var_bond_45_epoch_45_eq) (aGuard (aIn61 __xal_var_peer_45_id_45_eq) (aGuard (aIn61 __xal_var_grant_45_eq) (aGuard (aIn61 __xal_var_key_45_slot_45_bound) (aGuard (aIn61 __xal_var_entropy_45_ok) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (let __xal_var_op_45_ok := (if aTruth (aFxEq __xal_var_bond_45_mode os_whole_wl_v4_access_wc_wl4_bond_mode_pair) then (aFxEq __xal_var_op_45_bit os_vault_ui_abi_vlt_op_create) else (if aTruth (aFxEq __xal_var_bond_45_mode os_whole_wl_v4_access_wc_wl4_bond_mode_resume) then (aFxEq __xal_var_op_45_bit os_vault_ui_abi_vlt_op_sign) else AVal.nil)); (if aTruth __xal_var_op_45_ok then (if aTruth (aFxEq __xal_var_caller_45_dom os_net_wl_abi_dom_bled) then (if aTruth (os_whole_wl_v4_access_broker_held_ok_p __xal_var_held_45_v3 os_whole_access_wc_held_wl_ble_att) then (if aTruth (aFxEq __xal_var_cred_45_kind os_vault_ui_abi_vlt_kind_os_ble_bond) then (if aTruth (aNot (os_vault_ui_abi_vlt_kind_revealable_p __xal_var_cred_45_kind)) then (if aTruth (aNot (os_vault_ui_abi_vlt_kind_exportable_p __xal_var_cred_45_kind)) then (if aTruth (aNot (os_vault_ui_abi_vlt_kind_delegable_p __xal_var_cred_45_kind)) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (if aTruth (aFxEq __xal_var_quarantined (AVal.int 0)) then (if aTruth (os_net_wl_v4_access_os_wl_v4_policy_v2_ok __xal_var_tier (AVal.int 2) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0)) then (if aTruth (os_vault_access_os_vlt_state_unlocked_ok __xal_var_boot __xal_var_live_45_boot __xal_var_desktop_45_state __xal_var_vault_45_state __xal_var_lock_45_ep __xal_var_live_45_lock_45_ep __xal_var_vault_45_qstate __xal_var_framed_45_ro) then (if aTruth (aFxEq __xal_var_bond_45_mode os_whole_wl_v4_access_wc_wl4_bond_mode_pair) then (os_net_wl_v4_access_os_wl_v4_ble_bond_pair_ok __xal_var_sc_45_flag __xal_var_mitm_45_flag __xal_var_bonding_45_flag __xal_var_key_45_size __xal_var_hci_45_key_45_size __xal_var_pubkey_45_on_45_curve __xal_var_peer_45_x_45_diff __xal_var_dhkey_45_nonzero __xal_var_consent_45_ok __xal_var_peer_45_eb_45_ok __xal_var_rfkill __xal_var_quarantined __xal_var_entropy_45_ok __xal_var_allow_45_bond) else (if aTruth (aFxEq __xal_var_bond_45_mode os_whole_wl_v4_access_wc_wl4_bond_mode_resume) then (os_net_wl_v4_access_os_wl_v4_ble_bond_resume_ok __xal_var_bond_45_active __xal_var_bond_45_epoch_45_eq __xal_var_peer_45_id_45_eq __xal_var_grant_45_eq __xal_var_key_45_slot_45_bound __xal_var_key_45_size __xal_var_hci_45_key_45_size __xal_var_sc_45_flag __xal_var_mitm_45_flag (AVal.int 1) __xal_var_entropy_45_ok __xal_var_rfkill __xal_var_quarantined) else AVal.nil)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))))))))))))))))))))))))))))

def os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed (__xal_var_bond_45_mode : Int) (__xal_var_caller_45_dom : Int) (__xal_var_held_45_v3 : Int) (__xal_var_tier : Int) (__xal_var_cred_45_kind : Int) (__xal_var_op_45_bit : Int) (__xal_var_boot : Int) (__xal_var_live_45_boot : Int) (__xal_var_desktop_45_state : Int) (__xal_var_vault_45_state : Int) (__xal_var_lock_45_ep : Int) (__xal_var_live_45_lock_45_ep : Int) (__xal_var_vault_45_qstate : Int) (__xal_var_framed_45_ro : Int) (__xal_var_sc_45_flag : Int) (__xal_var_mitm_45_flag : Int) (__xal_var_bonding_45_flag : Int) (__xal_var_key_45_size : Int) (__xal_var_hci_45_key_45_size : Int) (__xal_var_pubkey_45_on_45_curve : Int) (__xal_var_peer_45_x_45_diff : Int) (__xal_var_dhkey_45_nonzero : Int) (__xal_var_consent_45_ok : Int) (__xal_var_peer_45_eb_45_ok : Int) (__xal_var_allow_45_bond : Int) (__xal_var_bond_45_active : Int) (__xal_var_bond_45_epoch_45_eq : Int) (__xal_var_peer_45_id_45_eq : Int) (__xal_var_grant_45_eq : Int) (__xal_var_key_45_slot_45_bound : Int) (__xal_var_entropy_45_ok : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  (let __xal_var_op_45_ok := (if _h : (aFxWrap __xal_var_bond_45_mode) = (aFxWrap os_whole_wl_v4_access_wc_wl4_bond_mode_pair_typed) then (decide ((aFxWrap __xal_var_op_45_bit) = (aFxWrap os_vault_ui_abi_vlt_op_create_typed))) else (if _h : (aFxWrap __xal_var_bond_45_mode) = (aFxWrap os_whole_wl_v4_access_wc_wl4_bond_mode_resume_typed) then (decide ((aFxWrap __xal_var_op_45_bit) = (aFxWrap os_vault_ui_abi_vlt_op_sign_typed))) else false)); (if _h : __xal_var_op_45_ok then (if _h : (aFxWrap __xal_var_caller_45_dom) = (aFxWrap os_net_wl_abi_dom_bled_typed) then (if _h : (os_whole_wl_v4_access_broker_held_ok_p_typed __xal_var_held_45_v3 os_whole_access_wc_held_wl_ble_att_typed) then (if _h : (aFxWrap __xal_var_cred_45_kind) = (aFxWrap os_vault_ui_abi_vlt_kind_os_ble_bond_typed) then (if _h : (!(os_vault_ui_abi_vlt_kind_revealable_p_typed __xal_var_cred_45_kind)) then (if _h : (!(os_vault_ui_abi_vlt_kind_exportable_p_typed __xal_var_cred_45_kind)) then (if _h : (!(os_vault_ui_abi_vlt_kind_delegable_p_typed __xal_var_cred_45_kind)) then (if _h : (aFxWrap __xal_var_rfkill) = (aFxWrap 0) then (if _h : (aFxWrap __xal_var_quarantined) = (aFxWrap 0) then (if _h : (os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed __xal_var_tier 2 0 0 1 0 0 0) then (if _h : (os_vault_access_os_vlt_state_unlocked_ok_typed __xal_var_boot __xal_var_live_45_boot __xal_var_desktop_45_state __xal_var_vault_45_state __xal_var_lock_45_ep __xal_var_live_45_lock_45_ep __xal_var_vault_45_qstate __xal_var_framed_45_ro) then (if _h : (aFxWrap __xal_var_bond_45_mode) = (aFxWrap os_whole_wl_v4_access_wc_wl4_bond_mode_pair_typed) then (os_net_wl_v4_access_os_wl_v4_ble_bond_pair_ok_typed __xal_var_sc_45_flag __xal_var_mitm_45_flag __xal_var_bonding_45_flag __xal_var_key_45_size __xal_var_hci_45_key_45_size __xal_var_pubkey_45_on_45_curve __xal_var_peer_45_x_45_diff __xal_var_dhkey_45_nonzero __xal_var_consent_45_ok __xal_var_peer_45_eb_45_ok __xal_var_rfkill __xal_var_quarantined __xal_var_entropy_45_ok __xal_var_allow_45_bond) else (if _h : (aFxWrap __xal_var_bond_45_mode) = (aFxWrap os_whole_wl_v4_access_wc_wl4_bond_mode_resume_typed) then (os_net_wl_v4_access_os_wl_v4_ble_bond_resume_ok_typed __xal_var_bond_45_active __xal_var_bond_45_epoch_45_eq __xal_var_peer_45_id_45_eq __xal_var_grant_45_eq __xal_var_key_45_slot_45_bound __xal_var_key_45_size __xal_var_hci_45_key_45_size __xal_var_sc_45_flag __xal_var_mitm_45_flag 1 __xal_var_entropy_45_ok __xal_var_rfkill __xal_var_quarantined) else false)) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false))

/-- Alien type: (caller_dom : Int) -> (held_v3 : Int) -> (tier : Int) -> (cred_kind : Int) -> (boot : Int) -> (live_boot : Int) -> (desktop_state : Int) -> (vault_state : Int) -> (lock_ep : Int) -> (live_lock_ep : Int) -> (vault_qstate : Int) -> (framed_ro : Int) -> (bond_id : Int) -> (receipt_ok : Int) -> (durable_committed : Int) -> (epoch_advanced : Int) -> (crypto_wiped : Int) -> (slots_refenced : Int) -> (op_owner_clear : Int) -> (revoke_queued_clear : Int) -> Bool -/
def os_whole_wl_v4_access_os_wc_wl4_ble_revoke_ok (__xal_var_caller_45_dom : AVal) (__xal_var_held_45_v3 : AVal) (__xal_var_tier : AVal) (__xal_var_cred_45_kind : AVal) (__xal_var_boot : AVal) (__xal_var_live_45_boot : AVal) (__xal_var_desktop_45_state : AVal) (__xal_var_vault_45_state : AVal) (__xal_var_lock_45_ep : AVal) (__xal_var_live_45_lock_45_ep : AVal) (__xal_var_vault_45_qstate : AVal) (__xal_var_framed_45_ro : AVal) (__xal_var_bond_45_id : AVal) (__xal_var_receipt_45_ok : AVal) (__xal_var_durable_45_committed : AVal) (__xal_var_epoch_45_advanced : AVal) (__xal_var_crypto_45_wiped : AVal) (__xal_var_slots_45_refenced : AVal) (__xal_var_op_45_owner_45_clear : AVal) (__xal_var_revoke_45_queued_45_clear : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_caller_45_dom) (aGuard (aIn61 __xal_var_held_45_v3) (aGuard (aIn61 __xal_var_tier) (aGuard (aIn61 __xal_var_cred_45_kind) (aGuard (aIn61 __xal_var_boot) (aGuard (aIn61 __xal_var_live_45_boot) (aGuard (aIn61 __xal_var_desktop_45_state) (aGuard (aIn61 __xal_var_vault_45_state) (aGuard (aIn61 __xal_var_lock_45_ep) (aGuard (aIn61 __xal_var_live_45_lock_45_ep) (aGuard (aIn61 __xal_var_vault_45_qstate) (aGuard (aIn61 __xal_var_framed_45_ro) (aGuard (aIn61 __xal_var_bond_45_id) (aGuard (aIn61 __xal_var_receipt_45_ok) (aGuard (aIn61 __xal_var_durable_45_committed) (aGuard (aIn61 __xal_var_epoch_45_advanced) (aGuard (aIn61 __xal_var_crypto_45_wiped) (aGuard (aIn61 __xal_var_slots_45_refenced) (aGuard (aIn61 __xal_var_op_45_owner_45_clear) (aGuard (aIn61 __xal_var_revoke_45_queued_45_clear) (if aTruth (aFxEq __xal_var_caller_45_dom os_net_wl_abi_dom_bled) then (if aTruth (os_whole_wl_v4_access_broker_held_ok_p __xal_var_held_45_v3 os_whole_access_wc_held_wl_ble_att) then (if aTruth (aFxEq __xal_var_cred_45_kind os_vault_ui_abi_vlt_kind_os_ble_bond) then (if aTruth (os_net_wl_v4_access_os_wl_v4_policy_v2_ok __xal_var_tier (AVal.int 2) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0)) then (if aTruth (os_vault_access_os_vlt_state_unlocked_ok __xal_var_boot __xal_var_live_45_boot __xal_var_desktop_45_state __xal_var_vault_45_state __xal_var_lock_45_ep __xal_var_live_45_lock_45_ep __xal_var_vault_45_qstate __xal_var_framed_45_ro) then (os_net_wl_v4_access_os_wl_v4_bond_revoke_ok __xal_var_bond_45_id __xal_var_receipt_45_ok __xal_var_durable_45_committed __xal_var_epoch_45_advanced __xal_var_crypto_45_wiped __xal_var_slots_45_refenced __xal_var_op_45_owner_45_clear __xal_var_revoke_45_queued_45_clear) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))))))))))))))

def os_whole_wl_v4_access_os_wc_wl4_ble_revoke_ok_typed (__xal_var_caller_45_dom : Int) (__xal_var_held_45_v3 : Int) (__xal_var_tier : Int) (__xal_var_cred_45_kind : Int) (__xal_var_boot : Int) (__xal_var_live_45_boot : Int) (__xal_var_desktop_45_state : Int) (__xal_var_vault_45_state : Int) (__xal_var_lock_45_ep : Int) (__xal_var_live_45_lock_45_ep : Int) (__xal_var_vault_45_qstate : Int) (__xal_var_framed_45_ro : Int) (__xal_var_bond_45_id : Int) (__xal_var_receipt_45_ok : Int) (__xal_var_durable_45_committed : Int) (__xal_var_epoch_45_advanced : Int) (__xal_var_crypto_45_wiped : Int) (__xal_var_slots_45_refenced : Int) (__xal_var_op_45_owner_45_clear : Int) (__xal_var_revoke_45_queued_45_clear : Int) : Bool :=
  (if _h : (aFxWrap __xal_var_caller_45_dom) = (aFxWrap os_net_wl_abi_dom_bled_typed) then (if _h : (os_whole_wl_v4_access_broker_held_ok_p_typed __xal_var_held_45_v3 os_whole_access_wc_held_wl_ble_att_typed) then (if _h : (aFxWrap __xal_var_cred_45_kind) = (aFxWrap os_vault_ui_abi_vlt_kind_os_ble_bond_typed) then (if _h : (os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed __xal_var_tier 2 0 0 1 0 0 0) then (if _h : (os_vault_access_os_vlt_state_unlocked_ok_typed __xal_var_boot __xal_var_live_45_boot __xal_var_desktop_45_state __xal_var_vault_45_state __xal_var_lock_45_ep __xal_var_live_45_lock_45_ep __xal_var_vault_45_qstate __xal_var_framed_45_ro) then (os_net_wl_v4_access_os_wl_v4_bond_revoke_ok_typed __xal_var_bond_45_id __xal_var_receipt_45_ok __xal_var_durable_45_committed __xal_var_epoch_45_advanced __xal_var_crypto_45_wiped __xal_var_slots_45_refenced __xal_var_op_45_owner_45_clear __xal_var_revoke_45_queued_45_clear) else false) else false) else false) else false) else false)

/-- Alien type: (caller_dom : Int) -> (held_v3 : Int) -> (tier : Int) -> (prev_akm : Int) -> (roam_akm : Int) -> (pw_cipher : Int) -> (grp_cipher : Int) -> (bip_cipher : Int) -> (mfpr : Int) -> (mfpc : Int) -> (mdid : Int) -> (mdid_eq : Int) -> (r0kh_id_nonzero : Int) -> (r0kh_id_eq : Int) -> (r1kh_id_nonzero : Int) -> (target_bssid_eq : Int) -> (rsne_match : Int) -> (ft_mic_ok : Int) -> (fresh_snonce : Int) -> (fresh_anonce : Int) -> (snonce_ne_anonce : Int) -> (pmk_r1_slot_bound : Int) -> (target_gtk_kde_ok : Int) -> (target_igtk_kde_ok : Int) -> (qual_no_fw_roam : Int) -> (qual_ft_tx_flush : Int) -> (key_kind : Int) -> (key_bytes : Int) -> (key_nonzero : Int) -> (already_installed : Int) -> (key_rsc_valid : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_whole_wl_v4_access_os_wc_wl4_ft_roam_ok (__xal_var_caller_45_dom : AVal) (__xal_var_held_45_v3 : AVal) (__xal_var_tier : AVal) (__xal_var_prev_45_akm : AVal) (__xal_var_roam_45_akm : AVal) (__xal_var_pw_45_cipher : AVal) (__xal_var_grp_45_cipher : AVal) (__xal_var_bip_45_cipher : AVal) (__xal_var_mfpr : AVal) (__xal_var_mfpc : AVal) (__xal_var_mdid : AVal) (__xal_var_mdid_45_eq : AVal) (__xal_var_r0kh_45_id_45_nonzero : AVal) (__xal_var_r0kh_45_id_45_eq : AVal) (__xal_var_r1kh_45_id_45_nonzero : AVal) (__xal_var_target_45_bssid_45_eq : AVal) (__xal_var_rsne_45_match : AVal) (__xal_var_ft_45_mic_45_ok : AVal) (__xal_var_fresh_45_snonce : AVal) (__xal_var_fresh_45_anonce : AVal) (__xal_var_snonce_45_ne_45_anonce : AVal) (__xal_var_pmk_45_r1_45_slot_45_bound : AVal) (__xal_var_target_45_gtk_45_kde_45_ok : AVal) (__xal_var_target_45_igtk_45_kde_45_ok : AVal) (__xal_var_qual_45_no_45_fw_45_roam : AVal) (__xal_var_qual_45_ft_45_tx_45_flush : AVal) (__xal_var_key_45_kind : AVal) (__xal_var_key_45_bytes : AVal) (__xal_var_key_45_nonzero : AVal) (__xal_var_already_45_installed : AVal) (__xal_var_key_45_rsc_45_valid : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_caller_45_dom) (aGuard (aIn61 __xal_var_held_45_v3) (aGuard (aIn61 __xal_var_tier) (aGuard (aIn61 __xal_var_prev_45_akm) (aGuard (aIn61 __xal_var_roam_45_akm) (aGuard (aIn61 __xal_var_pw_45_cipher) (aGuard (aIn61 __xal_var_grp_45_cipher) (aGuard (aIn61 __xal_var_bip_45_cipher) (aGuard (aIn61 __xal_var_mfpr) (aGuard (aIn61 __xal_var_mfpc) (aGuard (aIn61 __xal_var_mdid) (aGuard (aIn61 __xal_var_mdid_45_eq) (aGuard (aIn61 __xal_var_r0kh_45_id_45_nonzero) (aGuard (aIn61 __xal_var_r0kh_45_id_45_eq) (aGuard (aIn61 __xal_var_r1kh_45_id_45_nonzero) (aGuard (aIn61 __xal_var_target_45_bssid_45_eq) (aGuard (aIn61 __xal_var_rsne_45_match) (aGuard (aIn61 __xal_var_ft_45_mic_45_ok) (aGuard (aIn61 __xal_var_fresh_45_snonce) (aGuard (aIn61 __xal_var_fresh_45_anonce) (aGuard (aIn61 __xal_var_snonce_45_ne_45_anonce) (aGuard (aIn61 __xal_var_pmk_45_r1_45_slot_45_bound) (aGuard (aIn61 __xal_var_target_45_gtk_45_kde_45_ok) (aGuard (aIn61 __xal_var_target_45_igtk_45_kde_45_ok) (aGuard (aIn61 __xal_var_qual_45_no_45_fw_45_roam) (aGuard (aIn61 __xal_var_qual_45_ft_45_tx_45_flush) (aGuard (aIn61 __xal_var_key_45_kind) (aGuard (aIn61 __xal_var_key_45_bytes) (aGuard (aIn61 __xal_var_key_45_nonzero) (aGuard (aIn61 __xal_var_already_45_installed) (aGuard (aIn61 __xal_var_key_45_rsc_45_valid) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (aFxEq __xal_var_caller_45_dom os_net_wl_abi_dom_wland) then (if aTruth (os_whole_wl_v4_access_broker_held_ok_p __xal_var_held_45_v3 os_whole_access_wc_held_wl_radio) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (if aTruth (aFxEq __xal_var_quarantined (AVal.int 0)) then (if aTruth (os_net_wl_v4_access_os_wl_v4_policy_v2_ok __xal_var_tier (AVal.int 2) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 0)) then (if aTruth (os_net_wl_v4_access_os_wl_v4_ft_roam_ok __xal_var_prev_45_akm __xal_var_roam_45_akm __xal_var_pw_45_cipher __xal_var_grp_45_cipher __xal_var_bip_45_cipher __xal_var_mfpr __xal_var_mfpc __xal_var_mdid __xal_var_mdid_45_eq __xal_var_r0kh_45_id_45_nonzero __xal_var_r0kh_45_id_45_eq __xal_var_r1kh_45_id_45_nonzero __xal_var_target_45_bssid_45_eq __xal_var_rsne_45_match __xal_var_ft_45_mic_45_ok __xal_var_fresh_45_snonce __xal_var_fresh_45_anonce __xal_var_snonce_45_ne_45_anonce __xal_var_pmk_45_r1_45_slot_45_bound __xal_var_target_45_gtk_45_kde_45_ok __xal_var_target_45_igtk_45_kde_45_ok __xal_var_qual_45_no_45_fw_45_roam __xal_var_qual_45_ft_45_tx_45_flush __xal_var_rfkill __xal_var_quarantined) then (os_net_wl_v4_access_os_wl_v4_key_install_ok __xal_var_key_45_kind __xal_var_key_45_bytes __xal_var_key_45_nonzero __xal_var_already_45_installed __xal_var_key_45_rsc_45_valid (AVal.int 1) __xal_var_rfkill __xal_var_quarantined (AVal.int 2) (AVal.int 2)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))))))))))))))))))))))))))))))))

def os_whole_wl_v4_access_os_wc_wl4_ft_roam_ok_typed (__xal_var_caller_45_dom : Int) (__xal_var_held_45_v3 : Int) (__xal_var_tier : Int) (__xal_var_prev_45_akm : Int) (__xal_var_roam_45_akm : Int) (__xal_var_pw_45_cipher : Int) (__xal_var_grp_45_cipher : Int) (__xal_var_bip_45_cipher : Int) (__xal_var_mfpr : Int) (__xal_var_mfpc : Int) (__xal_var_mdid : Int) (__xal_var_mdid_45_eq : Int) (__xal_var_r0kh_45_id_45_nonzero : Int) (__xal_var_r0kh_45_id_45_eq : Int) (__xal_var_r1kh_45_id_45_nonzero : Int) (__xal_var_target_45_bssid_45_eq : Int) (__xal_var_rsne_45_match : Int) (__xal_var_ft_45_mic_45_ok : Int) (__xal_var_fresh_45_snonce : Int) (__xal_var_fresh_45_anonce : Int) (__xal_var_snonce_45_ne_45_anonce : Int) (__xal_var_pmk_45_r1_45_slot_45_bound : Int) (__xal_var_target_45_gtk_45_kde_45_ok : Int) (__xal_var_target_45_igtk_45_kde_45_ok : Int) (__xal_var_qual_45_no_45_fw_45_roam : Int) (__xal_var_qual_45_ft_45_tx_45_flush : Int) (__xal_var_key_45_kind : Int) (__xal_var_key_45_bytes : Int) (__xal_var_key_45_nonzero : Int) (__xal_var_already_45_installed : Int) (__xal_var_key_45_rsc_45_valid : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  (if _h : (aFxWrap __xal_var_caller_45_dom) = (aFxWrap os_net_wl_abi_dom_wland_typed) then (if _h : (os_whole_wl_v4_access_broker_held_ok_p_typed __xal_var_held_45_v3 os_whole_access_wc_held_wl_radio_typed) then (if _h : (aFxWrap __xal_var_rfkill) = (aFxWrap 0) then (if _h : (aFxWrap __xal_var_quarantined) = (aFxWrap 0) then (if _h : (os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed __xal_var_tier 2 0 0 0 1 0 0) then (if _h : (os_net_wl_v4_access_os_wl_v4_ft_roam_ok_typed __xal_var_prev_45_akm __xal_var_roam_45_akm __xal_var_pw_45_cipher __xal_var_grp_45_cipher __xal_var_bip_45_cipher __xal_var_mfpr __xal_var_mfpc __xal_var_mdid __xal_var_mdid_45_eq __xal_var_r0kh_45_id_45_nonzero __xal_var_r0kh_45_id_45_eq __xal_var_r1kh_45_id_45_nonzero __xal_var_target_45_bssid_45_eq __xal_var_rsne_45_match __xal_var_ft_45_mic_45_ok __xal_var_fresh_45_snonce __xal_var_fresh_45_anonce __xal_var_snonce_45_ne_45_anonce __xal_var_pmk_45_r1_45_slot_45_bound __xal_var_target_45_gtk_45_kde_45_ok __xal_var_target_45_igtk_45_kde_45_ok __xal_var_qual_45_no_45_fw_45_roam __xal_var_qual_45_ft_45_tx_45_flush __xal_var_rfkill __xal_var_quarantined) then (os_net_wl_v4_access_os_wl_v4_key_install_ok_typed __xal_var_key_45_kind __xal_var_key_45_bytes __xal_var_key_45_nonzero __xal_var_already_45_installed __xal_var_key_45_rsc_45_valid 1 __xal_var_rfkill __xal_var_quarantined 2 2) else false) else false) else false) else false) else false) else false)

/-- Alien type: (caller_dom : Int) -> (held_v3 : Int) -> (tier : Int) -> (failover_enabled : Int) -> (unauth_backup : Int) -> (allow_failover_to_unauth : Int) -> (eff_zone : Int) -> (tls_mode : Int) -> (tls_engine_bound : Int) -> (resolver_count : Int) -> (dir_inbound_new : Int) -> (route_table_epoch_eq : Int) -> (failover_epoch_eq : Int) -> (old_conns_fenced : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_whole_wl_v4_access_os_wc_wl4_failover_ok (__xal_var_caller_45_dom : AVal) (__xal_var_held_45_v3 : AVal) (__xal_var_tier : AVal) (__xal_var_failover_45_enabled : AVal) (__xal_var_unauth_45_backup : AVal) (__xal_var_allow_45_failover_45_to_45_unauth : AVal) (__xal_var_eff_45_zone : AVal) (__xal_var_tls_45_mode : AVal) (__xal_var_tls_45_engine_45_bound : AVal) (__xal_var_resolver_45_count : AVal) (__xal_var_dir_45_inbound_45_new : AVal) (__xal_var_route_45_table_45_epoch_45_eq : AVal) (__xal_var_failover_45_epoch_45_eq : AVal) (__xal_var_old_45_conns_45_fenced : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_caller_45_dom) (aGuard (aIn61 __xal_var_held_45_v3) (aGuard (aIn61 __xal_var_tier) (aGuard (aIn61 __xal_var_failover_45_enabled) (aGuard (aIn61 __xal_var_unauth_45_backup) (aGuard (aIn61 __xal_var_allow_45_failover_45_to_45_unauth) (aGuard (aIn61 __xal_var_eff_45_zone) (aGuard (aIn61 __xal_var_tls_45_mode) (aGuard (aIn61 __xal_var_tls_45_engine_45_bound) (aGuard (aIn61 __xal_var_resolver_45_count) (aGuard (aIn61 __xal_var_dir_45_inbound_45_new) (aGuard (aIn61 __xal_var_route_45_table_45_epoch_45_eq) (aGuard (aIn61 __xal_var_failover_45_epoch_45_eq) (aGuard (aIn61 __xal_var_old_45_conns_45_fenced) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (let __xal_or := (aFxEq __xal_var_caller_45_dom os_net_wl_abi_dom_wland); if aTruth __xal_or then __xal_or else (aFxEq __xal_var_caller_45_dom os_net_wl_abi_dom_wwand)) then (if aTruth (os_whole_wl_v4_access_broker_held_ok_p __xal_var_held_45_v3 os_whole_access_wc_held_wl_radio) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (if aTruth (aFxEq __xal_var_quarantined (AVal.int 0)) then (if aTruth (os_net_wl_v4_access_os_wl_v4_policy_v2_ok __xal_var_tier (AVal.int 2) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1)) then (os_net_wl_v4_access_os_wl_v4_failover_route_ok __xal_var_failover_45_enabled __xal_var_unauth_45_backup __xal_var_allow_45_failover_45_to_45_unauth __xal_var_eff_45_zone __xal_var_tls_45_mode __xal_var_tls_45_engine_45_bound __xal_var_resolver_45_count __xal_var_dir_45_inbound_45_new __xal_var_route_45_table_45_epoch_45_eq __xal_var_failover_45_epoch_45_eq __xal_var_old_45_conns_45_fenced __xal_var_rfkill __xal_var_quarantined) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil)))))))))))))))))

def os_whole_wl_v4_access_os_wc_wl4_failover_ok_typed (__xal_var_caller_45_dom : Int) (__xal_var_held_45_v3 : Int) (__xal_var_tier : Int) (__xal_var_failover_45_enabled : Int) (__xal_var_unauth_45_backup : Int) (__xal_var_allow_45_failover_45_to_45_unauth : Int) (__xal_var_eff_45_zone : Int) (__xal_var_tls_45_mode : Int) (__xal_var_tls_45_engine_45_bound : Int) (__xal_var_resolver_45_count : Int) (__xal_var_dir_45_inbound_45_new : Int) (__xal_var_route_45_table_45_epoch_45_eq : Int) (__xal_var_failover_45_epoch_45_eq : Int) (__xal_var_old_45_conns_45_fenced : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  (if _h : (if _h : (aFxWrap __xal_var_caller_45_dom) = (aFxWrap os_net_wl_abi_dom_wland_typed) then true else (decide ((aFxWrap __xal_var_caller_45_dom) = (aFxWrap os_net_wl_abi_dom_wwand_typed)))) then (if _h : (os_whole_wl_v4_access_broker_held_ok_p_typed __xal_var_held_45_v3 os_whole_access_wc_held_wl_radio_typed) then (if _h : (aFxWrap __xal_var_rfkill) = (aFxWrap 0) then (if _h : (aFxWrap __xal_var_quarantined) = (aFxWrap 0) then (if _h : (os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed __xal_var_tier 2 0 0 0 0 0 1) then (os_net_wl_v4_access_os_wl_v4_failover_route_ok_typed __xal_var_failover_45_enabled __xal_var_unauth_45_backup __xal_var_allow_45_failover_45_to_45_unauth __xal_var_eff_45_zone __xal_var_tls_45_mode __xal_var_tls_45_engine_45_bound __xal_var_resolver_45_count __xal_var_dir_45_inbound_45_new __xal_var_route_45_table_45_epoch_45_eq __xal_var_failover_45_epoch_45_eq __xal_var_old_45_conns_45_fenced __xal_var_rfkill __xal_var_quarantined) else false) else false) else false) else false) else false)

/-- Alien type: (caller_dom : Int) -> (held_v3 : Int) -> (tier : Int) -> (owe_unauth_ap : Int) -> (has_v4 : Int) -> (has_v6 : Int) -> (gw_on_link : Int) -> (gw_mac_pinned : Int) -> (src_mac_is_pinned_gw : Int) -> (is_group_addr : Int) -> (eff_zone : Int) -> (tls_mode : Int) -> (tls_engine_bound : Int) -> (resolver_count : Int) -> (dir_inbound_new : Int) -> (rfkill : Int) -> (quarantined : Int) -> Bool -/
def os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok (__xal_var_caller_45_dom : AVal) (__xal_var_held_45_v3 : AVal) (__xal_var_tier : AVal) (__xal_var_owe_45_unauth_45_ap : AVal) (__xal_var_has_45_v4 : AVal) (__xal_var_has_45_v6 : AVal) (__xal_var_gw_45_on_45_link : AVal) (__xal_var_gw_45_mac_45_pinned : AVal) (__xal_var_src_45_mac_45_is_45_pinned_45_gw : AVal) (__xal_var_is_45_group_45_addr : AVal) (__xal_var_eff_45_zone : AVal) (__xal_var_tls_45_mode : AVal) (__xal_var_tls_45_engine_45_bound : AVal) (__xal_var_resolver_45_count : AVal) (__xal_var_dir_45_inbound_45_new : AVal) (__xal_var_rfkill : AVal) (__xal_var_quarantined : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_caller_45_dom) (aGuard (aIn61 __xal_var_held_45_v3) (aGuard (aIn61 __xal_var_tier) (aGuard (aIn61 __xal_var_owe_45_unauth_45_ap) (aGuard (aIn61 __xal_var_has_45_v4) (aGuard (aIn61 __xal_var_has_45_v6) (aGuard (aIn61 __xal_var_gw_45_on_45_link) (aGuard (aIn61 __xal_var_gw_45_mac_45_pinned) (aGuard (aIn61 __xal_var_src_45_mac_45_is_45_pinned_45_gw) (aGuard (aIn61 __xal_var_is_45_group_45_addr) (aGuard (aIn61 __xal_var_eff_45_zone) (aGuard (aIn61 __xal_var_tls_45_mode) (aGuard (aIn61 __xal_var_tls_45_engine_45_bound) (aGuard (aIn61 __xal_var_resolver_45_count) (aGuard (aIn61 __xal_var_dir_45_inbound_45_new) (aGuard (aIn61 __xal_var_rfkill) (aGuard (aIn61 __xal_var_quarantined) (if aTruth (aFxEq __xal_var_caller_45_dom os_net_wl_abi_dom_wland) then (if aTruth (os_whole_wl_v4_access_broker_held_ok_p __xal_var_held_45_v3 os_whole_access_wc_held_wl_radio) then (if aTruth (aFxEq __xal_var_rfkill (AVal.int 0)) then (if aTruth (aFxEq __xal_var_quarantined (AVal.int 0)) then (if aTruth (os_net_wl_v4_access_os_wl_v4_policy_v2_ok __xal_var_tier (AVal.int 2) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0)) then (os_net_wl_v4_access_os_wl_v4_owe_v4_ok __xal_var_owe_45_unauth_45_ap __xal_var_has_45_v4 __xal_var_has_45_v6 __xal_var_gw_45_on_45_link __xal_var_gw_45_mac_45_pinned __xal_var_src_45_mac_45_is_45_pinned_45_gw __xal_var_is_45_group_45_addr __xal_var_eff_45_zone __xal_var_tls_45_mode __xal_var_tls_45_engine_45_bound __xal_var_resolver_45_count __xal_var_dir_45_inbound_45_new __xal_var_rfkill __xal_var_quarantined) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))))))))))))))))

def os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed (__xal_var_caller_45_dom : Int) (__xal_var_held_45_v3 : Int) (__xal_var_tier : Int) (__xal_var_owe_45_unauth_45_ap : Int) (__xal_var_has_45_v4 : Int) (__xal_var_has_45_v6 : Int) (__xal_var_gw_45_on_45_link : Int) (__xal_var_gw_45_mac_45_pinned : Int) (__xal_var_src_45_mac_45_is_45_pinned_45_gw : Int) (__xal_var_is_45_group_45_addr : Int) (__xal_var_eff_45_zone : Int) (__xal_var_tls_45_mode : Int) (__xal_var_tls_45_engine_45_bound : Int) (__xal_var_resolver_45_count : Int) (__xal_var_dir_45_inbound_45_new : Int) (__xal_var_rfkill : Int) (__xal_var_quarantined : Int) : Bool :=
  (if _h : (aFxWrap __xal_var_caller_45_dom) = (aFxWrap os_net_wl_abi_dom_wland_typed) then (if _h : (os_whole_wl_v4_access_broker_held_ok_p_typed __xal_var_held_45_v3 os_whole_access_wc_held_wl_radio_typed) then (if _h : (aFxWrap __xal_var_rfkill) = (aFxWrap 0) then (if _h : (aFxWrap __xal_var_quarantined) = (aFxWrap 0) then (if _h : (os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed __xal_var_tier 2 0 0 0 0 1 0) then (os_net_wl_v4_access_os_wl_v4_owe_v4_ok_typed __xal_var_owe_45_unauth_45_ap __xal_var_has_45_v4 __xal_var_has_45_v6 __xal_var_gw_45_on_45_link __xal_var_gw_45_mac_45_pinned __xal_var_src_45_mac_45_is_45_pinned_45_gw __xal_var_is_45_group_45_addr __xal_var_eff_45_zone __xal_var_tls_45_mode __xal_var_tls_45_engine_45_bound __xal_var_resolver_45_count __xal_var_dir_45_inbound_45_new __xal_var_rfkill __xal_var_quarantined) else false) else false) else false) else false) else false)

end OsNetWlV4CompExtracted
