;;; Freestanding Typed Alien-S T0 4-root leaf inventory (Section 3.1 / 4 Layer-1 T0 audit).
;;; Mirrors embedded_min.aln's 4 Proven Access roots (os-acc-chain-alive, os-acc-hwm-next,
;;; os-acc-entry-visible-core, os-acc-fs-allowed-core) in pure Typed Alien-S with zero libc,
;;; zero heap allocation, zero constant pool, and zero managed runtime imports.

;; Root 1 (os-acc-chain-alive): active == 1 /\ anc_alive == 1 /\ cap_boot == live_boot /\ cap_owner == caller_dom
(def t0_chain_alive ((active i64) (anc_alive i64) (cap_boot i64) (live_boot i64) (cap_owner i64) (caller_dom i64)) -> i64
  (if (and (= active 1) (= anc_alive 1) (= cap_boot live_boot) (= cap_owner caller_dom))
    (return 1))
  (return 0))

;; Root 2 (os-acc-hwm-next): monotonic provenance join packed as hwm | (fhwm << 4) | (sinks << 8),
;; rejecting out-of-range classes/sinks/foreign flag with -1 matching lib/os/access.aln:os-acc-hwm-next.
(def t0_hwm_next ((cur_hwm i64) (cur_fhwm i64) (cur_sinks i64) (obj_cls i64) (obj_foreign i64) (eff_sinks i64)) -> i64
  (if (or (< cur_hwm 0) (> cur_hwm 3) (< cur_fhwm 0) (> cur_fhwm 3)
          (< obj_cls 0) (> obj_cls 3) (< cur_sinks 0) (> cur_sinks 63)
          (< eff_sinks 0) (> eff_sinks 63) (and (!= obj_foreign 0) (!= obj_foreign 1)))
    (return -1))
  (let ((nhwm i64 cur_hwm)
        (nfhwm i64 cur_fhwm)
        (nsinks i64 (bit-and cur_sinks eff_sinks)))
    (if (> obj_cls nhwm) (set! nhwm obj_cls))
    (if (and (= obj_foreign 1) (> obj_cls nfhwm)) (set! nfhwm obj_cls))
    (return (bit-or (bit-or (bit-and nhwm 15) (shl (bit-and nfhwm 15) 4)) (shl (bit-and nsinks 63) 8)))))

;; Root 3 (os-acc-entry-visible-core): non-deleted, space match, type mask & class ceiling
(def t0_entry_visible_core ((deleted i64) (cap_space i64) (obj_space i64) (cap_types i64) (obj_type_bit i64) (max_cls i64)) -> i64
  (if (and (= deleted 0) (= cap_space obj_space) (= (bit-and cap_types obj_type_bit) obj_type_bit) (<= max_cls 3))
    (return 1))
  (return 0))

;; Root 4 (os-acc-fs-allowed-core): lifecycle + op bit + sink confinement + class bound
(def t0_fs_allowed_core ((alive i64) (cap_ops i64) (req_op i64) (cap_sinks i64) (obj_cls i64) (cap_max_cls i64)) -> i64
  (if (and (= alive 1) (= (bit-and cap_ops req_op) req_op) (> (bit-and cap_sinks 63) 0) (<= obj_cls cap_max_cls))
    (return 1))
  (return 0))
