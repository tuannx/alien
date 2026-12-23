-- @alien-proof: extracted
/-
  OsNetAccessObligations: the N19 relational-clause obligations of the AlienNet decision kernel. For every
  boolean decision root, one lemma per clause of its Appendix A.7 right column proves that the root returning
  true implies the clause (redirect_step is covered by N9; zone_v4 and zone_v6 have no relational clauses).
  The machine-readable clause list is bench/verify/os/n19_clauses.txt. The Obl_ theorems restate the headline
  theorems and witnesses of OsNetAccessSafety at their exact types, so any weakening there fails here.
  The Redundant_ lemmas prove every guard on the Section 3.5 item 5 exemption list semantically redundant.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsNetAccessExtracted
import OsNetAccessSafety
open AlienPrelude

namespace OsNetAccessObligations

open OsNetAccessExtracted
open OsNetAccessSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h0 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h0 = 31 <-> 0 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have := E.2.2.1; have := E.2.2.2.1; clear E; omega

/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h1 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h1 = 31 <-> 1 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have := E.2.2.2.2.1; have := E.2.2.2.2.2.1; clear E; omega

/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h2 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h2 = 31 <-> 2 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have := E.2.2.2.2.2.2.1; have := E.2.2.2.2.2.2.2.1; clear E; omega

/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h3 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h3 = 31 <-> 3 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have := E.2.2.2.2.2.2.2.2.1; have := E.2.2.2.2.2.2.2.2.2.1; clear E; omega

/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h4 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h4 = 31 <-> 4 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have := E1.1; have := E1.2.1; clear E E1; omega

/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h5 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h5 = 31 <-> 5 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have := E1.2.2.1; have := E1.2.2.2.1; clear E E1; omega

/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h6 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h6 = 31 <-> 6 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have := E1.2.2.2.2.1; have := E1.2.2.2.2.2.1; clear E E1; omega

/-- N19 clause of os-net-chain-alive (Appendix A.7 right column). -/
theorem N19_chain_alive_h7 :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h7 = 31 <-> 7 < depth) := by
  intro _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9 hok
  have E := (chain_iff g1 g2 g3 g4 g5 g6 g7 g8 g9).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have := E1.2.2.2.2.2.2.1; have := E1.2.2.2.2.2.2.2; clear E E1; omega

/-- N19 clause of os-net-prov-ok (Appendix A.7 right column). -/
theorem N19_prov_ok_hwm_sink :
    forall (dom_hwm dom_fhwm dom_sinks req_sink : Int), inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 req_sink ->
      os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks req_sink = true ->
        (dom_hwm = 2 -> req_sink = 8) := by
  intro _ _ _ _ h1 h2 h3 h4 hok
  have E := (provk_iff h1 h2 h3 h4).mp hok
  exact E.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-prov-ok (Appendix A.7 right column). -/
theorem N19_prov_ok_ceiling :
    forall (dom_hwm dom_fhwm dom_sinks req_sink : Int), inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 req_sink ->
      os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks req_sink = true ->
        aFxAndInt dom_sinks req_sink = req_sink := by
  intro _ _ _ _ h1 h2 h3 h4 hok
  have E := (provk_iff h1 h2 h3 h4).mp hok
  exact E.2.2.2.2.2.2.2.2

/-- N19 clause of os-net-zone-ok (Appendix A.7 right column). -/
theorem N19_zone_ok_bit :
    forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted ->
        inFix61 lo_dev ->
      os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed zone) = os_net_access_os_net_zone_bit_typed
            zone := by
  intro _ _ _ _ h1 h2 h3 h4 hok
  have E := (zonek_iff h1 h2 h3 h4).mp hok
  exact E.2.2.2.2.2.2.1

/-- N19 clause of os-net-zone-ok (Appendix A.7 right column). -/
theorem N19_zone_ok_loopback :
    forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted ->
        inFix61 lo_dev ->
      os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev = true ->
        (zone = 1 -> lo_dev = 1 /\ untrusted = 0) := by
  intro _ _ _ _ h1 h2 h3 h4 hok
  have E := (zonek_iff h1 h2 h3 h4).mp hok
  exact E.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-zone-ok (Appendix A.7 right column). -/
theorem N19_zone_ok_lan :
    forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted ->
        inFix61 lo_dev ->
      os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev = true ->
        (zone = 2 -> untrusted = 0) := by
  intro _ _ _ _ h1 h2 h3 h4 hok
  have E := (zonek_iff h1 h2 h3 h4).mp hok
  exact E.2.2.2.2.2.2.2.2

/-- N19 clause of os-net-cap-live-nq-p (Appendix A.7 right column). -/
theorem N19_cap_live_nq_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int), inFix61 cap_active -> inFix61 anc_alive
        -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen
        -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
      os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hok
  have E := (livenqk_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-cap-live-nq-p (Appendix A.7 right column). -/
theorem N19_cap_live_nq_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int), inFix61 cap_active -> inFix61 anc_alive
        -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen
        -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
      os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hok
  have E := (livenqk_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2

/-- N19 clause of os-net-cap-live-p (Appendix A.7 right column). -/
theorem N19_cap_live_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
      os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined =
          true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hok
  have E := (livek_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-cap-live-p (Appendix A.7 right column). -/
theorem N19_cap_live_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
      os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined =
          true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hok
  have E := (livek_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-quota-admit (Appendix A.7 right column). -/
theorem N19_quota_admit_cur :
    forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->
      os_net_access_os_net_quota_admit_typed cur delta limit = true ->
        cur <= limit := by
  intro _ _ _ h1 h2 h3 hok
  have E := (quotak_iff h1 h2 h3).mp hok
  exact E.2.2.2.2.2.2.1

/-- N19 clause of os-net-quota-admit (Appendix A.7 right column). -/
theorem N19_quota_admit_delta :
    forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->
      os_net_access_os_net_quota_admit_typed cur delta limit = true ->
        delta <= limit - cur := by
  intro _ _ _ h1 h2 h3 hok
  have E := (quotak_iff h1 h2 h3).mp hok
  exact E.2.2.2.2.2.2.2

/-- N19 clause of os-net-chunk-admit (Appendix A.7 right column). -/
theorem N19_chunk_admit_cur :
    forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->
      os_net_access_os_net_chunk_admit_typed cur len limit = true ->
        cur <= limit := by
  intro _ _ _ h1 h2 h3 hok
  have E := (chunkk_iff h1 h2 h3).mp hok
  exact E.2.2.2.2.1

/-- N19 clause of os-net-chunk-admit (Appendix A.7 right column). -/
theorem N19_chunk_admit_len :
    forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->
      os_net_access_os_net_chunk_admit_typed cur len limit = true ->
        len <= limit - cur := by
  intro _ _ _ h1 h2 h3 hok
  have E := (chunkk_iff h1 h2 h3).mp hok
  exact E.2.2.2.2.2.2.2

/-- N19 clause of os-net-flow-pair-ok (Appendix A.7 right column). -/
theorem N19_flow_pair_ok_size :
    forall (fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes
        flow_method path_match max_redirects : Int), inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61
        fs_cid_pinned -> inFix61 fs_req_sink -> inFix61 net_req_sink -> inFix61 req_scheme -> inFix61 obj_size
        -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61 path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink
          req_scheme obj_size max_req_bytes flow_method path_match max_redirects = true ->
        obj_size <= max_req_bytes := by
  intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hok
  have E := (pair_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact E1.2.2.1

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_ops :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        aFxAndInt cap_ops req_op = req_op := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.1

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_untrusted :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (dom_untrusted = 1 -> aFxAndInt cap_flags 4 = 4 /\ req_op = 1 /\ cap_tls >= 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have := E3.2.2.2.2.2.2.2.2.2.1; have := E4.2.2.2.2.2.2.2.2.2.1; clear E E3 E4; omega

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_scheme_class :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        ((cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\ (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f46 := E4.2.2.2.2.2.2.1; have f47 := E4.2.2.2.2.2.2.2.1; clear E E4
  exact (And.intro f46 (fun h => f47 (by omega)))

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_scheme :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        aFxAndInt cap_schemes req_scheme = req_scheme := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_port :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E5.1; have := E5.2.1; have := E5.2.2.1; have := E5.2.2.2.1; clear E E5; omega

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_host_ip :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E5.2.2.2.2.2.2.1; clear E E5; omega

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_query_sink :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (needs_query = 1 -> aFxAndInt cap_sinks 16 = 16) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E5.2.2.2.2.2.2.2.1; clear E E5; omega

/-- N19 clause of os-net-resolve-allowed-core (Appendix A.7 right column). -/
theorem N19_resolve_query_prov :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (needs_query = 1 -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks 16 = true) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f57 := E5.2.2.2.2.2.2.2.1; clear E E5; intro h
  exact f57.elim (fun q => absurd q (by omega)) (fun q => (prov_iff h17 h18 h19 fix16).mpr (And.intro q.2.1 (And.intro
    q.2.2.1 (And.intro q.2.2.2.1 (And.intro q.2.2.2.2.1 (And.intro q.2.2.2.2.2.1 (And.intro q.2.2.2.2.2.2.1 (And.intro
    (Or.inr rfl) (And.intro (fun e => absurd e q.2.2.2.2.2.2.2.1) q.2.2.2.2.2.2.2.2)))))))))

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_ops :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        aFxAndInt cap_ops req_op = req_op := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_untrusted :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (dom_untrusted = 1 -> aFxAndInt cap_flags 4 = 4 /\ req_op = 1 /\ cap_tls >= 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E5 := E3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E3.2.2.1; have := E5.2.2.2.2.2.2.2.2.2.1; clear E E3 E5; omega

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_scheme_class :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        ((cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\ (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have f39 := E3.2.2.2.2.2.2.2.2.2.1; have f40 := E4.1; clear E E3 E4; exact (And.intro f39 (fun h => f40 (by omega)))

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_scheme :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        aFxAndInt cap_schemes req_scheme = req_scheme := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2.1

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_port :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E4.2.2.1; have := E4.2.2.2.1; have := E4.2.2.2.2.1; have := E4.2.2.2.2.2.1; clear E E4; omega

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_host_ip :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E4.2.2.2.2.2.2.2.2.1; clear E E4; omega

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_zone_ok :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        os_net_access_os_net_zone_ok_typed req_zone cap_zones dom_untrusted lo_dev = true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E5 := E4.2.2.2.2.2.2.2.2.2.2
  exact (zone_ok_iff h32 h24 h16 h35).mpr (And.intro E4.2.2.2.2.2.2.2.2.2.1 (And.intro E5.1 (And.intro E5.2.1 (And.intro
    E5.2.2.1 (And.intro E5.2.2.2.1 (And.intro E5.2.2.2.2.1 (And.intro E5.2.2.2.2.2.1 (And.intro E5.2.2.2.2.2.2.1
    E5.2.2.2.2.2.2.2.1))))))))

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_plaintext_zone :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (req_scheme >= 8 -> req_zone = 1 \/ req_zone = 2) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E5.2.2.2.2.2.2.2.2.1; clear E E5; omega

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_untrusted_public :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (dom_untrusted = 1 -> req_zone = 3) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E5.2.2.2.2.2.2.2.2.2.1; clear E E5; omega

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_zone_sink :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E6 := E5.2.2.2.2.2.2.2.2.2.2
  exact E6.1

/-- N19 clause of os-net-dial-allowed-core (Appendix A.7 right column). -/
theorem N19_dial_prov :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks (os_net_access_os_net_zone_sink_typed
            req_zone) = true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E6 := E5.2.2.2.2.2.2.2.2.2.2
  exact (prov_iff h17 h18 h19 (zs_fix _)).mpr (And.intro E6.2.1 (And.intro E6.2.2.1 (And.intro E6.2.2.2.1 (And.intro
    E6.2.2.2.2.1 (And.intro E6.2.2.2.2.2.1 (And.intro E6.2.2.2.2.2.2.1 (And.intro E6.2.2.2.2.2.2.2.1 (And.intro
    E6.2.2.2.2.2.2.2.2.1 E6.2.2.2.2.2.2.2.2.2.1))))))))

/-- N19 clause of os-net-flow-allowed-core (Appendix A.7 right column). -/
theorem N19_flow_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-flow-allowed-core (Appendix A.7 right column). -/
theorem N19_flow_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-flow-allowed-core (Appendix A.7 right column). -/
theorem N19_flow_port :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E4.2.1; have := E4.2.2.1; have := E4.2.2.2.1; have := E4.2.2.2.2.1; clear E E4; omega

/-- N19 clause of os-net-flow-allowed-core (Appendix A.7 right column). -/
theorem N19_flow_host_ip :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (host_ip = 1 -> cap_tls = 3) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap_tls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
    h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36
    h37 h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have E7 := E4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f34 := E3.2.2.2.2.1; have f35 := E3.2.2.2.2.2.1; have f38 := E3.2.2.2.2.2.2.2.2.1; have f40 := E4.1
  have := E4.2.2.2.2.2.2.2.1; have f79 := E7.2.2.2.2.2.2.2.2.2.1; clear E E3 E4 E7; rw [f79] at f40
  have hne : Ne cap_tls 0 := fun h0 => (scheme1_cases f34 f35 f40).1 (f38 h0); omega

/-- N19 clause of os-net-flow-allowed-core (Appendix A.7 right column). -/
theorem N19_flow_zone_bit :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E5.2.2.2.2.1

/-- N19 clause of os-net-flow-allowed-core (Appendix A.7 right column). -/
theorem N19_flow_ceiling :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        aFxAndInt dom_sinks 16 = 16 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E6 := E5.2.2.2.2.2.2.2.2.2.2; have E7 := E6.2.2.2.2.2.2.2.2.2.2
  have f68 := E6.2.2.2.2.2.2.2.2.1; have f77 := E7.2.2.2.2.2.2.2.1; clear E E5 E6 E7; rw [f77] at f68; exact f68

/-- N19 clause of os-net-flow-allowed-core (Appendix A.7 right column). -/
theorem N19_flow_size :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        obj_size <= max_req_bytes := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E8 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E8.2.2.2.2.1

/-- N19 clause of os-net-session-ok (Appendix A.7 right column). -/
theorem N19_session_plain :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 0 -> req_scheme >= 8 /\ tls_ver = 0 /\ kex_policy = 0) := by
  intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hok
  have E := (session_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact E1.1

/-- N19 clause of os-net-session-ok (Appendix A.7 right column). -/
theorem N19_session_tls :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls >= 1 -> req_scheme < 8 /\ tls_ver = 13 /\ resumed = 0 /\ alpn_ok = 1 /\ (kex_policy = 0 \/
            kex_hybrid = 1)) := by
  intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hok
  have E := (session_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have f11 := E1.2; clear E E1; intro h; have g := f11 (by omega)
  exact (And.intro g.1 (And.intro g.2.1 (And.intro g.2.2.1 (And.intro g.2.2.2.1 g.2.2.2.2.1))))

/-- N19 clause of os-net-session-ok (Appendix A.7 right column). -/
theorem N19_session_mode1 :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 1 -> chain_ok = 1 /\ san_ok = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hok
  have E := (session_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have f11 := E1.2; clear E E1; intro h; exact (f11 (by omega)).2.2.2.2.2.1 h

/-- N19 clause of os-net-session-ok (Appendix A.7 right column). -/
theorem N19_session_mode2 :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 2 -> chain_ok = 1 /\ san_ok = 1 /\ pin_ok = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hok
  have E := (session_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have f11 := E1.2; clear E E1; intro h; exact ((f11 (by omega)).2.2.2.2.2.2 (by omega)).1 h

/-- N19 clause of os-net-session-ok (Appendix A.7 right column). -/
theorem N19_session_mode3 :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 3 -> pin_ok = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hok
  have E := (session_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  have f11 := E1.2; clear E E1; intro h; exact ((f11 (by omega)).2.2.2.2.2.2 (by omega)).2 (by omega)

/-- N19 clause of os-net-stream-live-p (Appendix A.7 right column). -/
theorem N19_stream_live_alive :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined :
        Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->
      os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined = true ->
        (s_oneshot = 1 \/ slot_active = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    hok
  have E := (streamk_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp hok
  exact E.2.2.2.1

/-- N19 clause of os-net-stream-live-p (Appendix A.7 right column). -/
theorem N19_stream_live_rel :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined :
        Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->
      os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined = true ->
        s_slot_ep = live_slot_ep /\ s_boot = live_boot /\ s_owner = caller_dom /\ s_gen = caller_gen /\
            s_net_ep = live_net_ep /\ s_ifc_ep = live_ifc_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    hok
  have E := (streamk_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.2.2.1 (And.intro E1.2.2.1 (And.intro E1.2.2.2.2.2.1
    (And.intro E1.2.2.2.2.2.2.2.2.1 E2.2.1)))))

/-- N19 clause of os-net-stream-live-p (Appendix A.7 right column). -/
theorem N19_stream_live_lease :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined :
        Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->
      os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined = true ->
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    hok
  have E := (streamk_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-tx-chunk-ok (Appendix A.7 right column). -/
theorem N19_tx_chunk_alive :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (s_oneshot = 1 \/ slot_active = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  exact E.2.2.2.1

/-- N19 clause of os-net-tx-chunk-ok (Appendix A.7 right column). -/
theorem N19_tx_chunk_rel :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        s_slot_ep = live_slot_ep /\ s_boot = live_boot /\ s_owner = caller_dom /\ s_gen = caller_gen /\
            s_net_ep = live_net_ep /\ s_ifc_ep = live_ifc_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.2.2.1 (And.intro E1.2.2.1 (And.intro E1.2.2.2.2.2.1
    (And.intro E1.2.2.2.2.2.2.2.2.1 E2.2.1)))))

/-- N19 clause of os-net-tx-chunk-ok (Appendix A.7 right column). -/
theorem N19_tx_chunk_lease :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-tx-chunk-ok (Appendix A.7 right column). -/
theorem N19_tx_chunk_hwm_sink :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (dom_hwm = 2 -> s_sink = 8) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-tx-chunk-ok (Appendix A.7 right column). -/
theorem N19_tx_chunk_ceiling :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        aFxAndInt dom_sinks s_sink = s_sink := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-tx-chunk-ok (Appendix A.7 right column). -/
theorem N19_tx_chunk_sent :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        bytes_sent <= max_bytes := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2.2.2.1

/-- N19 clause of os-net-tx-chunk-ok (Appendix A.7 right column). -/
theorem N19_tx_chunk_len :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        chunk_len <= max_bytes - bytes_sent := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2.2.2.2.2.2

/-- N19 clause of os-net-rx-chunk-ok (Appendix A.7 right column). -/
theorem N19_rx_chunk_alive :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        (s_oneshot = 1 \/ slot_active = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (rx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp hok
  exact E.2.2.2.1

/-- N19 clause of os-net-rx-chunk-ok (Appendix A.7 right column). -/
theorem N19_rx_chunk_rel :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        s_slot_ep = live_slot_ep /\ s_boot = live_boot /\ s_owner = caller_dom /\ s_gen = caller_gen /\
            s_net_ep = live_net_ep /\ s_ifc_ep = live_ifc_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (rx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.2.2.1 (And.intro E1.2.2.1 (And.intro E1.2.2.2.2.2.1
    (And.intro E1.2.2.2.2.2.2.2.2.1 E2.2.1)))))

/-- N19 clause of os-net-rx-chunk-ok (Appendix A.7 right column). -/
theorem N19_rx_chunk_lease :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (rx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-rx-chunk-ok (Appendix A.7 right column). -/
theorem N19_rx_chunk_recv :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        bytes_recv <= max_bytes := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (rx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-rx-chunk-ok (Appendix A.7 right column). -/
theorem N19_rx_chunk_len :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        chunk_len <= max_bytes - bytes_recv := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (rx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2

/-- N19 clause of os-net-listen-allowed-core (Appendix A.7 right column). -/
theorem N19_listen_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-listen-allowed-core (Appendix A.7 right column). -/
theorem N19_listen_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-listen-allowed-core (Appendix A.7 right column). -/
theorem N19_listen_scheme :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        aFxAndInt cap_schemes req_scheme = req_scheme := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-listen-allowed-core (Appendix A.7 right column). -/
theorem N19_listen_port :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have := E3.2.2.2.2.2.2.2.2.1; have := E3.2.2.2.2.2.2.2.2.2.1; have := E4.1; have := E4.2.1; clear E E3 E4; omega

/-- N19 clause of os-net-listen-allowed-core (Appendix A.7 right column). -/
theorem N19_listen_zone_bit :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-listen-allowed-core (Appendix A.7 right column). -/
theorem N19_listen_loopback :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        (bind_zone = 1 -> lo_dev = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-listen-allowed-core (Appendix A.7 right column). -/
theorem N19_listen_zone_sink :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E5.1

/-- N19 clause of os-net-accept-allowed-core (Appendix A.7 right column). -/
theorem N19_accept_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-accept-allowed-core (Appendix A.7 right column). -/
theorem N19_accept_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-accept-allowed-core (Appendix A.7 right column). -/
theorem N19_accept_zone_bit :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.1

/-- N19 clause of os-net-accept-allowed-core (Appendix A.7 right column). -/
theorem N19_accept_loopback :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        (peer_zone = 1 -> lo_dev = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.1

/-- N19 clause of os-net-accept-allowed-core (Appendix A.7 right column). -/
theorem N19_accept_zone_sink :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_rel :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_boot = live_boot /\ p_owner = caller_dom /\ p_gen = caller_gen /\ p_net_ep = live_net_ep /\
            p_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_lease :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_ops_subset :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_ops p_ops = c_ops := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E3.2.2.2.2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_meta_subset :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_meta p_meta = c_meta := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E4.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_sinks_subset :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_sinks p_sinks = c_sinks := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E5.2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_zones_subset :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_zones p_zones = c_zones := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E5.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_schemes_subset :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_schemes p_schemes = c_schemes := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E7 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E7.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_scheme_class :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        ((p_tls = 0 -> aFxAndInt p_schemes 7 = 0 /\ aFxAndInt c_schemes 7 = 0) /\ (p_tls >= 1 -> aFxAndInt
            p_schemes 56 = 0 /\ aFxAndInt c_schemes 56 = 0)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E6 := E5.2.2.2.2.2.2.2.2.2.2
  have f62 := E6.2.2.1; have f63 := E6.2.2.2.1; have f68 := E6.2.2.2.2.2.2.2.2.1; have f69 := E6.2.2.2.2.2.2.2.2.2.1
  clear E E5 E6
  exact (And.intro (fun h => (And.intro (f62 h) (f68 h))) (fun h => (And.intro (f63 (by omega)) (f69 (by omega)))))

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_sticky_untrusted :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (aFxAndInt p_flags 4 = 4 -> aFxAndInt c_flags 4 = 4) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E4.2.2.2.2.2.2.2.2.1; clear E E4; omega

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_oneshot_shape :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (aFxAndInt c_flags 1 = 1 -> c_meta = 0 /\ c_host_exact = 1 /\ c_ops = 1 /\ c_schemes = 1 /\ c_conns =
            1 /\ c_redir = 0) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f49 := E4.2.2.2.2.2.2.2.2.2.1; clear E E4; exact fun h => f49.elim (fun h0 => absurd h0 (by omega)) id

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_ports :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_pmin <= c_pmin /\ c_pmin <= c_pmax /\ c_pmax <= p_pmax := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E7 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E7.2.1; have := E7.2.2.1; have := E7.2.2.2.1; have := E7.2.2.2.2.1; have := E7.2.2.2.2.2.1; clear E E5 E7
  omega

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_conns :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_conns <= p_conns := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E7 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E7.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_redir :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_redir <= p_redir := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E8 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E8.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_req :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_req <= p_req := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E8 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E8.2.2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_resp :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_resp <= p_resp := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E8 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E8.2.2.2.2.2.2.2.1

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_lease_parent :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (p_lease > 0 -> 1 <= c_lease /\ c_lease <= p_lease) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E9 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E9.2.2.1; clear E E5 E9; omega

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_lease_now :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (c_lease > 0 -> now_ms <= c_lease) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E9 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E9.2.2.2.1; clear E E5 E9; omega

/-- N19 clause of os-net-derive-allowed-core (Appendix A.7 right column). -/
theorem N19_derive_untrusted_target :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (target_untrusted = 1 -> aFxAndInt c_flags 4 = 4 /\ c_meta = 0 /\ c_ops = 1 /\ c_zones = 4 /\ c_sinks
            = 16 /\ p_tls >= 1 /\ c_host_exact = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E9 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f96 := E9.2.2.2.2.2.2; clear E E5 E9; exact fun h => f96.elim (fun h0 => absurd h0 (by omega)) id

/-- N19 clause of os-net-revoke-allowed-core (Appendix A.7 right column). -/
theorem N19_revoke_authority :
    forall (caller_dom caller_live slot_owner anc_revoker : Int), inFix61 caller_dom -> inFix61 caller_live ->
        inFix61 slot_owner -> inFix61 anc_revoker ->
      os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker = true ->
        (caller_dom = slot_owner \/ anc_revoker = 1 \/ caller_dom = 1 \/ caller_dom = 2) := by
  intro _ _ _ _ h1 h2 h3 h4 hok
  have E := (revoke_iff h1 h2 h3 h4).mp hok
  have := E.2.2.2.2.2.2; clear E; omega

/-- N19 clause of os-net-admin-allowed-core (Appendix A.7 right column). -/
theorem N19_admin_rel :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 hok
  have E := (admin_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  exact (And.intro E.2.2.2.2.1 (And.intro E.2.2.2.2.2.2.2.1 (And.intro E1.1 (And.intro E1.2.2.2.1 E1.2.2.2.2.2.2.1))))

/-- N19 clause of os-net-admin-allowed-core (Appendix A.7 right column). -/
theorem N19_admin_lease :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 hok
  have E := (admin_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact E2.2.1

/-- N19 clause of os-net-admin-allowed-core (Appendix A.7 right column). -/
theorem N19_admin_quarantine :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        (quarantined = 1 -> reset_op = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 hok
  have E := (admin_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have := E2.2.2.2.2.1; clear E E2; omega

/-- N19: every relational clause of every boolean decision root (Appendix A.7 right column). -/
theorem N19_relational_clauses :
    (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h0 = 31 <-> 0 < depth))
    /\ (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2
        -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h1 = 31 <-> 1 < depth))
    /\ (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2
        -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h2 = 31 <-> 2 < depth))
    /\ (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2
        -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h3 = 31 <-> 3 < depth))
    /\ (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2
        -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h4 = 31 <-> 4 < depth))
    /\ (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2
        -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h5 = 31 <-> 5 < depth))
    /\ (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2
        -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h6 = 31 <-> 6 < depth))
    /\ (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2
        -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true ->
        (h7 = 31 <-> 7 < depth))
    /\ (forall (dom_hwm dom_fhwm dom_sinks req_sink : Int), inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 req_sink ->
      os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks req_sink = true ->
        (dom_hwm = 2 -> req_sink = 8))
    /\ (forall (dom_hwm dom_fhwm dom_sinks req_sink : Int), inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 req_sink ->
      os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks req_sink = true ->
        aFxAndInt dom_sinks req_sink = req_sink)
    /\ (forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted
        -> inFix61 lo_dev ->
      os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed zone) = os_net_access_os_net_zone_bit_typed
            zone)
    /\ (forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted
        -> inFix61 lo_dev ->
      os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev = true ->
        (zone = 1 -> lo_dev = 1 /\ untrusted = 0))
    /\ (forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted
        -> inFix61 lo_dev ->
      os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev = true ->
        (zone = 2 -> untrusted = 0))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int), inFix61 cap_active -> inFix61 anc_alive
        -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen
        -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
      os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int), inFix61 cap_active -> inFix61 anc_alive
        -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen
        -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
      os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
      os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined =
          true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
      os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined =
          true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->
      os_net_access_os_net_quota_admit_typed cur delta limit = true ->
        cur <= limit)
    /\ (forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->
      os_net_access_os_net_quota_admit_typed cur delta limit = true ->
        delta <= limit - cur)
    /\ (forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->
      os_net_access_os_net_chunk_admit_typed cur len limit = true ->
        cur <= limit)
    /\ (forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->
      os_net_access_os_net_chunk_admit_typed cur len limit = true ->
        len <= limit - cur)
    /\ (forall (fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size
        max_req_bytes flow_method path_match max_redirects : Int), inFix61 fs_cap_kind -> inFix61 fs_cap_flags
        -> inFix61 fs_cid_pinned -> inFix61 fs_req_sink -> inFix61 net_req_sink -> inFix61 req_scheme ->
        inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61 path_match -> inFix61
        max_redirects ->
      os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink
          req_scheme obj_size max_req_bytes flow_method path_match max_redirects = true ->
        obj_size <= max_req_bytes)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        aFxAndInt cap_ops req_op = req_op)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (dom_untrusted = 1 -> aFxAndInt cap_flags 4 = 4 /\ req_op = 1 /\ cap_tls >= 1))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        ((cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\ (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0)))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        aFxAndInt cap_schemes req_scheme = req_scheme)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (needs_query = 1 -> aFxAndInt cap_sinks 16 = 16))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (needs_query = 1 -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks 16 = true))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        aFxAndInt cap_ops req_op = req_op)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (dom_untrusted = 1 -> aFxAndInt cap_flags 4 = 4 /\ req_op = 1 /\ cap_tls >= 1))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        ((cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\ (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0)))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        aFxAndInt cap_schemes req_scheme = req_scheme)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        os_net_access_os_net_zone_ok_typed req_zone cap_zones dom_untrusted lo_dev = true)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (req_scheme >= 8 -> req_zone = 1 \/ req_zone = 2))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (dom_untrusted = 1 -> req_zone = 3))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks (os_net_access_os_net_zone_sink_typed
            req_zone) = true)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (host_ip = 1 -> cap_tls = 3))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        aFxAndInt dom_sinks 16 = 16)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        obj_size <= max_req_bytes)
    /\ (forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
        Int), inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61
        chain_ok -> inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61
        resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 0 -> req_scheme >= 8 /\ tls_ver = 0 /\ kex_policy = 0))
    /\ (forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
        Int), inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61
        chain_ok -> inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61
        resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls >= 1 -> req_scheme < 8 /\ tls_ver = 13 /\ resumed = 0 /\ alpn_ok = 1 /\ (kex_policy = 0 \/
            kex_hybrid = 1)))
    /\ (forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
        Int), inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61
        chain_ok -> inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61
        resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 1 -> chain_ok = 1 /\ san_ok = 1))
    /\ (forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
        Int), inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61
        chain_ok -> inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61
        resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 2 -> chain_ok = 1 /\ san_ok = 1 /\ pin_ok = 1))
    /\ (forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
        Int), inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61
        chain_ok -> inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61
        resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 3 -> pin_ok = 1))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        : Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->
      os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined = true ->
        (s_oneshot = 1 \/ slot_active = 1))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        : Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->
      os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined = true ->
        s_slot_ep = live_slot_ep /\ s_boot = live_boot /\ s_owner = caller_dom /\ s_gen = caller_gen /\
            s_net_ep = live_net_ep /\ s_ifc_ep = live_ifc_ep)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        : Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->
      os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined = true ->
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (s_oneshot = 1 \/ slot_active = 1))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        s_slot_ep = live_slot_ep /\ s_boot = live_boot /\ s_owner = caller_dom /\ s_gen = caller_gen /\
            s_net_ep = live_net_ep /\ s_ifc_ep = live_ifc_ep)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (dom_hwm = 2 -> s_sink = 8))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        aFxAndInt dom_sinks s_sink = s_sink)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        bytes_sent <= max_bytes)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        chunk_len <= max_bytes - bytes_sent)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        (s_oneshot = 1 \/ slot_active = 1))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        s_slot_ep = live_slot_ep /\ s_boot = live_boot /\ s_owner = caller_dom /\ s_gen = caller_gen /\
            s_net_ep = live_net_ep /\ s_ifc_ep = live_ifc_ep)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        bytes_recv <= max_bytes)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        chunk_len <= max_bytes - bytes_recv)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        aFxAndInt cap_schemes req_scheme = req_scheme)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        cap_pmin <= req_port /\ req_port <= cap_pmax)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        (bind_zone = 1 -> lo_dev = 1))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        (peer_zone = 1 -> lo_dev = 1))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_boot = live_boot /\ p_owner = caller_dom /\ p_gen = caller_gen /\ p_net_ep = live_net_ep /\
            p_slot_ep = live_slot_ep)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_ops p_ops = c_ops)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_meta p_meta = c_meta)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_sinks p_sinks = c_sinks)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_zones p_zones = c_zones)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        aFxAndInt c_schemes p_schemes = c_schemes)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        ((p_tls = 0 -> aFxAndInt p_schemes 7 = 0 /\ aFxAndInt c_schemes 7 = 0) /\ (p_tls >= 1 -> aFxAndInt
            p_schemes 56 = 0 /\ aFxAndInt c_schemes 56 = 0)))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (aFxAndInt p_flags 4 = 4 -> aFxAndInt c_flags 4 = 4))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (aFxAndInt c_flags 1 = 1 -> c_meta = 0 /\ c_host_exact = 1 /\ c_ops = 1 /\ c_schemes = 1 /\ c_conns =
            1 /\ c_redir = 0))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_pmin <= c_pmin /\ c_pmin <= c_pmax /\ c_pmax <= p_pmax)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_conns <= p_conns)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_redir <= p_redir)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_req <= p_req)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        c_resp <= p_resp)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (p_lease > 0 -> 1 <= c_lease /\ c_lease <= p_lease))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (c_lease > 0 -> now_ms <= c_lease))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        (target_untrusted = 1 -> aFxAndInt c_flags 4 = 4 /\ c_meta = 0 /\ c_ops = 1 /\ c_zones = 4 /\ c_sinks
            = 16 /\ p_tls >= 1 /\ c_host_exact = 1))
    /\ (forall (caller_dom caller_live slot_owner anc_revoker : Int), inFix61 caller_dom -> inFix61
        caller_live -> inFix61 slot_owner -> inFix61 anc_revoker ->
      os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker = true ->
        (caller_dom = slot_owner \/ anc_revoker = 1 \/ caller_dom = 1 \/ caller_dom = 2))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_net_ep = live_net_ep /\
            cap_slot_ep = live_slot_ep)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        (quarantined = 1 -> reset_op = 1)) := by
  exact And.intro N19_chain_alive_h0 <| And.intro N19_chain_alive_h1 <| And.intro N19_chain_alive_h2 <|
    And.intro N19_chain_alive_h3 <| And.intro N19_chain_alive_h4 <| And.intro N19_chain_alive_h5 <|
    And.intro N19_chain_alive_h6 <| And.intro N19_chain_alive_h7 <| And.intro N19_prov_ok_hwm_sink <|
    And.intro N19_prov_ok_ceiling <| And.intro N19_zone_ok_bit <| And.intro N19_zone_ok_loopback <|
    And.intro N19_zone_ok_lan <| And.intro N19_cap_live_nq_rel <| And.intro N19_cap_live_nq_lease <|
    And.intro N19_cap_live_rel <| And.intro N19_cap_live_lease <| And.intro N19_quota_admit_cur <|
    And.intro N19_quota_admit_delta <| And.intro N19_chunk_admit_cur <| And.intro N19_chunk_admit_len <|
    And.intro N19_flow_pair_ok_size <| And.intro N19_resolve_rel <| And.intro N19_resolve_lease <|
    And.intro N19_resolve_ops <| And.intro N19_resolve_untrusted <| And.intro N19_resolve_scheme_class <|
    And.intro N19_resolve_scheme <| And.intro N19_resolve_port <| And.intro N19_resolve_host_ip <|
    And.intro N19_resolve_query_sink <| And.intro N19_resolve_query_prov <| And.intro N19_dial_rel <|
    And.intro N19_dial_lease <| And.intro N19_dial_ops <| And.intro N19_dial_untrusted <|
    And.intro N19_dial_scheme_class <| And.intro N19_dial_scheme <| And.intro N19_dial_port <|
    And.intro N19_dial_host_ip <| And.intro N19_dial_zone_ok <| And.intro N19_dial_plaintext_zone <|
    And.intro N19_dial_untrusted_public <| And.intro N19_dial_zone_sink <| And.intro N19_dial_prov <|
    And.intro N19_flow_rel <| And.intro N19_flow_lease <| And.intro N19_flow_port <| And.intro N19_flow_host_ip <|
    And.intro N19_flow_zone_bit <| And.intro N19_flow_ceiling <| And.intro N19_flow_size <|
    And.intro N19_session_plain <| And.intro N19_session_tls <| And.intro N19_session_mode1 <|
    And.intro N19_session_mode2 <| And.intro N19_session_mode3 <| And.intro N19_stream_live_alive <|
    And.intro N19_stream_live_rel <| And.intro N19_stream_live_lease <| And.intro N19_tx_chunk_alive <|
    And.intro N19_tx_chunk_rel <| And.intro N19_tx_chunk_lease <| And.intro N19_tx_chunk_hwm_sink <|
    And.intro N19_tx_chunk_ceiling <| And.intro N19_tx_chunk_sent <| And.intro N19_tx_chunk_len <|
    And.intro N19_rx_chunk_alive <| And.intro N19_rx_chunk_rel <| And.intro N19_rx_chunk_lease <|
    And.intro N19_rx_chunk_recv <| And.intro N19_rx_chunk_len <| And.intro N19_listen_rel <|
    And.intro N19_listen_lease <| And.intro N19_listen_scheme <| And.intro N19_listen_port <|
    And.intro N19_listen_zone_bit <| And.intro N19_listen_loopback <| And.intro N19_listen_zone_sink <|
    And.intro N19_accept_rel <| And.intro N19_accept_lease <| And.intro N19_accept_zone_bit <|
    And.intro N19_accept_loopback <| And.intro N19_accept_zone_sink <| And.intro N19_derive_rel <|
    And.intro N19_derive_lease <| And.intro N19_derive_ops_subset <| And.intro N19_derive_meta_subset <|
    And.intro N19_derive_sinks_subset <| And.intro N19_derive_zones_subset <| And.intro N19_derive_schemes_subset <|
    And.intro N19_derive_scheme_class <| And.intro N19_derive_sticky_untrusted <| And.intro N19_derive_oneshot_shape <|
    And.intro N19_derive_ports <| And.intro N19_derive_conns <| And.intro N19_derive_redir <|
    And.intro N19_derive_req <| And.intro N19_derive_resp <| And.intro N19_derive_lease_parent <|
    And.intro N19_derive_lease_now <| And.intro N19_derive_untrusted_target <| And.intro N19_revoke_authority <|
    And.intro N19_admin_rel <| And.intro N19_admin_lease <| N19_admin_quarantine

/-- Exact-type restatement of OsNetAccessSafety.N1_lifecycle_and_quarantine. -/
theorem Obl_N1_lifecycle_and_quarantine :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_active = 1 /\
        anc_alive = 1 /\
        1 <= p_boot /\
        p_boot <= 4503599627370495 /\
        p_boot = live_boot /\
        1 <= p_owner /\
        p_owner <= 4503599627370495 /\
        p_owner = caller_dom /\
        1 <= p_gen /\
        p_gen <= 4503599627370495 /\
        p_gen = caller_gen /\
        1 <= p_net_ep /\
        p_net_ep <= 4503599627370495 /\
        p_net_ep = live_net_ep /\
        1 <= p_slot_ep /\
        p_slot_ep <= 4503599627370495 /\
        p_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= p_lease /\
        p_lease <= 4503599627370495 /\
        (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        (quarantined = 0 \/ reset_op = 1)) :=
  OsNetAccessSafety.N1_lifecycle_and_quarantine

/-- Exact-type restatement of OsNetAccessSafety.N2_zone_classification. -/
theorem Obl_N2_zone_classification :
    (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    os_net_access_os_net_zone_v4_typed a b c d = ZoneSpec.v4 a b c d)
    /\ (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = ZoneSpec.v6 h0 h1 h2 h3 h4 h5 h6 h7)
    /\ ((forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
      (os_net_access_os_net_zone_v4_typed a b c d = 0 \/ os_net_access_os_net_zone_v4_typed a b c d = 1 \/
       os_net_access_os_net_zone_v4_typed a b c d = 2 \/ os_net_access_os_net_zone_v4_typed a b c d = 3)) /\
    (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
      inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      (os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 1 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 2 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 3)))
    /\ ((forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
      Not (0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255) ->
      os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
      inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      Not (0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <=
          65535 /\
        0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535)
            ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0))
    /\ (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    (0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255) ->
    (os_net_access_os_net_zone_v4_typed a b c d = 0 <-> os_net_access_os_net_v4_deny_p_typed a b c d = true)
        /\
    (os_net_access_os_net_zone_v4_typed a b c d = 1 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ a = 127)) /\
    (os_net_access_os_net_zone_v4_typed a b c d = 2 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ Ne a 127 /\ os_net_access_os_net_v4_lan_p_typed
          a b = true)) /\
    (os_net_access_os_net_zone_v4_typed a b c d = 3 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ Ne a 127 /\
       os_net_access_os_net_v4_lan_p_typed a b = false)))
    /\ (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <= 65535 /\
     0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535) ->
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 1) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 1) /\
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ Not (h6 = 0 /\ h7 = 1)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 65535) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 =
        os_net_access_os_net_zone_v4_typed (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256)) /\
    ((h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 =
        (if os_net_access_os_net_zone_v4_typed (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256) = 3 then 3 else 0))
            /\
    (((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\
        h7 = 596) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    ((64512 <= h0 /\ h0 <= 65023 /\
      Not ((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 =
          0 /\ h7 = 596)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 2) /\
    ((8192 <= h0 /\ h0 <= 16383 /\ os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = false) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 3) /\
    ((Not (h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ (h5 = 0 \/ h5 = 65535)) /\
      Not (h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0) /\
      Not ((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 =
          0 /\ h7 = 596) /\
      Not (64512 <= h0 /\ h0 <= 65023) /\
      Not (8192 <= h0 /\ h0 <= 16383 /\ os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = false)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0)) :=
  OsNetAccessSafety.N2_zone_classification

/-- Exact-type restatement of OsNetAccessSafety.N3_zone_sink_confinement. -/
theorem Obl_N3_zone_sink_confinement :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        1 <= req_zone /\
        req_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone /\
        (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (req_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        1 <= req_zone /\
        req_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone /\
        (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (req_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        1 <= bind_zone /\
        bind_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone /\
        (bind_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (bind_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        1 <= peer_zone /\
        peer_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone /\
        (peer_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (peer_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone) :=
  OsNetAccessSafety.N3_zone_sink_confinement

/-- Exact-type restatement of OsNetAccessSafety.N4_provenance_egress. -/
theorem Obl_N4_provenance_egress :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
            16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
        aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
            16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
        aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (s_sink = 8 \/ s_sink = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> s_sink = 8) /\
        aFxAndInt dom_sinks s_sink = s_sink)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true -> needs_query = 1 ->
        (16 = 8 \/ 16 = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> 16 = 8) /\
        aFxAndInt dom_sinks 16 = 16) :=
  OsNetAccessSafety.N4_provenance_egress

/-- Exact-type restatement of OsNetAccessSafety.N5_tls_session_gate. -/
theorem Obl_N5_tls_session_gate :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 0 <-> req_scheme >= 8) /\
        (cap_tls = 0 -> tls_ver = 0 /\ kex_policy = 0) /\
        (cap_tls >= 1 -> tls_ver = 13 /\ resumed = 0 /\ alpn_ok = 1 /\ (kex_policy = 1 -> kex_hybrid = 1)) /\
        ((cap_tls = 1 \/ cap_tls = 2) -> chain_ok = 1 /\ san_ok = 1) /\
        ((cap_tls = 2 \/ cap_tls = 3) -> pin_ok = 1) :=
  OsNetAccessSafety.N5_tls_session_gate

/-- Exact-type restatement of OsNetAccessSafety.N6_scheme_port_host. -/
theorem Obl_N6_scheme_port_host :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) /\
        (req_scheme >= 8 -> (req_zone = 1 \/ req_zone = 2) /\ dom_untrusted = 0))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) /\
        (req_scheme >= 8 -> (req_zone = 1 \/ req_zone = 2) /\ dom_untrusted = 0)) :=
  OsNetAccessSafety.N6_scheme_port_host

/-- Exact-type restatement of OsNetAccessSafety.N7_untrusted_confinement. -/
theorem Obl_N7_untrusted_confinement :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true -> dom_untrusted = 1 ->
        aFxAndInt cap_flags 4 = 4 /\
        req_op = 1 /\
        cap_tls >= 1)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true -> dom_untrusted = 1 ->
        aFxAndInt cap_flags 4 = 4 /\
        req_op = 1 /\
        cap_tls >= 1 /\
        req_zone = 3)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      dom_untrusted = 1 -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
          cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
          host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
          flow_method path_match max_redirects = false)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      dom_untrusted = 1 -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
          false)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      dom_untrusted = 1 -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
          peer_zone lo_dev conn_room = false)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      dom_untrusted = 1 -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) :=
  OsNetAccessSafety.N7_untrusted_confinement

/-- Exact-type restatement of OsNetAccessSafety.N8_derive_attenuation. -/
theorem Obl_N8_derive_attenuation :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_active = 1 /\
        anc_alive = 1 /\
        1 <= p_boot /\
        p_boot <= 4503599627370495 /\
        p_boot = live_boot /\
        1 <= p_owner /\
        p_owner <= 4503599627370495 /\
        p_owner = caller_dom /\
        1 <= p_gen /\
        p_gen <= 4503599627370495 /\
        p_gen = caller_gen /\
        1 <= p_net_ep /\
        p_net_ep <= 4503599627370495 /\
        p_net_ep = live_net_ep /\
        1 <= p_slot_ep /\
        p_slot_ep <= 4503599627370495 /\
        p_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= p_lease /\
        p_lease <= 4503599627370495 /\
        (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
        quarantined = 0 /\
        now_ms >= 1 /\
        target_net_ok = 1 /\
        target_slots >= 0 /\
        target_slots < 128 /\
        p_depth >= 0 /\
        p_depth < 8 /\
        p_kind = 0 /\
        (p_ops = 1 \/ p_ops = 2 \/ p_ops = 3) /\
        (c_ops = 1 \/ c_ops = 2 \/ c_ops = 3) /\
        aFxAndInt c_ops p_ops = c_ops /\
        aFxAndInt p_meta 1 = 1 /\
        aFxAndInt c_meta p_meta = c_meta /\
        aFxAndInt p_flags 3 = 0 /\
        aFxAndInt c_flags 2 = 0 /\
        (aFxAndInt p_flags 4 = 4 -> aFxAndInt c_flags 4 = 4) /\
        (aFxAndInt c_flags 1 = 1 -> c_meta = 0 /\ c_host_exact = 1 /\ c_ops = 1 /\ c_schemes = 1 /\ c_conns =
            1 /\ c_redir = 0) /\
        1 <= c_sinks /\
        aFxAndInt c_sinks 39 = 0 /\
        aFxAndInt c_sinks p_sinks = c_sinks /\
        c_zones >= 1 /\
        aFxAndInt c_zones p_zones = c_zones /\
        1 <= c_schemes /\
        aFxAndInt c_schemes p_schemes = c_schemes /\
        (p_tls = 0 -> aFxAndInt c_schemes 7 = 0) /\
        (p_tls >= 1 -> aFxAndInt c_schemes 56 = 0) /\
        (p_tls = 0 -> aFxAndInt p_schemes 7 = 0) /\
        (p_tls >= 1 -> aFxAndInt p_schemes 56 = 0) /\
        p_pmin <= c_pmin /\
        c_pmin <= c_pmax /\
        c_pmax <= p_pmax /\
        p_pmax <= 65535 /\
        1 <= c_conns /\
        c_conns <= p_conns /\
        p_conns <= 65535 /\
        0 <= c_redir /\
        c_redir <= p_redir /\
        p_redir <= 5 /\
        0 <= c_req /\
        c_req <= p_req /\
        p_req <= 4503599627370495 /\
        0 <= c_resp /\
        c_resp <= p_resp /\
        p_resp <= 4503599627370495 /\
        (p_lease > 0 -> 1 <= c_lease /\ c_lease <= p_lease) /\
        (c_lease > 0 -> now_ms <= c_lease) /\
        host_narrow_ok = 1 /\
        (target_untrusted = 1 -> aFxAndInt c_flags 4 = 4 /\ c_meta = 0 /\ c_ops = 1 /\ c_zones = 4 /\ c_sinks
            = 16 /\ p_tls >= 1 /\ c_host_exact = 1) :=
  OsNetAccessSafety.N8_derive_attenuation

/-- Exact-type restatement of OsNetAccessSafety.N9_redirect_policy. -/
theorem Obl_N9_redirect_policy :
    forall (hop_count max_redirects cur_scheme next_scheme same_origin status
    safe_method
    has_body : Int), inFix61 hop_count -> inFix61 max_redirects -> inFix61 cur_scheme -> inFix61 next_scheme
        ->
    inFix61 same_origin -> inFix61 status -> inFix61 safe_method -> inFix61 has_body ->
    (os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
        status
        safe_method has_body = 0 \/
     os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
         status
        safe_method has_body = 1 \/
     os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
         status
        safe_method has_body = 2) /\
    (Not (0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\
        cur_scheme = 1 /\
         next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\
         (has_body = 0 \/ has_body = 1) /\
         (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308)) ->
      os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
          status
        safe_method has_body = 0) /\
    (os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
        status
        safe_method has_body = 1 <->
      ((0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\ cur_scheme
          = 1 /\
         next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\
         (has_body = 0 \/ has_body = 1) /\
         (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308)) /\ same_origin = 1))
             /\
    (os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
        status
        safe_method has_body = 2 <->
      ((0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\ cur_scheme
          = 1 /\
         next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\
         (has_body = 0 \/ has_body = 1) /\
         (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308)) /\
       same_origin = 0 /\ safe_method = 1 /\ has_body = 0)) :=
  OsNetAccessSafety.N9_redirect_policy

/-- Exact-type restatement of OsNetAccessSafety.N10_stream_liveness_and_quota. -/
theorem Obl_N10_stream_liveness_and_quota :
    (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        anc_alive = 1 /\
        (s_oneshot = 1 \/ slot_active = 1) /\
        1 <= s_slot_ep /\
        s_slot_ep <= 4503599627370495 /\
        s_slot_ep = live_slot_ep /\
        1 <= s_boot /\
        s_boot <= 4503599627370495 /\
        s_boot = live_boot /\
        1 <= s_owner /\
        s_owner <= 4503599627370495 /\
        s_owner = caller_dom /\
        1 <= s_gen /\
        s_gen <= 4503599627370495 /\
        s_gen = caller_gen /\
        1 <= s_net_ep /\
        s_net_ep <= 4503599627370495 /\
        s_net_ep = live_net_ep /\
        1 <= s_ifc_ep /\
        s_ifc_ep <= 4503599627370495 /\
        s_ifc_ep = live_ifc_ep /\
        ifc_up = 1 /\
        conn_open = 1 /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= s_lease /\
        s_lease <= 4503599627370495 /\
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
        quarantined = 0 /\
        1 <= chunk_len /\
        chunk_len <= 65536 /\
        0 <= bytes_sent /\
        bytes_sent <= bytes_sent + chunk_len /\
        bytes_sent + chunk_len <= max_bytes /\
        max_bytes <= 4503599627370495 /\
        (s_sink = 8 \/ s_sink = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> s_sink = 8) /\
        aFxAndInt dom_sinks s_sink = s_sink)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        anc_alive = 1 /\
        (s_oneshot = 1 \/ slot_active = 1) /\
        1 <= s_slot_ep /\
        s_slot_ep <= 4503599627370495 /\
        s_slot_ep = live_slot_ep /\
        1 <= s_boot /\
        s_boot <= 4503599627370495 /\
        s_boot = live_boot /\
        1 <= s_owner /\
        s_owner <= 4503599627370495 /\
        s_owner = caller_dom /\
        1 <= s_gen /\
        s_gen <= 4503599627370495 /\
        s_gen = caller_gen /\
        1 <= s_net_ep /\
        s_net_ep <= 4503599627370495 /\
        s_net_ep = live_net_ep /\
        1 <= s_ifc_ep /\
        s_ifc_ep <= 4503599627370495 /\
        s_ifc_ep = live_ifc_ep /\
        ifc_up = 1 /\
        conn_open = 1 /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= s_lease /\
        s_lease <= 4503599627370495 /\
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
        quarantined = 0 /\
        1 <= chunk_len /\
        chunk_len <= 65536 /\
        0 <= bytes_recv /\
        bytes_recv <= bytes_recv + chunk_len /\
        bytes_recv + chunk_len <= max_bytes /\
        max_bytes <= 4503599627370495 /\
        0 <= in_cls /\
        in_cls <= 3 /\
        0 <= in_sinks /\
        in_sinks <= 63) :=
  OsNetAccessSafety.N10_stream_liveness_and_quota

/-- Exact-type restatement of OsNetAccessSafety.N11_flow_pairing. -/
theorem Obl_N11_flow_pairing :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax 2 req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room = true /\
        fs_cap_kind = 2 /\
        aFxAndInt fs_cap_flags 3 = 3 /\
        fs_cid_pinned = 1 /\
        fs_req_sink = 16 /\
        os_net_access_os_net_zone_sink_typed req_zone = 16 /\
        req_scheme = 1 /\
        0 <= obj_size /\
        obj_size <= max_req_bytes /\
        max_req_bytes <= 4503599627370495 /\
        (flow_method = 1 \/ flow_method = 2) /\
        path_match = 1 /\
        max_redirects = 0 :=
  OsNetAccessSafety.N11_flow_pairing

/-- Exact-type restatement of OsNetAccessSafety.N12_quota_no_overflow. -/
theorem Obl_N12_quota_no_overflow :
    (forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->
      os_net_access_os_net_quota_admit_typed cur delta limit = true ->
        0 <= cur /\
        0 <= delta /\
        cur + delta <= limit /\
        limit <= 4503599627370495)
    /\ (forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->
      os_net_access_os_net_chunk_admit_typed cur len limit = true ->
        0 <= cur /\
        0 <= len /\
        cur + len <= limit /\
        limit <= 4503599627370495) :=
  OsNetAccessSafety.N12_quota_no_overflow

/-- Exact-type restatement of OsNetAccessSafety.N13_chain_alive_canonical. -/
theorem Obl_N13_chain_alive_canonical :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0
    ->
    inFix61 h1 -> inFix61 h2 -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true <->
      (0 <= depth /\ depth <= 8 /\
       (0 < depth -> h0 = 31) /\ (depth <= 0 -> h0 = 0) /\ (1 < depth -> h1 = 31) /\ (depth <= 1 -> h1 = 0) /\
       (2 < depth -> h2 = 31) /\ (depth <= 2 -> h2 = 0) /\ (3 < depth -> h3 = 31) /\ (depth <= 3 -> h3 = 0) /\
       (4 < depth -> h4 = 31) /\ (depth <= 4 -> h4 = 0) /\ (5 < depth -> h5 = 31) /\ (depth <= 5 -> h5 = 0) /\
       (6 < depth -> h6 = 31) /\ (depth <= 6 -> h6 = 0) /\ (7 < depth -> h7 = 31) /\ (depth <= 7 -> h7 = 0)))
           :=
  OsNetAccessSafety.N13_chain_alive_canonical

/-- Exact-type restatement of OsNetAccessSafety.N14_listen_accept. -/
theorem Obl_N14_listen_accept :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        dom_untrusted = 0 /\
        cap_kind = 1 /\
        (cap_ops = 4 \/ cap_ops = 12) /\
        req_op = 4 /\
        cap_flags = 0 /\
        cap_tls = 0 /\
        (req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32) /\
        (bind_zone = 1 \/ bind_zone = 2) /\
        1 <= bind_zone /\
        bind_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone /\
        (bind_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (bind_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone /\
        listen_room >= 1)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        dom_untrusted = 0 /\
        cap_kind = 1 /\
        cap_ops = 12 /\
        cap_flags = 0 /\
        lsn_open = 1 /\
        (peer_zone = 1 \/ peer_zone = 2) /\
        1 <= peer_zone /\
        peer_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone /\
        (peer_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (peer_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone /\
        conn_room >= 1) :=
  OsNetAccessSafety.N14_listen_accept

/-- Exact-type restatement of OsNetAccessSafety.N15_admin_supervisor_only. -/
theorem Obl_N15_admin_supervisor_only :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        (caller_dom = 1 \/ caller_dom = 2) /\
        dom_untrusted = 0 /\
        cap_kind = 2 /\
        cap_ops = 16 /\
        req_op = 16 /\
        cap_flags = 0 /\
        (quarantined = 1 -> reset_op = 1) :=
  OsNetAccessSafety.N15_admin_supervisor_only

/-- Exact-type restatement of OsNetAccessSafety.N16_deny_by_default_bounds. -/
theorem Obl_N16_deny_by_default_bounds :
    (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->

        (Not (0 <= depth /\ depth <= 8) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6
            h7 = false) /\
        (Not (h0 = 0 \/ h0 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h1 = 0 \/ h1 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h2 = 0 \/ h2 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h3 = 0 \/ h3 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h4 = 0 \/ h4 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h5 = 0 \/ h5 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h6 = 0 \/ h6 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h7 = 0 \/ h7 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false))
    /\ (forall (dom_hwm dom_fhwm dom_sinks req_sink : Int), inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 req_sink ->

        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm
            dom_sinks req_sink = false) /\
        (Not (req_sink = 8 \/ req_sink = 16) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false))
    /\ (forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted
        -> inFix61 lo_dev ->

        (Not (1 <= zone /\ zone <= 3) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev =
            false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted
            lo_dev = false) /\
        (Not (untrusted = 0 \/ untrusted = 1) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted
            lo_dev = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev
            = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int), inFix61 cap_active -> inFix61 anc_alive
        -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen
        -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->

        (Not (cap_active = 1) -> os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp =
            false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->

        (Not (cap_active = 1) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
            lease_exp quarantined = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
            lease_exp quarantined = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined = false))
    /\ (forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->

        (Not (0 <= cur /\ cur <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta limit =
            false) /\
        (Not (0 <= delta /\ delta <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta
            limit = false) /\
        (Not (0 <= limit /\ limit <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta
            limit = false))
    /\ (forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->

        (Not (0 <= cur /\ cur <= 4503599627370495) -> os_net_access_os_net_chunk_admit_typed cur len limit =
            false) /\
        (Not (1 <= len /\ len <= 65536) -> os_net_access_os_net_chunk_admit_typed cur len limit = false) /\
        (Not (0 <= limit /\ limit <= 4503599627370495) -> os_net_access_os_net_chunk_admit_typed cur len limit
            = false))
    /\ (forall (fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size
        max_req_bytes flow_method path_match max_redirects : Int), inFix61 fs_cap_kind -> inFix61 fs_cap_flags
        -> inFix61 fs_cid_pinned -> inFix61 fs_req_sink -> inFix61 net_req_sink -> inFix61 req_scheme ->
        inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61 path_match -> inFix61
        max_redirects ->

        (Not (fs_cap_kind = 2) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (fs_cap_flags = 3 \/ fs_cap_flags = 7) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind
            fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method
            path_match max_redirects = false) /\
        (Not (fs_cid_pinned = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (fs_req_sink = 16) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (net_req_sink = 16) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (req_scheme = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (0 <= obj_size /\ obj_size <= 4503599627370495) -> os_net_access_os_net_flow_pair_ok_typed
            fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= max_req_bytes /\ max_req_bytes <= 4503599627370495) ->
            os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            net_req_sink req_scheme obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (flow_method = 1 \/ flow_method = 2) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind
            fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method
            path_match max_redirects = false) /\
        (Not (path_match = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (max_redirects = 0) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            host_match host_ip needs_query conn_room = false) /\
        (Not (dom_untrusted = 0 \/ dom_untrusted = 1) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 4) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 4) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (cap_ops = 1 \/ cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_schemes /\ cap_schemes <= 63) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (req_op = 1 \/ req_op = 2) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (needs_query = 0 \/ needs_query = 1) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (dom_untrusted = 0 \/ dom_untrusted = 1) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_ops = 1 \/ cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_schemes /\ cap_schemes <= 63) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (req_op = 1 \/ req_op = 2) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= req_zone /\ req_zone <= 3) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->

        (Not (cap_active = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (cap_sinks = 16 \/ cap_sinks = 24) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (2 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_schemes = 1 \/ cap_schemes = 3 \/ cap_schemes = 5 \/ cap_schemes = 7) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (req_scheme = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (req_zone = 2 \/ req_zone = 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (fs_cap_kind = 2) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (fs_cap_flags = 3 \/ fs_cap_flags = 7) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (fs_cid_pinned = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (fs_req_sink = 16) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= obj_size /\ obj_size <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= max_req_bytes /\ max_req_bytes <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (flow_method = 1 \/ flow_method = 2) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (path_match = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (max_redirects = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false))
    /\ (forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
        Int), inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61
        chain_ok -> inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61
        resumed ->

        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver
            chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (kex_policy = 0 \/ kex_policy = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (tls_ver = 0 \/ tls_ver = 13) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (chain_ok = 0 \/ chain_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (san_ok = 0 \/ san_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy
            tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (pin_ok = 0 \/ pin_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy
            tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (kex_hybrid = 0 \/ kex_hybrid = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (alpn_ok = 0 \/ alpn_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (resumed = 0 \/ resumed = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        : Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->

        (Not (anc_alive = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep
            s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep
            ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->

        (Not (anc_alive = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep
            live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep
            live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (s_sink = 8 \/ s_sink = 16) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= bytes_sent /\ bytes_sent <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= chunk_len /\ chunk_len <= 65536) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= max_bytes /\ max_bytes <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->

        (Not (anc_alive = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep
            live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep
            live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len
            max_bytes = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (0 <= in_cls /\ in_cls <= 3) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= in_sinks /\ in_sinks <= 63) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= bytes_recv /\ bytes_recv <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= chunk_len /\ chunk_len <= 65536) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= max_bytes /\ max_bytes <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev
            listen_room = false) /\
        (Not (cap_kind = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (cap_ops = 4 \/ cap_ops = 12) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (cap_schemes = 8 \/ cap_schemes = 16 \/ cap_schemes = 24 \/ cap_schemes = 32 \/ cap_schemes = 40
            \/ cap_schemes = 48 \/ cap_schemes = 56) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (cap_tls = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (req_op = 4) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (bind_zone = 1 \/ bind_zone = 2) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev
            listen_room = false) /\
        (Not (1 <= listen_room /\ listen_room <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->

        (Not (cap_active = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (cap_kind = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_ops = 12) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_accept_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (lsn_open = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (peer_zone = 1 \/ peer_zone = 2) -> os_net_access_os_net_accept_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->

        (Not (p_active = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (1 <= p_boot /\ p_boot <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_owner /\ p_owner <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_gen /\ p_gen <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_net_ep /\ p_net_ep <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_slot_ep /\ p_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_lease /\ p_lease <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (target_untrusted = 0 \/ target_untrusted = 1) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (target_net_ok = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (0 <= target_slots /\ target_slots <= 127) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_depth /\ p_depth <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (p_kind = 0) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (p_ops = 1 \/ p_ops = 2 \/ p_ops = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (c_ops = 1 \/ c_ops = 2 \/ c_ops = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (p_sinks = 8 \/ p_sinks = 16 \/ p_sinks = 24) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (c_sinks = 8 \/ c_sinks = 16 \/ c_sinks = 24) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_zones /\ p_zones <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_zones /\ c_zones <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_schemes /\ p_schemes <= 63) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_schemes /\ c_schemes <= 63) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_tls /\ p_tls <= 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (p_meta = 1 \/ p_meta = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_meta /\ c_meta <= 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (p_flags = 0 \/ p_flags = 4) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (c_flags = 0 \/ c_flags = 1 \/ c_flags = 4 \/ c_flags = 5) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_pmin /\ p_pmin <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_pmax /\ p_pmax <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_pmin /\ c_pmin <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_pmax /\ c_pmax <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_conns /\ p_conns <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_conns /\ c_conns <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_redir /\ p_redir <= 5) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_redir /\ c_redir <= 5) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_req /\ p_req <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_req /\ c_req <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_resp /\ p_resp <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_resp /\ c_resp <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_lease /\ c_lease <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (host_narrow_ok = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (c_host_exact = 0 \/ c_host_exact = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false))
    /\ (forall (caller_dom caller_live slot_owner anc_revoker : Int), inFix61 caller_dom -> inFix61
        caller_live -> inFix61 slot_owner -> inFix61 anc_revoker ->

        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker =
            false) /\
        (Not (caller_live = 1) -> os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live
            slot_owner anc_revoker = false) /\
        (Not (1 <= slot_owner /\ slot_owner <= 4503599627370495) ->
            os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker =
            false) /\
        (Not (anc_revoker = 0 \/ anc_revoker = 1) -> os_net_access_os_net_revoke_allowed_core_typed caller_dom
            caller_live slot_owner anc_revoker = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->

        (Not (cap_active = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (caller_dom = 1 \/ caller_dom = 2) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (quarantined = 0 \/ quarantined = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op
            = false) /\
        (Not (cap_kind = 2) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (cap_ops = 16) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (req_op = 16) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (reset_op = 0 \/ reset_op = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false))
    /\ (forall (hop_count max_redirects cur_scheme next_scheme same_origin status safe_method
    has_body : Int), inFix61 hop_count -> inFix61 max_redirects -> inFix61 cur_scheme -> inFix61 next_scheme
        ->
    inFix61 same_origin -> inFix61 status -> inFix61 safe_method -> inFix61 has_body ->
    (Not (0 <= hop_count /\ hop_count <= 4) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (0 <= max_redirects /\ max_redirects <= 5) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (cur_scheme = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (next_scheme = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (same_origin = 0 \/ same_origin = 1) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308) ->
      os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
          status
        safe_method has_body = 0) /\
    (Not (safe_method = 0 \/ safe_method = 1) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (has_body = 0 \/ has_body = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0))
    /\ (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    (Not (0 <= a /\ a <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= b /\ b <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= c /\ c <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= d /\ d <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0))
    /\ (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (Not (0 <= h0 /\ h0 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h1 /\ h1 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h2 /\ h2 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h3 /\ h3 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h4 /\ h4 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h5 /\ h5 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h6 /\ h6 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h7 /\ h7 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0)) :=
  OsNetAccessSafety.N16_deny_by_default_bounds

/-- Exact-type restatement of OsNetAccessSafety.N18_revoke_authority. -/
theorem Obl_N18_revoke_authority :
    forall (caller_dom caller_live slot_owner anc_revoker : Int), inFix61 caller_dom -> inFix61 caller_live ->
        inFix61 slot_owner -> inFix61 anc_revoker ->
      os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker = true ->
        1 <= caller_dom /\
        caller_dom <= 4503599627370495 /\
        caller_live = 1 /\
        1 <= slot_owner /\
        slot_owner <= 4503599627370495 /\
        (caller_dom = slot_owner \/ anc_revoker = 1 \/ caller_dom = 1 \/ caller_dom = 2) :=
  OsNetAccessSafety.N18_revoke_authority

/-- Exact-type restatement of OsNetAccessSafety.NW1_flow_positive. -/
theorem Obl_NW1_flow_positive :
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 1 0 0 2 2 3 1 16 4000000 16777216 1 1 0 = true :=
  OsNetAccessSafety.NW1_flow_positive

/-- Exact-type restatement of OsNetAccessSafety.NW2_flow_negatives. -/
theorem Obl_NW2_flow_negatives :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 2 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 0 0 0 2 2 3 1 16 4000000 16777216 1 1 0 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 2 1 0 0 2 2 3 1 16 4000000 16777216 1 1 0 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 1 0 0 2 0 0 1 16 4000000 16777216 1 1 0 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 1 0 0 2 2 3 1 16 16777217 16777216 1 1 0 = false :=
  OsNetAccessSafety.NW2_flow_negatives

/-- Exact-type restatement of OsNetAccessSafety.NW3_chrome_dial. -/
theorem Obl_NW3_chrome_dial :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = true :=
  OsNetAccessSafety.NW3_chrome_dial

/-- Exact-type restatement of OsNetAccessSafety.NW4_untrusted_dial. -/
theorem Obl_NW4_untrusted_dial :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 0 0 1 0 0 63 0 1 4
        16 4 1 1 443 443 1 1 443 3 1 0 0 4 = true /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 0 0 1 0 0 63 0 1 4
        16 6 1 1 443 443 1 1 443 2 1 0 0 4 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 0 0 1 0 0 63 0 1 0
        16 4 1 1 443 443 1 1 443 3 1 0 0 4 = false :=
  OsNetAccessSafety.NW4_untrusted_dial

/-- Exact-type restatement of OsNetAccessSafety.NW5_redirect_truth_table. -/
theorem Obl_NW5_redirect_truth_table :
    os_net_access_os_net_redirect_step_typed 0 5 1 1 1 302 0 0 = 1 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 0 302 1 0 = 2 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 0 302 0 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 0 307 1 1 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 8 1 302 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 5 5 1 1 1 302 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 6 1 1 1 302 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 1 200 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 1 307 0 1 = 1 :=
  OsNetAccessSafety.NW5_redirect_truth_table

/-- Exact-type restatement of OsNetAccessSafety.NW6_derive_shapes. -/
theorem Obl_NW6_derive_shapes :
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 4 443 443 443 443 16 4 5 3 4194304 1048576 33554432 8388608 601000 1 1 = true /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 6 1
        1 1 3 0 0 4 443 443 443 443 16 4 5 3 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 0 443 443 443 443 16 4 5 3 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 1 5 0 4194304 1048576 33554432 8388608 601000 1 1 = true /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 1 5 0 4194304 1048576 33554432 8388608 601000 1 0 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 2 5 0 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 1 5 1 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 601000 0 1 1 0 1 0
        1 1 16 16 4 4 1 1 1 0 0 4 4 443 443 443 443 4 4 3 3 1048576 1048576 8388608 8388608 601000 1 1 = false
        :=
  OsNetAccessSafety.NW6_derive_shapes

/-- Exact-type restatement of OsNetAccessSafety.NW7_listen. -/
theorem Obl_NW7_listen :
    os_net_access_os_net_listen_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 8 0 8080
        8080 4 8 8080 2 0 1 = true /\
    os_net_access_os_net_listen_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 1 1 12 0 16 2 8 0 8080
        8080 4 8 8080 2 0 1 = false /\
    os_net_access_os_net_listen_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 1 1 8443
        8443 4 1 8443 2 0 1 = false :=
  OsNetAccessSafety.NW7_listen

/-- Exact-type restatement of OsNetAccessSafety.NW8_tx_chunk. -/
theorem Obl_NW8_tx_chunk :
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = true /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 3 0 27 16 0 16384
        16777216 = false /\
    os_net_access_os_net_tx_chunk_ok_typed 1 1 0 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = true /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 0 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = false /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 2 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = false /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 65537
        16777216 = false :=
  OsNetAccessSafety.NW8_tx_chunk

/-- Exact-type restatement of OsNetAccessSafety.NW9_quota. -/
theorem Obl_NW9_quota :
    os_net_access_os_net_quota_admit_typed 99 1 100 = true /\
    os_net_access_os_net_quota_admit_typed 100 1 100 = false /\
    os_net_access_os_net_quota_admit_typed 0 4503599627370495 4503599627370495 = true /\
    os_net_access_os_net_quota_admit_typed 1 4503599627370495 4503599627370495 = false :=
  OsNetAccessSafety.NW9_quota

/-- Exact-type restatement of OsNetAccessSafety.NW10_chain. -/
theorem Obl_NW10_chain :
    os_net_access_os_net_chain_alive_typed 8 31 31 31 31 31 31 31 31 = true /\
    os_net_access_os_net_chain_alive_typed 8 31 31 31 31 31 31 31 30 = false /\
    os_net_access_os_net_chain_alive_typed 2 31 31 31 0 0 0 0 0 = false /\
    os_net_access_os_net_chain_alive_typed 0 0 0 0 0 0 0 0 0 = true /\
    os_net_access_os_net_chain_alive_typed 9 31 31 31 31 31 31 31 31 = false :=
  OsNetAccessSafety.NW10_chain

/-- Exact-type restatement of OsNetAccessSafety.NW11_zone_vectors. -/
theorem Obl_NW11_zone_vectors :
    os_net_access_os_net_zone_v4_typed 0 0 0 0 = 0 /\
    os_net_access_os_net_zone_v4_typed 0 255 255 255 = 0 /\
    os_net_access_os_net_zone_v4_typed 127 0 0 1 = 1 /\
    os_net_access_os_net_zone_v4_typed 127 255 255 254 = 1 /\
    os_net_access_os_net_zone_v4_typed 10 0 0 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 10 255 255 255 = 2 /\
    os_net_access_os_net_zone_v4_typed 172 15 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 172 16 0 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 172 31 255 255 = 2 /\
    os_net_access_os_net_zone_v4_typed 172 32 0 1 = 3 /\
    os_net_access_os_net_zone_v4_typed 192 168 1 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 100 63 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 100 64 0 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 100 127 255 255 = 2 /\
    os_net_access_os_net_zone_v4_typed 100 128 0 1 = 3 /\
    os_net_access_os_net_zone_v4_typed 100 100 100 200 = 0 /\
    os_net_access_os_net_zone_v4_typed 169 254 169 254 = 0 /\
    os_net_access_os_net_zone_v4_typed 169 254 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 168 63 129 16 = 0 /\
    os_net_access_os_net_zone_v4_typed 168 63 129 17 = 3 /\
    os_net_access_os_net_zone_v4_typed 192 0 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 0 0 170 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 0 2 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 31 196 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 52 193 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 88 99 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 175 48 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 198 17 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 198 18 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 198 19 255 255 = 0 /\
    os_net_access_os_net_zone_v4_typed 198 20 0 1 = 3 /\
    os_net_access_os_net_zone_v4_typed 198 51 100 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 203 0 113 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 223 255 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 224 0 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 240 0 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 255 255 255 255 = 0 /\
    os_net_access_os_net_zone_v4_typed 93 184 216 34 = 3 /\
    os_net_access_os_net_zone_v4_typed 1 1 1 1 = 3 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 0 0 0 = 0 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 0 0 1 = 1 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 0 43518 43518 = 0 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 32512 1 = 1 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 43518 43518 = 0 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 2560 1 = 2 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 23992 55330 = 3 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 65535 0 32512 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 100 65435 0 0 0 0 23992 55330 = 3 /\
    os_net_access_os_net_zone_v6_typed 100 65435 0 0 0 0 43518 43518 = 0 /\
    os_net_access_os_net_zone_v6_typed 100 65435 0 0 0 0 2560 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 100 65435 1 0 0 0 23992 55330 = 0 /\
    os_net_access_os_net_zone_v6_typed 256 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 64512 0 0 0 0 0 0 1 = 2 /\
    os_net_access_os_net_zone_v6_typed 64786 13398 30874 0 0 0 0 1 = 2 /\
    os_net_access_os_net_zone_v6_typed 64768 3778 0 0 0 0 0 596 = 0 /\
    os_net_access_os_net_zone_v6_typed 64800 206 0 0 0 0 0 596 = 0 /\
    os_net_access_os_net_zone_v6_typed 65152 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 65216 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 65282 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 0 16694 58232 32768 25535 16383 64978 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 2 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 511 65535 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 512 0 0 0 0 0 1 = 3 /\
    os_net_access_os_net_zone_v6_typed 8193 3512 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8194 43518 43518 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 16383 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 16383 4096 0 0 0 0 0 1 = 3 /\
    os_net_access_os_net_zone_v6_typed 24320 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 16384 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 9734 10240 544 1 584 6291 9672 6470 = 3 :=
  OsNetAccessSafety.NW11_zone_vectors

/-- Exact-type restatement of OsNetAccessSafety.NW12_session_modes. -/
theorem Obl_NW12_session_modes :
    os_net_access_os_net_session_ok_typed 1 1 0 13 1 1 0 0 1 0 = true /\
    os_net_access_os_net_session_ok_typed 1 1 0 13 1 1 0 0 1 1 = false /\
    os_net_access_os_net_session_ok_typed 3 1 0 13 0 0 1 0 1 0 = true /\
    os_net_access_os_net_session_ok_typed 3 1 0 13 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 0 8 0 0 0 0 0 0 0 0 = true /\
    os_net_access_os_net_session_ok_typed 1 1 0 12 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 1 1 1 0 1 0 = true /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 0 1 1 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 1 0 1 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 1 1 1 13 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 1 1 1 13 1 1 0 1 1 0 = true :=
  OsNetAccessSafety.NW12_session_modes

/-- Exact-type restatement of OsNetAccessSafety.NW13_rx_chunk. -/
theorem Obl_NW13_rx_chunk :
    os_net_access_os_net_rx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 63 0 4096 65536 = true
        /\
    os_net_access_os_net_rx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 4 63 0 4096 65536 =
        false :=
  OsNetAccessSafety.NW13_rx_chunk

/-- Exact-type restatement of OsNetAccessSafety.NW14_admin. -/
theorem Obl_NW14_admin :
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 1 1 1 1 1 1 1 1 1000 0 0 0 2 16 0 16 0 = true /\
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 1 1 1 1 1 1 1 1 1000 0 1 0 2 16 0 16 0 = false /\
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 1 1 1 1 1 1 1 1 1000 0 1 0 2 16 0 16 1 = true /\
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 2 16 0 16 0 = false :=
  OsNetAccessSafety.NW14_admin

/-- Exact-type restatement of OsNetAccessSafety.NW15_revoke. -/
theorem Obl_NW15_revoke :
    os_net_access_os_net_revoke_allowed_core_typed 5 1 5 0 = true /\
    os_net_access_os_net_revoke_allowed_core_typed 5 1 1048576 1 = true /\
    os_net_access_os_net_revoke_allowed_core_typed 2 1 1048576 0 = true /\
    os_net_access_os_net_revoke_allowed_core_typed 6 1 1048576 0 = false :=
  OsNetAccessSafety.NW15_revoke

/-- Exact-type restatement of OsNetAccessSafety.NW16_accept. -/
theorem Obl_NW16_accept :
    os_net_access_os_net_accept_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 1 2 0 4 =
        true /\
    os_net_access_os_net_accept_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 6 1 3 0 4 =
        false /\
    os_net_access_os_net_accept_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 0 2 0 4 =
        false :=
  OsNetAccessSafety.NW16_accept

/-- Exact-type restatement of OsNetAccessSafety.NW17_resolve. -/
theorem Obl_NW17_resolve :
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 3 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 0 1 16 = false /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 3 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 0 0 16 = true /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 0 1 16 = true /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 1 0 16 = false /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 99 0 63 0 1 0 16 1 1
        443 443 1 1 443 1 0 0 16 = false :=
  OsNetAccessSafety.NW17_resolve

/-- Exact-type restatement of OsNetAccessSafety.NW18_provenance_pairs. -/
theorem Obl_NW18_provenance_pairs :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 2 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 3 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 2 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 0 47 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false :=
  OsNetAccessSafety.NW18_provenance_pairs

/-- Exact-type restatement of OsNetAccessSafety.NW19_ip_literal_host. -/
theorem Obl_NW19_ip_literal_host :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 1 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 63 0 1 0 16 4 1 3 443
        443 1 1 443 3 1 1 0 16 = true :=
  OsNetAccessSafety.NW19_ip_literal_host

#print axioms N19_chain_alive_h0
#print axioms N19_chain_alive_h1
#print axioms N19_chain_alive_h2
#print axioms N19_chain_alive_h3
#print axioms N19_chain_alive_h4
#print axioms N19_chain_alive_h5
#print axioms N19_chain_alive_h6
#print axioms N19_chain_alive_h7
#print axioms N19_prov_ok_hwm_sink
#print axioms N19_prov_ok_ceiling
#print axioms N19_zone_ok_bit
#print axioms N19_zone_ok_loopback
#print axioms N19_zone_ok_lan
#print axioms N19_cap_live_nq_rel
#print axioms N19_cap_live_nq_lease
#print axioms N19_cap_live_rel
#print axioms N19_cap_live_lease
#print axioms N19_quota_admit_cur
#print axioms N19_quota_admit_delta
#print axioms N19_chunk_admit_cur
#print axioms N19_chunk_admit_len
#print axioms N19_flow_pair_ok_size
#print axioms N19_resolve_rel
#print axioms N19_resolve_lease
#print axioms N19_resolve_ops
#print axioms N19_resolve_untrusted
#print axioms N19_resolve_scheme_class
#print axioms N19_resolve_scheme
#print axioms N19_resolve_port
#print axioms N19_resolve_host_ip
#print axioms N19_resolve_query_sink
#print axioms N19_resolve_query_prov
#print axioms N19_dial_rel
#print axioms N19_dial_lease
#print axioms N19_dial_ops
#print axioms N19_dial_untrusted
#print axioms N19_dial_scheme_class
#print axioms N19_dial_scheme
#print axioms N19_dial_port
#print axioms N19_dial_host_ip
#print axioms N19_dial_zone_ok
#print axioms N19_dial_plaintext_zone
#print axioms N19_dial_untrusted_public
#print axioms N19_dial_zone_sink
#print axioms N19_dial_prov
#print axioms N19_flow_rel
#print axioms N19_flow_lease
#print axioms N19_flow_port
#print axioms N19_flow_host_ip
#print axioms N19_flow_zone_bit
#print axioms N19_flow_ceiling
#print axioms N19_flow_size
#print axioms N19_session_plain
#print axioms N19_session_tls
#print axioms N19_session_mode1
#print axioms N19_session_mode2
#print axioms N19_session_mode3
#print axioms N19_stream_live_alive
#print axioms N19_stream_live_rel
#print axioms N19_stream_live_lease
#print axioms N19_tx_chunk_alive
#print axioms N19_tx_chunk_rel
#print axioms N19_tx_chunk_lease
#print axioms N19_tx_chunk_hwm_sink
#print axioms N19_tx_chunk_ceiling
#print axioms N19_tx_chunk_sent
#print axioms N19_tx_chunk_len
#print axioms N19_rx_chunk_alive
#print axioms N19_rx_chunk_rel
#print axioms N19_rx_chunk_lease
#print axioms N19_rx_chunk_recv
#print axioms N19_rx_chunk_len
#print axioms N19_listen_rel
#print axioms N19_listen_lease
#print axioms N19_listen_scheme
#print axioms N19_listen_port
#print axioms N19_listen_zone_bit
#print axioms N19_listen_loopback
#print axioms N19_listen_zone_sink
#print axioms N19_accept_rel
#print axioms N19_accept_lease
#print axioms N19_accept_zone_bit
#print axioms N19_accept_loopback
#print axioms N19_accept_zone_sink
#print axioms N19_derive_rel
#print axioms N19_derive_lease
#print axioms N19_derive_ops_subset
#print axioms N19_derive_meta_subset
#print axioms N19_derive_sinks_subset
#print axioms N19_derive_zones_subset
#print axioms N19_derive_schemes_subset
#print axioms N19_derive_scheme_class
#print axioms N19_derive_sticky_untrusted
#print axioms N19_derive_oneshot_shape
#print axioms N19_derive_ports
#print axioms N19_derive_conns
#print axioms N19_derive_redir
#print axioms N19_derive_req
#print axioms N19_derive_resp
#print axioms N19_derive_lease_parent
#print axioms N19_derive_lease_now
#print axioms N19_derive_untrusted_target
#print axioms N19_revoke_authority
#print axioms N19_admin_rel
#print axioms N19_admin_lease
#print axioms N19_admin_quarantine
#print axioms N19_relational_clauses
#print axioms Obl_N1_lifecycle_and_quarantine
#print axioms Obl_N2_zone_classification
#print axioms Obl_N3_zone_sink_confinement
#print axioms Obl_N4_provenance_egress
#print axioms Obl_N5_tls_session_gate
#print axioms Obl_N6_scheme_port_host
#print axioms Obl_N7_untrusted_confinement
#print axioms Obl_N8_derive_attenuation
#print axioms Obl_N9_redirect_policy
#print axioms Obl_N10_stream_liveness_and_quota
#print axioms Obl_N11_flow_pairing
#print axioms Obl_N12_quota_no_overflow
#print axioms Obl_N13_chain_alive_canonical
#print axioms Obl_N14_listen_accept
#print axioms Obl_N15_admin_supervisor_only
#print axioms Obl_N16_deny_by_default_bounds
#print axioms Obl_N18_revoke_authority
#print axioms Obl_NW1_flow_positive
#print axioms Obl_NW2_flow_negatives
#print axioms Obl_NW3_chrome_dial
#print axioms Obl_NW4_untrusted_dial
#print axioms Obl_NW5_redirect_truth_table
#print axioms Obl_NW6_derive_shapes
#print axioms Obl_NW7_listen
#print axioms Obl_NW8_tx_chunk
#print axioms Obl_NW9_quota
#print axioms Obl_NW10_chain
#print axioms Obl_NW11_zone_vectors
#print axioms Obl_NW12_session_modes
#print axioms Obl_NW13_rx_chunk
#print axioms Obl_NW14_admin
#print axioms Obl_NW15_revoke
#print axioms Obl_NW16_accept
#print axioms Obl_NW17_resolve
#print axioms Obl_NW18_provenance_pairs
#print axioms Obl_NW19_ip_literal_host


-- ===========================================================================
-- Redundant-guard equivalence lemmas (design Section 3.5 item 5 exemption list)
-- ===========================================================================
-- Each exempted kernel guard has a `<root>_minus_<guard>_typed` copy of the extracted `_typed` body with
-- exactly that guard level removed (for the scheme-class half of derive's child scheme check, the class
-- level of the inlined os-net-cap-scheme-tls-p body), and a Redundant_ lemma proving the root equal to it
-- on every fixnum input, so removing the guard cannot change any decision.

/-- os-net-dial-allowed-core with the untrusted zone and TLS disjunction level removed. -/
def os_net_access_os_net_dial_allowed_core_minus_untrusted_zone_tls_typed (__xal_var_cap_45_active : Int) (__xal_var_anc_45_alive : Int) (__xal_var_cap_45_boot : Int) (__xal_var_live_45_boot : Int) (__xal_var_cap_45_owner : Int) (__xal_var_caller_45_dom : Int) (__xal_var_cap_45_gen : Int) (__xal_var_caller_45_gen : Int) (__xal_var_cap_45_net_45_ep : Int) (__xal_var_live_45_net_45_ep : Int) (__xal_var_cap_45_slot_45_ep : Int) (__xal_var_live_45_slot_45_ep : Int) (__xal_var_now_45_ms : Int) (__xal_var_lease_45_exp : Int) (__xal_var_quarantined : Int) (__xal_var_dom_45_untrusted : Int) (__xal_var_dom_45_hwm : Int) (__xal_var_dom_45_fhwm : Int) (__xal_var_dom_45_sinks : Int) (__xal_var_cap_45_kind : Int) (__xal_var_cap_45_ops : Int) (__xal_var_cap_45_flags : Int) (__xal_var_cap_45_sinks : Int) (__xal_var_cap_45_zones : Int) (__xal_var_cap_45_schemes : Int) (__xal_var_cap_45_tls : Int) (__xal_var_cap_45_pmin : Int) (__xal_var_cap_45_pmax : Int) (__xal_var_req_45_op : Int) (__xal_var_req_45_scheme : Int) (__xal_var_req_45_port : Int) (__xal_var_req_45_zone : Int) (__xal_var_host_45_match : Int) (__xal_var_host_45_ip : Int) (__xal_var_lo_45_dev : Int) (__xal_var_conn_45_room : Int) : Bool :=
  (if _h : (os_net_access_os_net_cap_live_p_typed __xal_var_cap_45_active __xal_var_anc_45_alive __xal_var_cap_45_boot __xal_var_live_45_boot __xal_var_cap_45_owner __xal_var_caller_45_dom __xal_var_cap_45_gen __xal_var_caller_45_gen __xal_var_cap_45_net_45_ep __xal_var_live_45_net_45_ep __xal_var_cap_45_slot_45_ep __xal_var_live_45_slot_45_ep __xal_var_now_45_ms __xal_var_lease_45_exp __xal_var_quarantined) then (if _h : (os_net_access_os_net_flag_p_typed __xal_var_dom_45_untrusted) then (if _h : (aFxWrap __xal_var_cap_45_kind) = (aFxWrap 0) then (if _h : (os_net_access_os_net_ops_shape_p_typed 0 __xal_var_cap_45_ops) then (if _h : ((decide ((aFxWrap __xal_var_req_45_op) = (aFxWrap 1))) || (decide ((aFxWrap __xal_var_req_45_op) = (aFxWrap 2)))) then (if _h : (aFxWrap (aFxAndInt __xal_var_cap_45_ops __xal_var_req_45_op)) = (aFxWrap __xal_var_req_45_op) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_cap_45_flags 7) then (if _h : (aFxWrap (aFxAndInt __xal_var_cap_45_flags 2)) = (aFxWrap 0) then (if _h : ((decide ((aFxWrap __xal_var_dom_45_untrusted) = (aFxWrap 0))) || ((decide ((aFxWrap (aFxAndInt __xal_var_cap_45_flags 4)) = (aFxWrap 4))) && (decide ((aFxWrap __xal_var_req_45_op) = (aFxWrap 1))))) then (if _h : (os_net_access_os_net_sinks_shape_p_typed __xal_var_cap_45_sinks) then (if _h : (os_net_access_os_net_scheme_tls_ok_typed __xal_var_req_45_scheme __xal_var_cap_45_schemes __xal_var_cap_45_tls) then (if _h : (os_net_access_os_net_port_ok_typed __xal_var_cap_45_pmin __xal_var_cap_45_pmax __xal_var_req_45_port) then (if _h : (aFxWrap __xal_var_host_45_match) = (aFxWrap 1) then (if _h : (os_net_access_os_net_flag_p_typed __xal_var_host_45_ip) then (if _h : (((decide ((aFxWrap __xal_var_host_45_ip) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_cap_45_tls) = (aFxWrap 0)))) || (decide ((aFxWrap __xal_var_cap_45_tls) = (aFxWrap 3)))) then (if _h : (os_net_access_os_net_zone_ok_typed __xal_var_req_45_zone __xal_var_cap_45_zones __xal_var_dom_45_untrusted __xal_var_lo_45_dev) then (if _h : (((decide ((aFxWrap __xal_var_req_45_scheme) < (aFxWrap 8))) || (decide ((aFxWrap __xal_var_req_45_zone) = (aFxWrap 1)))) || (decide ((aFxWrap __xal_var_req_45_zone) = (aFxWrap 2)))) then (if _h : (aFxWrap (aFxAndInt __xal_var_cap_45_sinks (os_net_access_os_net_zone_sink_typed __xal_var_req_45_zone))) = (aFxWrap (os_net_access_os_net_zone_sink_typed __xal_var_req_45_zone)) then (if _h : (os_net_access_os_net_prov_ok_typed __xal_var_dom_45_hwm __xal_var_dom_45_fhwm __xal_var_dom_45_sinks (os_net_access_os_net_zone_sink_typed __xal_var_req_45_zone)) then (if _h : (aFxWrap __xal_var_conn_45_room) >= (aFxWrap 1) then (os_net_access_os_net_valid_ts_p_typed __xal_var_conn_45_room) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false)

/-- os-net-dial-allowed-core with the os-net-flag-p dom-untrusted level removed. -/
def os_net_access_os_net_dial_allowed_core_minus_untrusted_flag_typed (__xal_var_cap_45_active : Int) (__xal_var_anc_45_alive : Int) (__xal_var_cap_45_boot : Int) (__xal_var_live_45_boot : Int) (__xal_var_cap_45_owner : Int) (__xal_var_caller_45_dom : Int) (__xal_var_cap_45_gen : Int) (__xal_var_caller_45_gen : Int) (__xal_var_cap_45_net_45_ep : Int) (__xal_var_live_45_net_45_ep : Int) (__xal_var_cap_45_slot_45_ep : Int) (__xal_var_live_45_slot_45_ep : Int) (__xal_var_now_45_ms : Int) (__xal_var_lease_45_exp : Int) (__xal_var_quarantined : Int) (__xal_var_dom_45_untrusted : Int) (__xal_var_dom_45_hwm : Int) (__xal_var_dom_45_fhwm : Int) (__xal_var_dom_45_sinks : Int) (__xal_var_cap_45_kind : Int) (__xal_var_cap_45_ops : Int) (__xal_var_cap_45_flags : Int) (__xal_var_cap_45_sinks : Int) (__xal_var_cap_45_zones : Int) (__xal_var_cap_45_schemes : Int) (__xal_var_cap_45_tls : Int) (__xal_var_cap_45_pmin : Int) (__xal_var_cap_45_pmax : Int) (__xal_var_req_45_op : Int) (__xal_var_req_45_scheme : Int) (__xal_var_req_45_port : Int) (__xal_var_req_45_zone : Int) (__xal_var_host_45_match : Int) (__xal_var_host_45_ip : Int) (__xal_var_lo_45_dev : Int) (__xal_var_conn_45_room : Int) : Bool :=
  (if _h : (os_net_access_os_net_cap_live_p_typed __xal_var_cap_45_active __xal_var_anc_45_alive __xal_var_cap_45_boot __xal_var_live_45_boot __xal_var_cap_45_owner __xal_var_caller_45_dom __xal_var_cap_45_gen __xal_var_caller_45_gen __xal_var_cap_45_net_45_ep __xal_var_live_45_net_45_ep __xal_var_cap_45_slot_45_ep __xal_var_live_45_slot_45_ep __xal_var_now_45_ms __xal_var_lease_45_exp __xal_var_quarantined) then (if _h : (aFxWrap __xal_var_cap_45_kind) = (aFxWrap 0) then (if _h : (os_net_access_os_net_ops_shape_p_typed 0 __xal_var_cap_45_ops) then (if _h : ((decide ((aFxWrap __xal_var_req_45_op) = (aFxWrap 1))) || (decide ((aFxWrap __xal_var_req_45_op) = (aFxWrap 2)))) then (if _h : (aFxWrap (aFxAndInt __xal_var_cap_45_ops __xal_var_req_45_op)) = (aFxWrap __xal_var_req_45_op) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_cap_45_flags 7) then (if _h : (aFxWrap (aFxAndInt __xal_var_cap_45_flags 2)) = (aFxWrap 0) then (if _h : ((decide ((aFxWrap __xal_var_dom_45_untrusted) = (aFxWrap 0))) || ((decide ((aFxWrap (aFxAndInt __xal_var_cap_45_flags 4)) = (aFxWrap 4))) && (decide ((aFxWrap __xal_var_req_45_op) = (aFxWrap 1))))) then (if _h : (os_net_access_os_net_sinks_shape_p_typed __xal_var_cap_45_sinks) then (if _h : (os_net_access_os_net_scheme_tls_ok_typed __xal_var_req_45_scheme __xal_var_cap_45_schemes __xal_var_cap_45_tls) then (if _h : (os_net_access_os_net_port_ok_typed __xal_var_cap_45_pmin __xal_var_cap_45_pmax __xal_var_req_45_port) then (if _h : (aFxWrap __xal_var_host_45_match) = (aFxWrap 1) then (if _h : (os_net_access_os_net_flag_p_typed __xal_var_host_45_ip) then (if _h : (((decide ((aFxWrap __xal_var_host_45_ip) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_cap_45_tls) = (aFxWrap 0)))) || (decide ((aFxWrap __xal_var_cap_45_tls) = (aFxWrap 3)))) then (if _h : (os_net_access_os_net_zone_ok_typed __xal_var_req_45_zone __xal_var_cap_45_zones __xal_var_dom_45_untrusted __xal_var_lo_45_dev) then (if _h : (((decide ((aFxWrap __xal_var_req_45_scheme) < (aFxWrap 8))) || (decide ((aFxWrap __xal_var_req_45_zone) = (aFxWrap 1)))) || (decide ((aFxWrap __xal_var_req_45_zone) = (aFxWrap 2)))) then (if _h : ((decide ((aFxWrap __xal_var_dom_45_untrusted) = (aFxWrap 0))) || ((decide ((aFxWrap __xal_var_req_45_zone) = (aFxWrap 3))) && (decide ((aFxWrap __xal_var_cap_45_tls) >= (aFxWrap 1))))) then (if _h : (aFxWrap (aFxAndInt __xal_var_cap_45_sinks (os_net_access_os_net_zone_sink_typed __xal_var_req_45_zone))) = (aFxWrap (os_net_access_os_net_zone_sink_typed __xal_var_req_45_zone)) then (if _h : (os_net_access_os_net_prov_ok_typed __xal_var_dom_45_hwm __xal_var_dom_45_fhwm __xal_var_dom_45_sinks (os_net_access_os_net_zone_sink_typed __xal_var_req_45_zone)) then (if _h : (aFxWrap __xal_var_conn_45_room) >= (aFxWrap 1) then (os_net_access_os_net_valid_ts_p_typed __xal_var_conn_45_room) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false)

/-- os-net-cap-scheme-tls-p with its scheme-class level (the tls = 0 branch test) replaced by true. -/
def os_net_access_os_net_cap_scheme_tls_p_minus_scheme_class_typed (__xal_var_cap_45_schemes : Int) (__xal_var_cap_45_tls : Int) : Bool :=
  (if _h : (aFxWrap __xal_var_cap_45_schemes) >= (aFxWrap 1) then (if _h : (aFxWrap __xal_var_cap_45_schemes) <= (aFxWrap 63) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_cap_45_tls 3) then true else false) else false) else false)

/-- os-net-derive-allowed-core with the child's cap-scheme-tls-p check reduced to its range half. -/
def os_net_access_os_net_derive_allowed_core_minus_child_scheme_class_typed (__xal_var_p_45_active : Int) (__xal_var_anc_45_alive : Int) (__xal_var_p_45_boot : Int) (__xal_var_live_45_boot : Int) (__xal_var_p_45_owner : Int) (__xal_var_caller_45_dom : Int) (__xal_var_p_45_gen : Int) (__xal_var_caller_45_gen : Int) (__xal_var_p_45_net_45_ep : Int) (__xal_var_live_45_net_45_ep : Int) (__xal_var_p_45_slot_45_ep : Int) (__xal_var_live_45_slot_45_ep : Int) (__xal_var_now_45_ms : Int) (__xal_var_p_45_lease : Int) (__xal_var_quarantined : Int) (__xal_var_target_45_untrusted : Int) (__xal_var_target_45_net_45_ok : Int) (__xal_var_target_45_slots : Int) (__xal_var_p_45_depth : Int) (__xal_var_p_45_kind : Int) (__xal_var_p_45_ops : Int) (__xal_var_c_45_ops : Int) (__xal_var_p_45_sinks : Int) (__xal_var_c_45_sinks : Int) (__xal_var_p_45_zones : Int) (__xal_var_c_45_zones : Int) (__xal_var_p_45_schemes : Int) (__xal_var_c_45_schemes : Int) (__xal_var_p_45_tls : Int) (__xal_var_p_45_meta : Int) (__xal_var_c_45_meta : Int) (__xal_var_p_45_flags : Int) (__xal_var_c_45_flags : Int) (__xal_var_p_45_pmin : Int) (__xal_var_p_45_pmax : Int) (__xal_var_c_45_pmin : Int) (__xal_var_c_45_pmax : Int) (__xal_var_p_45_conns : Int) (__xal_var_c_45_conns : Int) (__xal_var_p_45_redir : Int) (__xal_var_c_45_redir : Int) (__xal_var_p_45_req : Int) (__xal_var_c_45_req : Int) (__xal_var_p_45_resp : Int) (__xal_var_c_45_resp : Int) (__xal_var_c_45_lease : Int) (__xal_var_host_45_narrow_45_ok : Int) (__xal_var_c_45_host_45_exact : Int) : Bool :=
  (if _h : (os_net_access_os_net_cap_live_p_typed __xal_var_p_45_active __xal_var_anc_45_alive __xal_var_p_45_boot __xal_var_live_45_boot __xal_var_p_45_owner __xal_var_caller_45_dom __xal_var_p_45_gen __xal_var_caller_45_gen __xal_var_p_45_net_45_ep __xal_var_live_45_net_45_ep __xal_var_p_45_slot_45_ep __xal_var_live_45_slot_45_ep __xal_var_now_45_ms __xal_var_p_45_lease __xal_var_quarantined) then (if _h : (aFxWrap __xal_var_now_45_ms) >= (aFxWrap 1) then (if _h : (os_net_access_os_net_flag_p_typed __xal_var_target_45_untrusted) then (if _h : (aFxWrap __xal_var_target_45_net_45_ok) = (aFxWrap 1) then (if _h : (aFxWrap __xal_var_target_45_slots) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_target_45_slots) < (aFxWrap 128) then (if _h : (aFxWrap __xal_var_p_45_depth) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_p_45_depth) < (aFxWrap 8) then (if _h : (aFxWrap __xal_var_p_45_kind) = (aFxWrap 0) then (if _h : (os_net_access_os_net_ops_shape_p_typed 0 __xal_var_p_45_ops) then (if _h : (os_net_access_os_net_ops_shape_p_typed 0 __xal_var_c_45_ops) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_ops __xal_var_p_45_ops)) = (aFxWrap __xal_var_c_45_ops) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_p_45_meta 3) then (if _h : (aFxWrap (aFxAndInt __xal_var_p_45_meta 1)) = (aFxWrap 1) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_c_45_meta 3) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_meta __xal_var_p_45_meta)) = (aFxWrap __xal_var_c_45_meta) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_p_45_flags 7) then (if _h : (aFxWrap (aFxAndInt __xal_var_p_45_flags 3)) = (aFxWrap 0) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_c_45_flags 7) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_flags 2)) = (aFxWrap 0) then (if _h : ((decide ((aFxWrap (aFxAndInt __xal_var_p_45_flags 4)) = (aFxWrap 0))) || (decide ((aFxWrap (aFxAndInt __xal_var_c_45_flags 4)) = (aFxWrap 4)))) then (if _h : ((decide ((aFxWrap (aFxAndInt __xal_var_c_45_flags 1)) = (aFxWrap 0))) || ((((((decide ((aFxWrap __xal_var_c_45_meta) = (aFxWrap 0))) && (decide ((aFxWrap __xal_var_c_45_host_45_exact) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_ops) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_schemes) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_conns) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_redir) = (aFxWrap 0))))) then (if _h : (os_net_access_os_net_sinks_shape_p_typed __xal_var_p_45_sinks) then (if _h : (os_net_access_os_net_sinks_shape_p_typed __xal_var_c_45_sinks) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_sinks __xal_var_p_45_sinks)) = (aFxWrap __xal_var_c_45_sinks) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_p_45_zones 7) then (if _h : (aFxWrap __xal_var_c_45_zones) >= (aFxWrap 1) then (if _h : (aFxWrap __xal_var_c_45_zones) <= (aFxWrap 7) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_zones __xal_var_p_45_zones)) = (aFxWrap __xal_var_c_45_zones) then (if _h : (os_net_access_os_net_cap_scheme_tls_p_typed __xal_var_p_45_schemes __xal_var_p_45_tls) then (if _h : (os_net_access_os_net_cap_scheme_tls_p_minus_scheme_class_typed __xal_var_c_45_schemes __xal_var_p_45_tls) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_schemes __xal_var_p_45_schemes)) = (aFxWrap __xal_var_c_45_schemes) then (if _h : (aFxWrap __xal_var_p_45_pmin) >= (aFxWrap 1) then (if _h : (aFxWrap __xal_var_p_45_pmin) <= (aFxWrap __xal_var_c_45_pmin) then (if _h : (aFxWrap __xal_var_c_45_pmin) <= (aFxWrap __xal_var_c_45_pmax) then (if _h : (aFxWrap __xal_var_c_45_pmax) <= (aFxWrap __xal_var_p_45_pmax) then (if _h : (aFxWrap __xal_var_p_45_pmax) <= (aFxWrap 65535) then (if _h : (aFxWrap __xal_var_c_45_conns) >= (aFxWrap 1) then (if _h : (aFxWrap __xal_var_c_45_conns) <= (aFxWrap __xal_var_p_45_conns) then (if _h : (aFxWrap __xal_var_p_45_conns) <= (aFxWrap 65535) then (if _h : (aFxWrap __xal_var_c_45_redir) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_c_45_redir) <= (aFxWrap __xal_var_p_45_redir) then (if _h : (aFxWrap __xal_var_p_45_redir) <= (aFxWrap 5) then (if _h : (aFxWrap __xal_var_c_45_req) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_c_45_req) <= (aFxWrap __xal_var_p_45_req) then (if _h : (os_net_access_os_net_valid_ts_p_typed __xal_var_p_45_req) then (if _h : (aFxWrap __xal_var_c_45_resp) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_c_45_resp) <= (aFxWrap __xal_var_p_45_resp) then (if _h : (os_net_access_os_net_valid_ts_p_typed __xal_var_p_45_resp) then (if _h : (os_net_access_os_net_valid_ts_p_typed __xal_var_c_45_lease) then (if _h : ((decide ((aFxWrap __xal_var_p_45_lease) = (aFxWrap 0))) || ((decide ((aFxWrap __xal_var_c_45_lease) >= (aFxWrap 1))) && (decide ((aFxWrap __xal_var_c_45_lease) <= (aFxWrap __xal_var_p_45_lease))))) then (if _h : ((decide ((aFxWrap __xal_var_c_45_lease) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_now_45_ms) <= (aFxWrap __xal_var_c_45_lease)))) then (if _h : (aFxWrap __xal_var_host_45_narrow_45_ok) = (aFxWrap 1) then (if _h : (os_net_access_os_net_flag_p_typed __xal_var_c_45_host_45_exact) then ((decide ((aFxWrap __xal_var_target_45_untrusted) = (aFxWrap 0))) || (((((((decide ((aFxWrap (aFxAndInt __xal_var_c_45_flags 4)) = (aFxWrap 4))) && (decide ((aFxWrap __xal_var_c_45_meta) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_c_45_ops) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_zones) = (aFxWrap 4)))) && (decide ((aFxWrap __xal_var_c_45_sinks) = (aFxWrap 16)))) && (decide ((aFxWrap __xal_var_p_45_tls) >= (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_host_45_exact) = (aFxWrap 1))))) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false)

/-- os-net-derive-allowed-core with the c-zones <= 7 level removed. -/
def os_net_access_os_net_derive_allowed_core_minus_child_zones_le7_typed (__xal_var_p_45_active : Int) (__xal_var_anc_45_alive : Int) (__xal_var_p_45_boot : Int) (__xal_var_live_45_boot : Int) (__xal_var_p_45_owner : Int) (__xal_var_caller_45_dom : Int) (__xal_var_p_45_gen : Int) (__xal_var_caller_45_gen : Int) (__xal_var_p_45_net_45_ep : Int) (__xal_var_live_45_net_45_ep : Int) (__xal_var_p_45_slot_45_ep : Int) (__xal_var_live_45_slot_45_ep : Int) (__xal_var_now_45_ms : Int) (__xal_var_p_45_lease : Int) (__xal_var_quarantined : Int) (__xal_var_target_45_untrusted : Int) (__xal_var_target_45_net_45_ok : Int) (__xal_var_target_45_slots : Int) (__xal_var_p_45_depth : Int) (__xal_var_p_45_kind : Int) (__xal_var_p_45_ops : Int) (__xal_var_c_45_ops : Int) (__xal_var_p_45_sinks : Int) (__xal_var_c_45_sinks : Int) (__xal_var_p_45_zones : Int) (__xal_var_c_45_zones : Int) (__xal_var_p_45_schemes : Int) (__xal_var_c_45_schemes : Int) (__xal_var_p_45_tls : Int) (__xal_var_p_45_meta : Int) (__xal_var_c_45_meta : Int) (__xal_var_p_45_flags : Int) (__xal_var_c_45_flags : Int) (__xal_var_p_45_pmin : Int) (__xal_var_p_45_pmax : Int) (__xal_var_c_45_pmin : Int) (__xal_var_c_45_pmax : Int) (__xal_var_p_45_conns : Int) (__xal_var_c_45_conns : Int) (__xal_var_p_45_redir : Int) (__xal_var_c_45_redir : Int) (__xal_var_p_45_req : Int) (__xal_var_c_45_req : Int) (__xal_var_p_45_resp : Int) (__xal_var_c_45_resp : Int) (__xal_var_c_45_lease : Int) (__xal_var_host_45_narrow_45_ok : Int) (__xal_var_c_45_host_45_exact : Int) : Bool :=
  (if _h : (os_net_access_os_net_cap_live_p_typed __xal_var_p_45_active __xal_var_anc_45_alive __xal_var_p_45_boot __xal_var_live_45_boot __xal_var_p_45_owner __xal_var_caller_45_dom __xal_var_p_45_gen __xal_var_caller_45_gen __xal_var_p_45_net_45_ep __xal_var_live_45_net_45_ep __xal_var_p_45_slot_45_ep __xal_var_live_45_slot_45_ep __xal_var_now_45_ms __xal_var_p_45_lease __xal_var_quarantined) then (if _h : (aFxWrap __xal_var_now_45_ms) >= (aFxWrap 1) then (if _h : (os_net_access_os_net_flag_p_typed __xal_var_target_45_untrusted) then (if _h : (aFxWrap __xal_var_target_45_net_45_ok) = (aFxWrap 1) then (if _h : (aFxWrap __xal_var_target_45_slots) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_target_45_slots) < (aFxWrap 128) then (if _h : (aFxWrap __xal_var_p_45_depth) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_p_45_depth) < (aFxWrap 8) then (if _h : (aFxWrap __xal_var_p_45_kind) = (aFxWrap 0) then (if _h : (os_net_access_os_net_ops_shape_p_typed 0 __xal_var_p_45_ops) then (if _h : (os_net_access_os_net_ops_shape_p_typed 0 __xal_var_c_45_ops) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_ops __xal_var_p_45_ops)) = (aFxWrap __xal_var_c_45_ops) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_p_45_meta 3) then (if _h : (aFxWrap (aFxAndInt __xal_var_p_45_meta 1)) = (aFxWrap 1) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_c_45_meta 3) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_meta __xal_var_p_45_meta)) = (aFxWrap __xal_var_c_45_meta) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_p_45_flags 7) then (if _h : (aFxWrap (aFxAndInt __xal_var_p_45_flags 3)) = (aFxWrap 0) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_c_45_flags 7) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_flags 2)) = (aFxWrap 0) then (if _h : ((decide ((aFxWrap (aFxAndInt __xal_var_p_45_flags 4)) = (aFxWrap 0))) || (decide ((aFxWrap (aFxAndInt __xal_var_c_45_flags 4)) = (aFxWrap 4)))) then (if _h : ((decide ((aFxWrap (aFxAndInt __xal_var_c_45_flags 1)) = (aFxWrap 0))) || ((((((decide ((aFxWrap __xal_var_c_45_meta) = (aFxWrap 0))) && (decide ((aFxWrap __xal_var_c_45_host_45_exact) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_ops) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_schemes) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_conns) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_redir) = (aFxWrap 0))))) then (if _h : (os_net_access_os_net_sinks_shape_p_typed __xal_var_p_45_sinks) then (if _h : (os_net_access_os_net_sinks_shape_p_typed __xal_var_c_45_sinks) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_sinks __xal_var_p_45_sinks)) = (aFxWrap __xal_var_c_45_sinks) then (if _h : (os_net_access_os_net_mask_p_typed __xal_var_p_45_zones 7) then (if _h : (aFxWrap __xal_var_c_45_zones) >= (aFxWrap 1) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_zones __xal_var_p_45_zones)) = (aFxWrap __xal_var_c_45_zones) then (if _h : (os_net_access_os_net_cap_scheme_tls_p_typed __xal_var_p_45_schemes __xal_var_p_45_tls) then (if _h : (os_net_access_os_net_cap_scheme_tls_p_typed __xal_var_c_45_schemes __xal_var_p_45_tls) then (if _h : (aFxWrap (aFxAndInt __xal_var_c_45_schemes __xal_var_p_45_schemes)) = (aFxWrap __xal_var_c_45_schemes) then (if _h : (aFxWrap __xal_var_p_45_pmin) >= (aFxWrap 1) then (if _h : (aFxWrap __xal_var_p_45_pmin) <= (aFxWrap __xal_var_c_45_pmin) then (if _h : (aFxWrap __xal_var_c_45_pmin) <= (aFxWrap __xal_var_c_45_pmax) then (if _h : (aFxWrap __xal_var_c_45_pmax) <= (aFxWrap __xal_var_p_45_pmax) then (if _h : (aFxWrap __xal_var_p_45_pmax) <= (aFxWrap 65535) then (if _h : (aFxWrap __xal_var_c_45_conns) >= (aFxWrap 1) then (if _h : (aFxWrap __xal_var_c_45_conns) <= (aFxWrap __xal_var_p_45_conns) then (if _h : (aFxWrap __xal_var_p_45_conns) <= (aFxWrap 65535) then (if _h : (aFxWrap __xal_var_c_45_redir) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_c_45_redir) <= (aFxWrap __xal_var_p_45_redir) then (if _h : (aFxWrap __xal_var_p_45_redir) <= (aFxWrap 5) then (if _h : (aFxWrap __xal_var_c_45_req) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_c_45_req) <= (aFxWrap __xal_var_p_45_req) then (if _h : (os_net_access_os_net_valid_ts_p_typed __xal_var_p_45_req) then (if _h : (aFxWrap __xal_var_c_45_resp) >= (aFxWrap 0) then (if _h : (aFxWrap __xal_var_c_45_resp) <= (aFxWrap __xal_var_p_45_resp) then (if _h : (os_net_access_os_net_valid_ts_p_typed __xal_var_p_45_resp) then (if _h : (os_net_access_os_net_valid_ts_p_typed __xal_var_c_45_lease) then (if _h : ((decide ((aFxWrap __xal_var_p_45_lease) = (aFxWrap 0))) || ((decide ((aFxWrap __xal_var_c_45_lease) >= (aFxWrap 1))) && (decide ((aFxWrap __xal_var_c_45_lease) <= (aFxWrap __xal_var_p_45_lease))))) then (if _h : ((decide ((aFxWrap __xal_var_c_45_lease) = (aFxWrap 0))) || (decide ((aFxWrap __xal_var_now_45_ms) <= (aFxWrap __xal_var_c_45_lease)))) then (if _h : (aFxWrap __xal_var_host_45_narrow_45_ok) = (aFxWrap 1) then (if _h : (os_net_access_os_net_flag_p_typed __xal_var_c_45_host_45_exact) then ((decide ((aFxWrap __xal_var_target_45_untrusted) = (aFxWrap 0))) || (((((((decide ((aFxWrap (aFxAndInt __xal_var_c_45_flags 4)) = (aFxWrap 4))) && (decide ((aFxWrap __xal_var_c_45_meta) = (aFxWrap 0)))) && (decide ((aFxWrap __xal_var_c_45_ops) = (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_zones) = (aFxWrap 4)))) && (decide ((aFxWrap __xal_var_c_45_sinks) = (aFxWrap 16)))) && (decide ((aFxWrap __xal_var_p_45_tls) >= (aFxWrap 1)))) && (decide ((aFxWrap __xal_var_c_45_host_45_exact) = (aFxWrap 1))))) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false) else false)

theorem cap_scheme_minus_scheme_class_iff {cs t : Int} (hcs : inFix61 cs) (ht : inFix61 t) :
    os_net_access_os_net_cap_scheme_tls_p_minus_scheme_class_typed cs t = true <->
      (1 <= cs /\ cs <= 63 /\ 0 <= t /\ t <= 3) := by
  simp only [os_net_access_os_net_cap_scheme_tls_p_minus_scheme_class_typed, dite_false_iff, mask_iff ht fix3, W hcs, W ht, w1, w63, decide_eq_true_eq, and_true]

theorem red_dial_zone_tls {u z lo t cs rs : Int} (hu : u = 0 \/ u = 1) (hz1 : z = 1 -> lo = 1 /\ u = 0)
    (hz2 : z = 2 -> u = 0) (hzl : 1 <= z) (hzh : z <= 3) (hpz : (rs < 8 \/ z = 1) \/ z = 2) (htl : 0 <= t)
    (ht0 : t = 0 -> aFxAndInt cs 7 = 0) (hsub : aFxAndInt cs rs = rs)
    (hrs : rs = 1 \/ rs = 2 \/ rs = 4 \/ rs = 8 \/ rs = 16 \/ rs = 32) (hc1 : 1 <= cs) (hc63 : cs <= 63) :
    u = 0 \/ z = 3 /\ t >= 1 := by
  by_cases hu0 : u = 0
  . exact Or.inl hu0
  . have hz3 : z = 3 := by
      by_cases e1 : z = 1
      . exact absurd (hz1 e1).2 hu0
      . by_cases e2 : z = 2
        . exact absurd (hz2 e2) hu0
        . omega
    refine Or.inr (And.intro hz3 ?_); by_cases ht : t = 0
    . exfalso; have pc := plain_cases hc1 hc63 (ht0 ht); have hs8 : rs < 8 := by omega
      rcases hrs with h | h | h | h | h | h
      . rw [h] at hsub; exact pc.2.1 hsub
      . rw [h] at hsub; exact pc.2.2.1 hsub
      . rw [h] at hsub; exact pc.2.2.2 hsub
      . omega
      . omega
      . omega
    . omega

theorem red_subset_mask0 : forall c : Nat, c < 64 -> forall p : Nat, p < 64 -> aFxAndInt (c : Int) (p : Int) = c ->
    aFxAndInt (p : Int) 7 = 0 -> aFxAndInt (c : Int) 7 = 0 := by
  decide

theorem red_subset_mask1 : forall c : Nat, c < 64 -> forall p : Nat, p < 64 -> aFxAndInt (c : Int) (p : Int) = c ->
    aFxAndInt (p : Int) 56 = 0 -> aFxAndInt (c : Int) 56 = 0 := by
  decide

theorem red_child_class {c p t : Int} (hc1 : 1 <= c) (hc63 : c <= 63) (hp1 : 1 <= p) (hp63 : p <= 63)
    (hp0 : t = 0 -> aFxAndInt p 7 = 0) (hpn : Ne t 0 -> aFxAndInt p 56 = 0) (hsub : aFxAndInt c p = c) :
    (t = 0 -> aFxAndInt c 7 = 0) /\ (Ne t 0 -> aFxAndInt c 56 = 0) := by
  have ec := nat_of (by omega : 0 <= c); have ep := nat_of (by omega : 0 <= p)
  have hs : aFxAndInt (c.toNat : Int) (p.toNat : Int) = (c.toNat : Int) := by rw [ec, ep]; exact hsub
  refine And.intro (fun ht => ?_) (fun ht => ?_)
  . have h := red_subset_mask0 c.toNat (by omega) p.toNat (by omega) hs (by rw [ep]; exact hp0 ht)
    rw [ec] at h; exact h
  . have h := red_subset_mask1 c.toNat (by omega) p.toNat (by omega) hs (by rw [ep]; exact hpn ht)
    rw [ec] at h; exact h

theorem red_child_zones {c p : Int} (hp0 : 0 <= p) (hp7 : p <= 7) (hsub : aFxAndInt c p = c) : c <= 7 := by
  have hpm : Int.emod p 2305843009213693952 = p := Int.emod_eq_of_lt hp0 (by omega)
  have hle : ((Int.emod c 2305843009213693952).toNat &&& (Int.emod p 2305843009213693952).toNat) <= (Int.emod p
      2305843009213693952).toNat := Nat.and_le_right
  have hfix : inFix61 (((Int.emod c 2305843009213693952).toNat &&& (Int.emod p 2305843009213693952).toNat : Nat)
      : Int) := by
    unfold inFix61; rw [hpm] at hle |-; omega
  have e : aFxAndInt c p = (((Int.emod c 2305843009213693952).toNat &&& (Int.emod p 2305843009213693952).toNat : Nat) :
      Int) := W hfix
  rw [hpm] at hle e; omega

theorem dial_minus_untrusted_zone_tls_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
    cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
    req_port req_zone host_match host_ip lo_dev conn_room : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks : inFix61 dom_sinks)
        (h_cap_kind : inFix61 cap_kind)
    (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_cap_sinks : inFix61 cap_sinks)
        (h_cap_zones : inFix61 cap_zones)
    (h_cap_schemes : inFix61 cap_schemes) (h_cap_tls : inFix61 cap_tls) (h_cap_pmin : inFix61 cap_pmin)
        (h_cap_pmax : inFix61 cap_pmax)
    (h_req_op : inFix61 req_op) (h_req_scheme : inFix61 req_scheme) (h_req_port : inFix61 req_port)
        (h_req_zone : inFix61 req_zone)
    (h_host_match : inFix61 host_match) (h_host_ip : inFix61 host_ip) (h_lo_dev : inFix61 lo_dev) (h_conn_room
        : inFix61 conn_room) :
    os_net_access_os_net_dial_allowed_core_minus_untrusted_zone_tls_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
        cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined
        dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes
        cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room =
        true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      cap_kind = 0 /\
      1 <= cap_ops /\
      cap_ops <= 3 /\
      (req_op = 1 \/ req_op = 2) /\
      aFxAndInt cap_ops req_op = req_op /\
      0 <= cap_flags /\
      cap_flags <= 7 /\
      aFxAndInt cap_flags 2 = 0 /\
      (dom_untrusted = 0 \/ aFxAndInt cap_flags 4 = 4 /\ req_op = 1) /\
      (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) /\
      (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32)
          /\
      1 <= cap_schemes /\
      cap_schemes <= 63 /\
      0 <= cap_tls /\
      cap_tls <= 3 /\
      (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
      (Ne cap_tls 0 -> aFxAndInt cap_schemes 56 = 0) /\
      aFxAndInt cap_schemes req_scheme = req_scheme /\
      1 <= cap_pmin /\
      cap_pmin <= req_port /\
      req_port <= cap_pmax /\
      cap_pmax <= 65535 /\
      host_match = 1 /\
      (host_ip = 0 \/ host_ip = 1) /\
      ((host_ip = 0 \/ cap_tls = 0) \/ cap_tls = 3) /\
      1 <= req_zone /\
      req_zone <= 3 /\
      0 <= cap_zones /\
      cap_zones <= 7 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      (lo_dev = 0 \/ lo_dev = 1) /\
      aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) = os_net_access_os_net_zone_bit_typed
          req_zone /\
      (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
      (req_zone = 2 -> dom_untrusted = 0) /\
      ((req_scheme < 8 \/ req_zone = 1) \/ req_zone = 2) /\
      aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) = os_net_access_os_net_zone_sink_typed
          req_zone /\
      0 <= dom_hwm /\
      dom_hwm <= 2 /\
      0 <= dom_fhwm /\
      dom_fhwm <= 1 /\
      0 <= dom_sinks /\
      dom_sinks <= 63 /\
      (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone = 16) /\
      (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
      aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) = os_net_access_os_net_zone_sink_typed
          req_zone /\
      conn_room >= 1 /\
      0 <= conn_room /\
      conn_room <= 4503599627370495) := by
  unfold os_net_access_os_net_dial_allowed_core_minus_untrusted_zone_tls_typed
  simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom
      h_cap_gen h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_quarantined,
      flag_iff h_dom_untrusted, ops0_iff h_cap_ops, mask_iff h_cap_flags fix7, sinks_iff h_cap_sinks, scheme_ok_iff
      h_req_scheme h_cap_schemes h_cap_tls, port_iff h_cap_pmin h_cap_pmax h_req_port, flag_iff h_host_ip, zone_ok_iff
      h_req_zone h_cap_zones h_dom_untrusted h_lo_dev, prov_iff h_dom_hwm h_dom_fhwm h_dom_sinks (zs_fix _),
      valid_ts_iff h_conn_room, W h_cap_active, W h_anc_alive, W h_cap_boot, W h_live_boot, W h_cap_owner, W
      h_caller_dom, W h_cap_gen, W h_caller_gen, W h_cap_net_ep, W h_live_net_ep, W h_cap_slot_ep, W h_live_slot_ep, W
      h_now_ms, W h_lease_exp, W h_quarantined, W h_dom_untrusted, W h_dom_hwm, W h_dom_fhwm, W h_dom_sinks, W
      h_cap_kind, W h_cap_ops, W h_cap_flags, W h_cap_sinks, W h_cap_zones, W h_cap_schemes, W h_cap_tls, W h_cap_pmin,
      W h_cap_pmax, W h_req_op, W h_req_scheme, W h_req_port, W h_req_zone, W h_host_match, W h_host_ip, W h_lo_dev, W
      h_conn_room, w0, w1, w2, w3, w4, w7, w8, w16, w24, w32, w56, w63, w65535, wmax, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem dial_minus_untrusted_flag_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
    cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
    req_port req_zone host_match host_ip lo_dev conn_room : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks : inFix61 dom_sinks)
        (h_cap_kind : inFix61 cap_kind)
    (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_cap_sinks : inFix61 cap_sinks)
        (h_cap_zones : inFix61 cap_zones)
    (h_cap_schemes : inFix61 cap_schemes) (h_cap_tls : inFix61 cap_tls) (h_cap_pmin : inFix61 cap_pmin)
        (h_cap_pmax : inFix61 cap_pmax)
    (h_req_op : inFix61 req_op) (h_req_scheme : inFix61 req_scheme) (h_req_port : inFix61 req_port)
        (h_req_zone : inFix61 req_zone)
    (h_host_match : inFix61 host_match) (h_host_ip : inFix61 host_ip) (h_lo_dev : inFix61 lo_dev) (h_conn_room
        : inFix61 conn_room) :
    os_net_access_os_net_dial_allowed_core_minus_untrusted_flag_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
        cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined
        dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes
        cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room =
        true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0 /\
      cap_kind = 0 /\
      1 <= cap_ops /\
      cap_ops <= 3 /\
      (req_op = 1 \/ req_op = 2) /\
      aFxAndInt cap_ops req_op = req_op /\
      0 <= cap_flags /\
      cap_flags <= 7 /\
      aFxAndInt cap_flags 2 = 0 /\
      (dom_untrusted = 0 \/ aFxAndInt cap_flags 4 = 4 /\ req_op = 1) /\
      (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) /\
      (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32)
          /\
      1 <= cap_schemes /\
      cap_schemes <= 63 /\
      0 <= cap_tls /\
      cap_tls <= 3 /\
      (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
      (Ne cap_tls 0 -> aFxAndInt cap_schemes 56 = 0) /\
      aFxAndInt cap_schemes req_scheme = req_scheme /\
      1 <= cap_pmin /\
      cap_pmin <= req_port /\
      req_port <= cap_pmax /\
      cap_pmax <= 65535 /\
      host_match = 1 /\
      (host_ip = 0 \/ host_ip = 1) /\
      ((host_ip = 0 \/ cap_tls = 0) \/ cap_tls = 3) /\
      1 <= req_zone /\
      req_zone <= 3 /\
      0 <= cap_zones /\
      cap_zones <= 7 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      (lo_dev = 0 \/ lo_dev = 1) /\
      aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) = os_net_access_os_net_zone_bit_typed
          req_zone /\
      (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
      (req_zone = 2 -> dom_untrusted = 0) /\
      ((req_scheme < 8 \/ req_zone = 1) \/ req_zone = 2) /\
      (dom_untrusted = 0 \/ req_zone = 3 /\ cap_tls >= 1) /\
      aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) = os_net_access_os_net_zone_sink_typed
          req_zone /\
      0 <= dom_hwm /\
      dom_hwm <= 2 /\
      0 <= dom_fhwm /\
      dom_fhwm <= 1 /\
      0 <= dom_sinks /\
      dom_sinks <= 63 /\
      (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone = 16) /\
      (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
      aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) = os_net_access_os_net_zone_sink_typed
          req_zone /\
      conn_room >= 1 /\
      0 <= conn_room /\
      conn_room <= 4503599627370495) := by
  unfold os_net_access_os_net_dial_allowed_core_minus_untrusted_flag_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom
      h_cap_gen h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_quarantined,
      flag_iff h_dom_untrusted, ops0_iff h_cap_ops, mask_iff h_cap_flags fix7, sinks_iff h_cap_sinks, scheme_ok_iff
      h_req_scheme h_cap_schemes h_cap_tls, port_iff h_cap_pmin h_cap_pmax h_req_port, flag_iff h_host_ip, zone_ok_iff
      h_req_zone h_cap_zones h_dom_untrusted h_lo_dev, prov_iff h_dom_hwm h_dom_fhwm h_dom_sinks (zs_fix _),
      valid_ts_iff h_conn_room, W h_cap_active, W h_anc_alive, W h_cap_boot, W h_live_boot, W h_cap_owner, W
      h_caller_dom, W h_cap_gen, W h_caller_gen, W h_cap_net_ep, W h_live_net_ep, W h_cap_slot_ep, W h_live_slot_ep, W
      h_now_ms, W h_lease_exp, W h_quarantined, W h_dom_untrusted, W h_dom_hwm, W h_dom_fhwm, W h_dom_sinks, W
      h_cap_kind, W h_cap_ops, W h_cap_flags, W h_cap_sinks, W h_cap_zones, W h_cap_schemes, W h_cap_tls, W h_cap_pmin,
      W h_cap_pmax, W h_req_op, W h_req_scheme, W h_req_port, W h_req_zone, W h_host_match, W h_host_ip, W h_lo_dev, W
      h_conn_room, w0, w1, w2, w3, w4, w7, w8, w16, w24, w32, w56, w63, w65535, wmax, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem derive_minus_child_scheme_class_iff {p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep
    live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
    p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
    c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
    host_narrow_ok c_host_exact : Int}
    (h_p_active : inFix61 p_active) (h_anc_alive : inFix61 anc_alive) (h_p_boot : inFix61 p_boot) (h_live_boot
        : inFix61 live_boot)
    (h_p_owner : inFix61 p_owner) (h_caller_dom : inFix61 caller_dom) (h_p_gen : inFix61 p_gen) (h_caller_gen
        : inFix61 caller_gen)
    (h_p_net_ep : inFix61 p_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_p_slot_ep : inFix61 p_slot_ep)
        (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_p_lease : inFix61 p_lease) (h_quarantined : inFix61 quarantined)
        (h_target_untrusted : inFix61 target_untrusted)
    (h_target_net_ok : inFix61 target_net_ok) (h_target_slots : inFix61 target_slots) (h_p_depth : inFix61
        p_depth) (h_p_kind : inFix61 p_kind)
    (h_p_ops : inFix61 p_ops) (h_c_ops : inFix61 c_ops) (h_p_sinks : inFix61 p_sinks) (h_c_sinks : inFix61
        c_sinks)
    (h_p_zones : inFix61 p_zones) (h_c_zones : inFix61 c_zones) (h_p_schemes : inFix61 p_schemes) (h_c_schemes
        : inFix61 c_schemes)
    (h_p_tls : inFix61 p_tls) (h_p_meta : inFix61 p_meta) (h_c_meta : inFix61 c_meta) (h_p_flags : inFix61
        p_flags)
    (h_c_flags : inFix61 c_flags) (h_p_pmin : inFix61 p_pmin) (h_p_pmax : inFix61 p_pmax) (h_c_pmin : inFix61
        c_pmin)
    (h_c_pmax : inFix61 c_pmax) (h_p_conns : inFix61 p_conns) (h_c_conns : inFix61 c_conns) (h_p_redir :
        inFix61 p_redir)
    (h_c_redir : inFix61 c_redir) (h_p_req : inFix61 p_req) (h_c_req : inFix61 c_req) (h_p_resp : inFix61
        p_resp)
    (h_c_resp : inFix61 c_resp) (h_c_lease : inFix61 c_lease) (h_host_narrow_ok : inFix61 host_narrow_ok)
        (h_c_host_exact : inFix61 c_host_exact) :
    os_net_access_os_net_derive_allowed_core_minus_child_scheme_class_typed p_active anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
        target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones
        p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns
        p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true <->
      (p_active = 1 /\
      anc_alive = 1 /\
      1 <= p_boot /\
      p_boot <= 4503599627370495 /\
      p_boot = live_boot /\
      1 <= p_owner /\
      p_owner <= 4503599627370495 /\
      p_owner = caller_dom /\
      1 <= p_gen /\
      p_gen <= 4503599627370495 /\
      p_gen = caller_gen /\
      1 <= p_net_ep /\
      p_net_ep <= 4503599627370495 /\
      p_net_ep = live_net_ep /\
      1 <= p_slot_ep /\
      p_slot_ep <= 4503599627370495 /\
      p_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= p_lease /\
      p_lease <= 4503599627370495 /\
      (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
      quarantined = 0 /\
      now_ms >= 1 /\
      (target_untrusted = 0 \/ target_untrusted = 1) /\
      target_net_ok = 1 /\
      target_slots >= 0 /\
      target_slots < 128 /\
      p_depth >= 0 /\
      p_depth < 8 /\
      p_kind = 0 /\
      1 <= p_ops /\
      p_ops <= 3 /\
      1 <= c_ops /\
      c_ops <= 3 /\
      aFxAndInt c_ops p_ops = c_ops /\
      0 <= p_meta /\
      p_meta <= 3 /\
      aFxAndInt p_meta 1 = 1 /\
      0 <= c_meta /\
      c_meta <= 3 /\
      aFxAndInt c_meta p_meta = c_meta /\
      0 <= p_flags /\
      p_flags <= 7 /\
      aFxAndInt p_flags 3 = 0 /\
      0 <= c_flags /\
      c_flags <= 7 /\
      aFxAndInt c_flags 2 = 0 /\
      (aFxAndInt p_flags 4 = 0 \/ aFxAndInt c_flags 4 = 4) /\
      (aFxAndInt c_flags 1 = 0 \/ c_meta = 0 /\ c_host_exact = 1 /\ c_ops = 1 /\ c_schemes = 1 /\ c_conns = 1 /\
          c_redir = 0) /\
      (p_sinks = 8 \/ p_sinks = 16 \/ p_sinks = 24) /\
      (c_sinks = 8 \/ c_sinks = 16 \/ c_sinks = 24) /\
      aFxAndInt c_sinks p_sinks = c_sinks /\
      0 <= p_zones /\
      p_zones <= 7 /\
      c_zones >= 1 /\
      c_zones <= 7 /\
      aFxAndInt c_zones p_zones = c_zones /\
      1 <= p_schemes /\
      p_schemes <= 63 /\
      0 <= p_tls /\
      p_tls <= 3 /\
      (p_tls = 0 -> aFxAndInt p_schemes 7 = 0) /\
      (Ne p_tls 0 -> aFxAndInt p_schemes 56 = 0) /\
      1 <= c_schemes /\
      c_schemes <= 63 /\
      0 <= p_tls /\
      p_tls <= 3 /\
      aFxAndInt c_schemes p_schemes = c_schemes /\
      p_pmin >= 1 /\
      p_pmin <= c_pmin /\
      c_pmin <= c_pmax /\
      c_pmax <= p_pmax /\
      p_pmax <= 65535 /\
      c_conns >= 1 /\
      c_conns <= p_conns /\
      p_conns <= 65535 /\
      c_redir >= 0 /\
      c_redir <= p_redir /\
      p_redir <= 5 /\
      c_req >= 0 /\
      c_req <= p_req /\
      0 <= p_req /\
      p_req <= 4503599627370495 /\
      c_resp >= 0 /\
      c_resp <= p_resp /\
      0 <= p_resp /\
      p_resp <= 4503599627370495 /\
      0 <= c_lease /\
      c_lease <= 4503599627370495 /\
      (p_lease = 0 \/ c_lease >= 1 /\ c_lease <= p_lease) /\
      (c_lease = 0 \/ now_ms <= c_lease) /\
      host_narrow_ok = 1 /\
      (c_host_exact = 0 \/ c_host_exact = 1) /\
      (target_untrusted = 0 \/ aFxAndInt c_flags 4 = 4 /\ c_meta = 0 /\ c_ops = 1 /\ c_zones = 4 /\ c_sinks = 16
          /\ p_tls >= 1 /\ c_host_exact = 1)) := by
  unfold os_net_access_os_net_derive_allowed_core_minus_child_scheme_class_typed
  simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_p_active h_anc_alive h_p_boot h_live_boot h_p_owner h_caller_dom h_p_gen
      h_caller_gen h_p_net_ep h_live_net_ep h_p_slot_ep h_live_slot_ep h_now_ms h_p_lease h_quarantined, flag_iff
      h_target_untrusted, ops0_iff h_p_ops, ops0_iff h_c_ops, mask_iff h_p_meta fix3, mask_iff h_c_meta fix3, mask_iff
      h_p_flags fix7, mask_iff h_c_flags fix7, sinks_iff h_p_sinks, sinks_iff h_c_sinks, mask_iff h_p_zones fix7,
      cap_scheme_iff h_p_schemes h_p_tls, cap_scheme_minus_scheme_class_iff h_c_schemes h_p_tls, valid_ts_iff h_p_req,
      valid_ts_iff h_p_resp, valid_ts_iff h_c_lease, flag_iff h_c_host_exact, W h_p_active, W h_anc_alive, W h_p_boot, W
      h_live_boot, W h_p_owner, W h_caller_dom, W h_p_gen, W h_caller_gen, W h_p_net_ep, W h_live_net_ep, W h_p_slot_ep,
      W h_live_slot_ep, W h_now_ms, W h_p_lease, W h_quarantined, W h_target_untrusted, W h_target_net_ok, W
      h_target_slots, W h_p_depth, W h_p_kind, W h_p_ops, W h_c_ops, W h_p_sinks, W h_c_sinks, W h_p_zones, W h_c_zones,
      W h_p_schemes, W h_c_schemes, W h_p_tls, W h_p_meta, W h_c_meta, W h_p_flags, W h_c_flags, W h_p_pmin, W h_p_pmax,
      W h_c_pmin, W h_c_pmax, W h_p_conns, W h_c_conns, W h_p_redir, W h_c_redir, W h_p_req, W h_c_req, W h_p_resp, W
      h_c_resp, W h_c_lease, W h_host_narrow_ok, W h_c_host_exact, w0, w1, w2, w3, w4, w5, w7, w8, w16, w24, w56, w63,
      w128, w65535, wmax, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true, and_true, true_and, implies_true,
      Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or, false_and]

theorem derive_minus_child_zones_le7_iff {p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep
    live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
    p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
    c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
    host_narrow_ok c_host_exact : Int}
    (h_p_active : inFix61 p_active) (h_anc_alive : inFix61 anc_alive) (h_p_boot : inFix61 p_boot) (h_live_boot
        : inFix61 live_boot)
    (h_p_owner : inFix61 p_owner) (h_caller_dom : inFix61 caller_dom) (h_p_gen : inFix61 p_gen) (h_caller_gen
        : inFix61 caller_gen)
    (h_p_net_ep : inFix61 p_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_p_slot_ep : inFix61 p_slot_ep)
        (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_p_lease : inFix61 p_lease) (h_quarantined : inFix61 quarantined)
        (h_target_untrusted : inFix61 target_untrusted)
    (h_target_net_ok : inFix61 target_net_ok) (h_target_slots : inFix61 target_slots) (h_p_depth : inFix61
        p_depth) (h_p_kind : inFix61 p_kind)
    (h_p_ops : inFix61 p_ops) (h_c_ops : inFix61 c_ops) (h_p_sinks : inFix61 p_sinks) (h_c_sinks : inFix61
        c_sinks)
    (h_p_zones : inFix61 p_zones) (h_c_zones : inFix61 c_zones) (h_p_schemes : inFix61 p_schemes) (h_c_schemes
        : inFix61 c_schemes)
    (h_p_tls : inFix61 p_tls) (h_p_meta : inFix61 p_meta) (h_c_meta : inFix61 c_meta) (h_p_flags : inFix61
        p_flags)
    (h_c_flags : inFix61 c_flags) (h_p_pmin : inFix61 p_pmin) (h_p_pmax : inFix61 p_pmax) (h_c_pmin : inFix61
        c_pmin)
    (h_c_pmax : inFix61 c_pmax) (h_p_conns : inFix61 p_conns) (h_c_conns : inFix61 c_conns) (h_p_redir :
        inFix61 p_redir)
    (h_c_redir : inFix61 c_redir) (h_p_req : inFix61 p_req) (h_c_req : inFix61 c_req) (h_p_resp : inFix61
        p_resp)
    (h_c_resp : inFix61 c_resp) (h_c_lease : inFix61 c_lease) (h_host_narrow_ok : inFix61 host_narrow_ok)
        (h_c_host_exact : inFix61 c_host_exact) :
    os_net_access_os_net_derive_allowed_core_minus_child_zones_le7_typed p_active anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
        target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones
        p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns
        p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true <->
      (p_active = 1 /\
      anc_alive = 1 /\
      1 <= p_boot /\
      p_boot <= 4503599627370495 /\
      p_boot = live_boot /\
      1 <= p_owner /\
      p_owner <= 4503599627370495 /\
      p_owner = caller_dom /\
      1 <= p_gen /\
      p_gen <= 4503599627370495 /\
      p_gen = caller_gen /\
      1 <= p_net_ep /\
      p_net_ep <= 4503599627370495 /\
      p_net_ep = live_net_ep /\
      1 <= p_slot_ep /\
      p_slot_ep <= 4503599627370495 /\
      p_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= p_lease /\
      p_lease <= 4503599627370495 /\
      (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
      quarantined = 0 /\
      now_ms >= 1 /\
      (target_untrusted = 0 \/ target_untrusted = 1) /\
      target_net_ok = 1 /\
      target_slots >= 0 /\
      target_slots < 128 /\
      p_depth >= 0 /\
      p_depth < 8 /\
      p_kind = 0 /\
      1 <= p_ops /\
      p_ops <= 3 /\
      1 <= c_ops /\
      c_ops <= 3 /\
      aFxAndInt c_ops p_ops = c_ops /\
      0 <= p_meta /\
      p_meta <= 3 /\
      aFxAndInt p_meta 1 = 1 /\
      0 <= c_meta /\
      c_meta <= 3 /\
      aFxAndInt c_meta p_meta = c_meta /\
      0 <= p_flags /\
      p_flags <= 7 /\
      aFxAndInt p_flags 3 = 0 /\
      0 <= c_flags /\
      c_flags <= 7 /\
      aFxAndInt c_flags 2 = 0 /\
      (aFxAndInt p_flags 4 = 0 \/ aFxAndInt c_flags 4 = 4) /\
      (aFxAndInt c_flags 1 = 0 \/ c_meta = 0 /\ c_host_exact = 1 /\ c_ops = 1 /\ c_schemes = 1 /\ c_conns = 1 /\
          c_redir = 0) /\
      (p_sinks = 8 \/ p_sinks = 16 \/ p_sinks = 24) /\
      (c_sinks = 8 \/ c_sinks = 16 \/ c_sinks = 24) /\
      aFxAndInt c_sinks p_sinks = c_sinks /\
      0 <= p_zones /\
      p_zones <= 7 /\
      c_zones >= 1 /\
      aFxAndInt c_zones p_zones = c_zones /\
      1 <= p_schemes /\
      p_schemes <= 63 /\
      0 <= p_tls /\
      p_tls <= 3 /\
      (p_tls = 0 -> aFxAndInt p_schemes 7 = 0) /\
      (Ne p_tls 0 -> aFxAndInt p_schemes 56 = 0) /\
      1 <= c_schemes /\
      c_schemes <= 63 /\
      0 <= p_tls /\
      p_tls <= 3 /\
      (p_tls = 0 -> aFxAndInt c_schemes 7 = 0) /\
      (Ne p_tls 0 -> aFxAndInt c_schemes 56 = 0) /\
      aFxAndInt c_schemes p_schemes = c_schemes /\
      p_pmin >= 1 /\
      p_pmin <= c_pmin /\
      c_pmin <= c_pmax /\
      c_pmax <= p_pmax /\
      p_pmax <= 65535 /\
      c_conns >= 1 /\
      c_conns <= p_conns /\
      p_conns <= 65535 /\
      c_redir >= 0 /\
      c_redir <= p_redir /\
      p_redir <= 5 /\
      c_req >= 0 /\
      c_req <= p_req /\
      0 <= p_req /\
      p_req <= 4503599627370495 /\
      c_resp >= 0 /\
      c_resp <= p_resp /\
      0 <= p_resp /\
      p_resp <= 4503599627370495 /\
      0 <= c_lease /\
      c_lease <= 4503599627370495 /\
      (p_lease = 0 \/ c_lease >= 1 /\ c_lease <= p_lease) /\
      (c_lease = 0 \/ now_ms <= c_lease) /\
      host_narrow_ok = 1 /\
      (c_host_exact = 0 \/ c_host_exact = 1) /\
      (target_untrusted = 0 \/ aFxAndInt c_flags 4 = 4 /\ c_meta = 0 /\ c_ops = 1 /\ c_zones = 4 /\ c_sinks = 16
          /\ p_tls >= 1 /\ c_host_exact = 1)) := by
  unfold os_net_access_os_net_derive_allowed_core_minus_child_zones_le7_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_p_active h_anc_alive h_p_boot h_live_boot h_p_owner h_caller_dom h_p_gen
      h_caller_gen h_p_net_ep h_live_net_ep h_p_slot_ep h_live_slot_ep h_now_ms h_p_lease h_quarantined, flag_iff
      h_target_untrusted, ops0_iff h_p_ops, ops0_iff h_c_ops, mask_iff h_p_meta fix3, mask_iff h_c_meta fix3, mask_iff
      h_p_flags fix7, mask_iff h_c_flags fix7, sinks_iff h_p_sinks, sinks_iff h_c_sinks, mask_iff h_p_zones fix7,
      cap_scheme_iff h_p_schemes h_p_tls, cap_scheme_iff h_c_schemes h_p_tls, valid_ts_iff h_p_req, valid_ts_iff
      h_p_resp, valid_ts_iff h_c_lease, flag_iff h_c_host_exact, W h_p_active, W h_anc_alive, W h_p_boot, W h_live_boot,
      W h_p_owner, W h_caller_dom, W h_p_gen, W h_caller_gen, W h_p_net_ep, W h_live_net_ep, W h_p_slot_ep, W
      h_live_slot_ep, W h_now_ms, W h_p_lease, W h_quarantined, W h_target_untrusted, W h_target_net_ok, W
      h_target_slots, W h_p_depth, W h_p_kind, W h_p_ops, W h_c_ops, W h_p_sinks, W h_c_sinks, W h_p_zones, W h_c_zones,
      W h_p_schemes, W h_c_schemes, W h_p_tls, W h_p_meta, W h_c_meta, W h_p_flags, W h_c_flags, W h_p_pmin, W h_p_pmax,
      W h_c_pmin, W h_c_pmax, W h_p_conns, W h_c_conns, W h_p_redir, W h_c_redir, W h_p_req, W h_c_req, W h_p_resp, W
      h_c_resp, W h_c_lease, W h_host_narrow_ok, W h_c_host_exact, w0, w1, w2, w3, w4, w5, w7, w8, w16, w24, w56, w63,
      w128, w65535, wmax, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true, and_true, true_and, implies_true,
      Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or, false_and]

/-- Exempt guard: dial's untrusted zone and TLS disjunction is implied by zone-ok and the scheme class. -/
theorem Redundant_dial_allowed_core_untrusted_zone_tls :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
        cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
        cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61
        cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61
        caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep ->
        inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags ->
        inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin ->
        inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 req_zone ->
        inFix61 host_match -> inFix61 host_ip -> inFix61 lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined
          dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes
          cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room =
          os_net_access_os_net_dial_allowed_core_minus_untrusted_zone_tls_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
          lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip
          lo_dev conn_room := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36
  apply Bool.eq_iff_iff.mpr
  rw [dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    h29 h30 h31 h32 h33 h34 h35 h36, dial_minus_untrusted_zone_tls_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36]
  constructor
  . intro H; repeat (refine And.intro H.1 ?_; replace H := H.2)
    replace H := H.2; repeat (refine And.intro H.1 ?_; replace H := H.2)
    exact H
  . intro H; have K1 := H.2.2.2.2.2.2.2.2.2.2; have K2 := K1.2.2.2.2.2.2.2.2.2.2; have K3 := K2.2.2.2.2.2.2.2.2.2.2
    have K4 := K3.2.2.2.2.2.2.2.2.2.2; have K5 := K4.2.2.2.2.2.2.2.2.2.2
    have g := red_dial_zone_tls K5.2.2.2.1 K5.2.2.2.2.2.2.1 K5.2.2.2.2.2.2.2.1 K4.2.2.2.2.2.2.2.2.2.1 K5.1
      K5.2.2.2.2.2.2.2.2.1 K3.2.2.2.2.2.2.2.1 K3.2.2.2.2.2.2.2.2.2.1 K4.2.1 K3.2.2.2.2.1 K3.2.2.2.2.2.1 K3.2.2.2.2.2.2.1
    repeat (refine And.intro H.1 ?_; replace H := H.2)
    refine And.intro g ?_; exact H

/-- Exempt guard: dial's os-net-flag-p dom-untrusted is implied by zone-ok. -/
theorem Redundant_dial_allowed_core_untrusted_flag :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
        cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
        cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61
        cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61
        caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep ->
        inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags ->
        inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin ->
        inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 req_zone ->
        inFix61 host_match -> inFix61 host_ip -> inFix61 lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
          cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined
          dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes
          cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room =
          os_net_access_os_net_dial_allowed_core_minus_untrusted_flag_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
          lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip
          lo_dev conn_room := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36
  apply Bool.eq_iff_iff.mpr
  rw [dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    h29 h30 h31 h32 h33 h34 h35 h36, dial_minus_untrusted_flag_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36]
  constructor
  . intro H; repeat (refine And.intro H.1 ?_; replace H := H.2)
    replace H := H.2; repeat (refine And.intro H.1 ?_; replace H := H.2)
    exact H
  . intro H; have K1 := H.2.2.2.2.2.2.2.2.2.2; have K2 := K1.2.2.2.2.2.2.2.2.2.2; have K3 := K2.2.2.2.2.2.2.2.2.2.2
    have K4 := K3.2.2.2.2.2.2.2.2.2.2; have K5 := K4.2.2.2.2.2.2.2.2.2.2; have g := K5.2.2.1
    repeat (refine And.intro H.1 ?_; replace H := H.2)
    refine And.intro g ?_; exact H

/-- Exempt guard: the scheme-class half of derive's child check is implied by the subset check and the parent's class. -/
theorem Redundant_derive_allowed_core_child_scheme_class :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
        live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops
        c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
        p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
        c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61 live_boot ->
        inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61 p_net_ep ->
        inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 p_lease ->
        inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61 target_slots ->
        inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks -> inFix61 c_sinks
        -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes -> inFix61 p_tls ->
        inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61 p_pmin -> inFix61 p_pmax
        -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns -> inFix61 p_redir -> inFix61
        c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61 c_resp -> inFix61 c_lease ->
        inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom p_gen
          caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted
          target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes
          c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir
          c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
          os_net_access_os_net_derive_allowed_core_minus_child_scheme_class_typed p_active anc_alive p_boot
          live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease
          quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks
          p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
          p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48
  apply Bool.eq_iff_iff.mpr
  rw [derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48, derive_minus_child_scheme_class_iff
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48]
  constructor
  . intro H; repeat (refine And.intro H.1 ?_; replace H := H.2)
    replace H := H.2.2; repeat (refine And.intro H.1 ?_; replace H := H.2)
    exact H
  . intro H; have K1 := H.2.2.2.2.2.2.2.2.2.2; have K2 := K1.2.2.2.2.2.2.2.2.2.2; have K3 := K2.2.2.2.2.2.2.2.2.2.2
    have K4 := K3.2.2.2.2.2.2.2.2.2.2; have K5 := K4.2.2.2.2.2.2.2.2.2.2; have K6 := K5.2.2.2.2.2.2.2.2.2.2
    have g := red_child_class K6.2.2.2.2.1 K6.2.2.2.2.2.1 K5.2.2.2.2.2.2.2.2.1 K5.2.2.2.2.2.2.2.2.2.1 K6.2.2.1
      K6.2.2.2.1 K6.2.2.2.2.2.2.2.2.1; repeat (refine And.intro H.1 ?_; replace H := H.2)
    refine And.intro g.1 ?_; refine And.intro g.2 ?_; exact H

/-- Exempt guard: derive's c-zones <= 7 is implied by the subset check against the parent's 3-bit zone mask. -/
theorem Redundant_derive_allowed_core_child_zones_le7 :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
        live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops
        c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
        p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
        c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61 live_boot ->
        inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61 p_net_ep ->
        inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 p_lease ->
        inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61 target_slots ->
        inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks -> inFix61 c_sinks
        -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes -> inFix61 p_tls ->
        inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61 p_pmin -> inFix61 p_pmax
        -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns -> inFix61 p_redir -> inFix61
        c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61 c_resp -> inFix61 c_lease ->
        inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom p_gen
          caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted
          target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes
          c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir
          c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
          os_net_access_os_net_derive_allowed_core_minus_child_zones_le7_typed p_active anc_alive p_boot live_boot
          p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease
          quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks
          p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
          p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48
  apply Bool.eq_iff_iff.mpr
  rw [derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48, derive_minus_child_zones_le7_iff h1
    h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
    h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48]
  constructor
  . intro H; repeat (refine And.intro H.1 ?_; replace H := H.2)
    replace H := H.2; repeat (refine And.intro H.1 ?_; replace H := H.2)
    exact H
  . intro H; have K1 := H.2.2.2.2.2.2.2.2.2.2; have K2 := K1.2.2.2.2.2.2.2.2.2.2; have K3 := K2.2.2.2.2.2.2.2.2.2.2
    have K4 := K3.2.2.2.2.2.2.2.2.2.2; have K5 := K4.2.2.2.2.2.2.2.2.2.2
    have g := red_child_zones K5.2.2.2.1 K5.2.2.2.2.1 K5.2.2.2.2.2.2.1
    repeat (refine And.intro H.1 ?_; replace H := H.2)
    refine And.intro g ?_; exact H

#print axioms cap_scheme_minus_scheme_class_iff
#print axioms red_dial_zone_tls
#print axioms red_subset_mask0
#print axioms red_subset_mask1
#print axioms red_child_class
#print axioms red_child_zones
#print axioms dial_minus_untrusted_zone_tls_iff
#print axioms dial_minus_untrusted_flag_iff
#print axioms derive_minus_child_scheme_class_iff
#print axioms derive_minus_child_zones_le7_iff
#print axioms Redundant_dial_allowed_core_untrusted_zone_tls
#print axioms Redundant_dial_allowed_core_untrusted_flag
#print axioms Redundant_derive_allowed_core_child_scheme_class
#print axioms Redundant_derive_allowed_core_child_zones_le7

end OsNetAccessObligations
