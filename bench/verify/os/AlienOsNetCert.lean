-- Mechanically emitted by lib/os/net_cert.aln (Lean 4 Init only, 0 sorry).
-- Specification: docs/ALIEN-OS-NETWORKING-DESIGN.md sections 3.5, 9.1, 9.3, Appendix A.3.
import AlienPrelude
import OsNetAccessExtracted

namespace AlienOsNetCert

open AlienPrelude
open OsNetAccessExtracted

structure NetDomainRec where
  dom_id : Int
  untrusted : Bool
  net_recv_ok : Bool
  deriving DecidableEq, Repr

structure NetGrantRec where
  dom_id : Int
  grant_id : Int
  cap_kind : Int
  op_mask : Int
  sink_mask : Int
  zone_mask : Int
  scheme_mask : Int
  tls_mode : Int
  meta_mask : Int
  flags : Int
  port_min : Int
  port_max : Int
  max_conns : Int
  max_redirects : Int
  max_req_bytes : Int
  max_resp_bytes : Int
  flow_method : Int
  deriving DecidableEq, Repr

def aosn1_demo_t1_digest : String := "285fba569c1866b8133a52c92cef216e162ecca6236745459fe7eb115dd2553d"
def aosn1_demo_t3w_digest : String := "96b9311edabe137ef03bb1914ecab2a4a11443b620ca0b78e2029a0ee2b51875"
def aosn1_demo_t2h_digest : String := "1954fca4de94ef3c8328d450d72511ca915be7fc6d10926bde114c5b115827dd"
def pin_rfc8032_t1_digest : String := "6b501b54c82345340c5b01e2178a05cf1e3b798c78b296cbf974b2b20d7fcf57"
def aosca1_empty_digest : String := "ddc372d5cc0465c7a7a5dcb2ad4fb99ad27eb7a13f88be4d93b9d497b3620960"

def t1Domains : List NetDomainRec := [
  { dom_id := 3, untrusted := false, net_recv_ok := false },
  { dom_id := 9, untrusted := false, net_recv_ok := true }
]

def t1Grants : List NetGrantRec := [
  { dom_id := 9, grant_id := 1, cap_kind := 0, op_mask := 1, sink_mask := 16, zone_mask := 2, scheme_mask := 32, tls_mode := 0, meta_mask := 0, flags := 0, port_min := 9000, port_max := 9000, max_conns := 1, max_redirects := 0, max_req_bytes := 65536, max_resp_bytes := 65536, flow_method := 0 }
]

def t3wDomains : List NetDomainRec := [
  { dom_id := 3, untrusted := false, net_recv_ok := false },
  { dom_id := 5, untrusted := false, net_recv_ok := true }
]

def t3wGrants : List NetGrantRec := [
  { dom_id := 5, grant_id := 1, cap_kind := 0, op_mask := 1, sink_mask := 16, zone_mask := 4, scheme_mask := 1, tls_mode := 1, meta_mask := 3, flags := 0, port_min := 443, port_max := 443, max_conns := 16, max_redirects := 0, max_req_bytes := 4194304, max_resp_bytes := 33554432, flow_method := 0 }
]

def t2hDomains : List NetDomainRec := [
  { dom_id := 3, untrusted := false, net_recv_ok := false },
  { dom_id := 5, untrusted := false, net_recv_ok := true },
  { dom_id := 6, untrusted := false, net_recv_ok := true }
]

def t2hGrants : List NetGrantRec := [
  { dom_id := 5, grant_id := 1, cap_kind := 0, op_mask := 1, sink_mask := 16, zone_mask := 4, scheme_mask := 1, tls_mode := 1, meta_mask := 3, flags := 0, port_min := 443, port_max := 443, max_conns := 16, max_redirects := 0, max_req_bytes := 4194304, max_resp_bytes := 33554432, flow_method := 0 },
  { dom_id := 6, grant_id := 1, cap_kind := 0, op_mask := 2, sink_mask := 16, zone_mask := 4, scheme_mask := 1, tls_mode := 1, meta_mask := 0, flags := 0, port_min := 443, port_max := 443, max_conns := 2, max_redirects := 0, max_req_bytes := 16777216, max_resp_bytes := 65536, flow_method := 1 }
]

theorem mem_cons_elim {a : Type} {x y : a} {xs : List a} (h : List.Mem x (y :: xs)) :
    x = y \/ List.Mem x xs := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

theorem not_mem_nil_elim {a : Type} {x : a} (h : List.Mem x []) : False := by
  cases h

private def inFix61 (x : Int) : Prop :=
  -(2 ^ 60 : Int) <= x /\ x < (2 ^ 60 : Int)

private theorem aFxWrap_eq_of_inFix61 {x : Int} (h : inFix61 x) : aFxWrap x = x := by
  dsimp only [aFxWrap, aFxHalf, aFxModVal]
  have h1 : -(2 ^ 60 : Int) <= x := h.1
  have h2 : x < (2 ^ 60 : Int) := h.2
  have hm : x.emod 2305843009213693952 = x % 2305843009213693952 := rfl
  rw [hm]
  split <;> omega

private theorem dite_true_iff {p : Prop} [Decidable p] {b : Bool} :
    (if _ : p then b else false) = true <-> p /\ b = true := by
  by_cases hp : p <;> simp [hp]

private theorem zone_eq_of_mask4 {z : Int} (hz : inFix61 z) (untr lo : Int)
    (h : os_net_access_os_net_zone_ok_typed z 4 untr lo = true) : z = 3 := by
  unfold os_net_access_os_net_zone_ok_typed at h
  simp only [dite_true_iff, aFxWrap_eq_of_inFix61 hz] at h
  have hw1 : aFxWrap 1 = 1 := by decide
  have hw3 : aFxWrap 3 = 3 := by decide
  have hlo : 1 <= z := by have h1 := h.1; rw [hw1] at h1; exact h1
  have hhi : z <= 3 := by have h2 := h.2.1; rw [hw3] at h2; exact h2
  have hcases : z = 1 \/ z = 2 \/ z = 3 := by omega
  have hbit := h.2.2.2.2.2.1
  rcases hcases with rfl | rfl | rfl
  . exfalso; revert hbit; decide
  . exfalso; revert hbit; decide
  . rfl

private theorem zone_eq_of_mask2 {z : Int} (hz : inFix61 z) (untr lo : Int)
    (h : os_net_access_os_net_zone_ok_typed z 2 untr lo = true) : z = 2 := by
  unfold os_net_access_os_net_zone_ok_typed at h
  simp only [dite_true_iff, aFxWrap_eq_of_inFix61 hz] at h
  have hw1 : aFxWrap 1 = 1 := by decide
  have hw3 : aFxWrap 3 = 3 := by decide
  have hlo : 1 <= z := by have h1 := h.1; rw [hw1] at h1; exact h1
  have hhi : z <= 3 := by have h2 := h.2.1; rw [hw3] at h2; exact h2
  have hcases : z = 1 \/ z = 2 \/ z = 3 := by omega
  have hbit := h.2.2.2.2.2.1
  rcases hcases with rfl | rfl | rfl
  . exfalso; revert hbit; decide
  . rfl
  . exfalso; revert hbit; decide

private theorem scheme_eq_of_mask1 {s : Int} (hs : inFix61 s)
    (h : os_net_access_os_net_scheme_tls_ok_typed s 1 1 = true) : s = 1 := by
  unfold os_net_access_os_net_scheme_tls_ok_typed os_net_access_os_net_bit_p_typed at h
  simp only [dite_true_iff, Bool.and_eq_true, decide_eq_true_eq, aFxWrap_eq_of_inFix61 hs] at h
  have hw1 : aFxWrap 1 = 1 := by decide
  have hw32 : aFxWrap 32 = 32 := by decide
  have hlo : 1 <= s := by have h1 := h.1.1.1; rw [hw1] at h1; exact h1
  have hhi : s <= 32 := by have h2 := h.1.1.2; rw [hw32] at h2; exact h2
  have hsub := h.2.2
  have hcases : s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 \/ s = 8 \/
                s = 9 \/ s = 10 \/ s = 11 \/ s = 12 \/ s = 13 \/ s = 14 \/ s = 15 \/ s = 16 \/
                s = 17 \/ s = 18 \/ s = 19 \/ s = 20 \/ s = 21 \/ s = 22 \/ s = 23 \/ s = 24 \/
                s = 25 \/ s = 26 \/ s = 27 \/ s = 28 \/ s = 29 \/ s = 30 \/ s = 31 \/ s = 32 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (exfalso; revert hsub; decide)

private theorem scheme_eq_of_mask32 {s : Int} (hs : inFix61 s)
    (h : os_net_access_os_net_scheme_tls_ok_typed s 32 0 = true) : s = 32 := by
  unfold os_net_access_os_net_scheme_tls_ok_typed os_net_access_os_net_bit_p_typed at h
  simp only [dite_true_iff, Bool.and_eq_true, decide_eq_true_eq, aFxWrap_eq_of_inFix61 hs] at h
  have hw1 : aFxWrap 1 = 1 := by decide
  have hw32 : aFxWrap 32 = 32 := by decide
  have hlo : 1 <= s := by have h1 := h.1.1.1; rw [hw1] at h1; exact h1
  have hhi : s <= 32 := by have h2 := h.1.1.2; rw [hw32] at h2; exact h2
  have hsub := h.2.2
  have hcases : s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 \/ s = 8 \/
                s = 9 \/ s = 10 \/ s = 11 \/ s = 12 \/ s = 13 \/ s = 14 \/ s = 15 \/ s = 16 \/
                s = 17 \/ s = 18 \/ s = 19 \/ s = 20 \/ s = 21 \/ s = 22 \/ s = 23 \/ s = 24 \/
                s = 25 \/ s = 26 \/ s = 27 \/ s = 28 \/ s = 29 \/ s = 30 \/ s = 31 \/ s = 32 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (exfalso; revert hsub; decide)

private theorem port_eq_of_eq {p k : Int} (hp : inFix61 p) (hk : inFix61 k)
    (h : os_net_access_os_net_port_ok_typed k k p = true) : p = k := by
  unfold os_net_access_os_net_port_ok_typed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, aFxWrap_eq_of_inFix61 hp, aFxWrap_eq_of_inFix61 hk] at h
  omega

-- All three AOSN1 demo policy digests, the RFC 8032 key pin, and empty AOSCA1 digest are pinned.
theorem manifest_aosn1_digests_pinned :
    aosn1_demo_t1_digest = "285fba569c1866b8133a52c92cef216e162ecca6236745459fe7eb115dd2553d" /\
    aosn1_demo_t3w_digest = "96b9311edabe137ef03bb1914ecab2a4a11443b620ca0b78e2029a0ee2b51875" /\
    aosn1_demo_t2h_digest = "1954fca4de94ef3c8328d450d72511ca915be7fc6d10926bde114c5b115827dd" /\
    pin_rfc8032_t1_digest = "6b501b54c82345340c5b01e2178a05cf1e3b798c78b296cbf974b2b20d7fcf57" /\
    aosca1_empty_digest = "ddc372d5cc0465c7a7a5dcb2ad4fb99ad27eb7a13f88be4d93b9d497b3620960" := by
  exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

-- files (dom 3) has net_recv_ok = false in all demo policies, zero grants, and cannot be a derive target.
theorem manifest_files_never_net
    (p_act anc_al p_boot l_boot p_own c_dom p_gen c_gen p_nep l_nep p_sep l_sep now p_ls quar
     t_untr t_slots p_dep p_kind p_ops c_ops p_sks c_sks p_zns c_zns p_sch c_sch p_tls
     p_meta c_meta p_flg c_flg p_pmin p_pmax c_pmin c_pmax p_con c_con p_red c_red
     p_req c_req p_rsp c_rsp c_ls h_nar c_ex : Int) :
    (t1Domains.filter (fun d => decide (d.dom_id = 3) && d.net_recv_ok)) = [] /\
    (t3wDomains.filter (fun d => decide (d.dom_id = 3) && d.net_recv_ok)) = [] /\
    (t2hDomains.filter (fun d => decide (d.dom_id = 3) && d.net_recv_ok)) = [] /\
    (t1Grants.filter (fun g => decide (g.dom_id = 3))) = [] /\
    (t3wGrants.filter (fun g => decide (g.dom_id = 3))) = [] /\
    (t2hGrants.filter (fun g => decide (g.dom_id = 3))) = [] /\
    os_net_access_os_net_derive_allowed_core_typed
      p_act anc_al p_boot l_boot p_own c_dom p_gen c_gen p_nep l_nep p_sep l_sep now p_ls quar
      t_untr 0 t_slots p_dep p_kind p_ops c_ops p_sks c_sks p_zns c_zns p_sch c_sch p_tls
      p_meta c_meta p_flg c_flg p_pmin p_pmax c_pmin c_pmax p_con c_con p_red c_red
      p_req c_req p_rsp c_rsp c_ls h_nar c_ex = false := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_)))))
  by_cases ht : os_net_access_os_net_derive_allowed_core_typed
      p_act anc_al p_boot l_boot p_own c_dom p_gen c_gen p_nep l_nep p_sep l_sep now p_ls quar
      t_untr 0 t_slots p_dep p_kind p_ops c_ops p_sks c_sks p_zns c_zns p_sch c_sch p_tls
      p_meta c_meta p_flg c_flg p_pmin p_pmax c_pmin c_pmax p_con c_con p_red c_red
      p_req c_req p_rsp c_rsp c_ls h_nar c_ex = true
  . unfold os_net_access_os_net_derive_allowed_core_typed at ht
    simp only [dite_true_iff] at ht
    have h0 := ht.2.2.2.1
    exfalso; revert h0; decide
  . cases hval : os_net_access_os_net_derive_allowed_core_typed
      p_act anc_al p_boot l_boot p_own c_dom p_gen c_gen p_nep l_nep p_sep l_sep now p_ls quar
      t_untr 0 t_slots p_dep p_kind p_ops c_ops p_sks c_sks p_zns c_zns p_sch c_sch p_tls
      p_meta c_meta p_flg c_flg p_pmin p_pmax c_pmin c_pmax p_con c_con p_red c_red
      p_req c_req p_rsp c_rsp c_ls h_nar c_ex
    . rfl
    . exact absurd hval ht

-- alien-pic (dom 6) in t2h holds only op_mask = 2 (FLOW), so dial with req_op = 1 is always false.
theorem manifest_alienpic_flow_only
    (g : NetGrantRec) (hg : List.Mem g t2hGrants) (hd : g.dom_id = 6)
    (act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
     untr hwm fhwm dsks rsch rport rzone hm hip lo room : Int) :
    g.op_mask = 2 /\
    os_net_access_os_net_dial_allowed_core_typed
      act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
      untr hwm fhwm dsks g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask
      g.tls_mode g.port_min g.port_max 1 rsch rport rzone hm hip lo room = false := by
  unfold t2hGrants at hg
  rcases mem_cons_elim hg with rfl | hg
  . contradiction
  rcases mem_cons_elim hg with rfl | hg
  . refine And.intro rfl ?_
    by_cases ht : os_net_access_os_net_dial_allowed_core_typed
        act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
        untr hwm fhwm dsks 0 2 0 16 4 1 1 443 443 1 rsch rport rzone hm hip lo room = true
    . unfold os_net_access_os_net_dial_allowed_core_typed at ht
      simp only [dite_true_iff] at ht
      have h0 := ht.2.2.2.2.2.1
      exfalso; revert h0; decide
    . cases hval : os_net_access_os_net_dial_allowed_core_typed
        act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
        untr hwm fhwm dsks 0 2 0 16 4 1 1 443 443 1 rsch rport rzone hm hip lo room
      . rfl
      . exact absurd hval ht
  exact (not_mem_nil_elim hg).elim

-- dial with an alien-pic (dom 6) row of t2h implies ZONE-PUBLIC (3), HTTPS (1), port 443.
private theorem alienpic_dial_public_https_443
    (g : NetGrantRec) (hg : List.Mem g t2hGrants) (hd : g.dom_id = 6)
    (act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
     untr hwm fhwm dsks rop rsch rport rzone hm hip lo room : Int)
    (hz61 : inFix61 rzone) (hs61 : inFix61 rsch) (hp61 : inFix61 rport)
    (hok : os_net_access_os_net_dial_allowed_core_typed
      act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
      untr hwm fhwm dsks g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask
      g.tls_mode g.port_min g.port_max rop rsch rport rzone hm hip lo room = true) :
    rzone = 3 /\ rsch = 1 /\ rport = 443 := by
  unfold t2hGrants at hg
  rcases mem_cons_elim hg with rfl | hg
  . contradiction
  rcases mem_cons_elim hg with rfl | hg
  . unfold os_net_access_os_net_dial_allowed_core_typed at hok
    simp only [dite_true_iff] at hok
    have hs : rsch = 1 := scheme_eq_of_mask1 hs61 hok.2.2.2.2.2.2.2.2.2.2.1
    have hp : rport = 443 := port_eq_of_eq hp61 (by unfold inFix61; omega) hok.2.2.2.2.2.2.2.2.2.2.2.1
    have hz : rzone = 3 := zone_eq_of_mask4 hz61 untr lo hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact And.intro hz (And.intro hs hp)
  exact (not_mem_nil_elim hg).elim

-- Section 9.3: dial AND flow with every alien-pic (dom 6) row of t2h imply req_zone = 3 (ZONE-PUBLIC),
-- req_scheme = 1 (HTTPS), req_port = 443, for every other input (flow composes dial with req_op = 2).
theorem manifest_alienpic_public_https_443
    (g : NetGrantRec) (hg : List.Mem g t2hGrants) (hd : g.dom_id = 6)
    (act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
     untr hwm fhwm dsks rop rsch rport rzone hm hip lo room : Int)
    (fkind fflags fpin fsink osize mreq fmeth pmatch mredir : Int)
    (hz61 : inFix61 rzone) (hs61 : inFix61 rsch) (hp61 : inFix61 rport) :
    (os_net_access_os_net_dial_allowed_core_typed
      act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
      untr hwm fhwm dsks g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask
      g.tls_mode g.port_min g.port_max rop rsch rport rzone hm hip lo room = true ->
      rzone = 3 /\ rsch = 1 /\ rport = 443) /\
    (os_net_access_os_net_flow_allowed_core_typed
      act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
      untr hwm fhwm dsks g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask
      g.tls_mode g.port_min g.port_max rsch rport rzone hm hip lo room
      fkind fflags fpin fsink osize mreq fmeth pmatch mredir = true ->
      rzone = 3 /\ rsch = 1 /\ rport = 443) := by
  refine And.intro (fun hok => alienpic_dial_public_https_443 g hg hd act anc boot lb own cd gen cg nep
    lnep sep lsep now ls quar untr hwm fhwm dsks rop rsch rport rzone hm hip lo room hz61 hs61 hp61 hok) ?_
  intro hfl
  unfold os_net_access_os_net_flow_allowed_core_typed at hfl
  simp only [dite_true_iff] at hfl
  exact alienpic_dial_public_https_443 g hg hd act anc boot lb own cd gen cg nep
    lnep sep lsep now ls quar untr hwm fhwm dsks 2 rsch rport rzone hm hip lo room hz61 hs61 hp61 hfl.1

-- alien-browser (dom 5) holds zone_mask = 4 (ZONE-PUBLIC only) in t3w and t2h.
theorem manifest_browser_public_only
    (g : NetGrantRec) (hg : List.Mem g t2hGrants) (hd : g.dom_id = 5)
    (act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
     untr hwm fhwm dsks rop rsch rport rzone hm hip lo room : Int)
    (hz61 : inFix61 rzone)
    (hok : os_net_access_os_net_dial_allowed_core_typed
      act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
      untr hwm fhwm dsks g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask
      g.tls_mode g.port_min g.port_max rop rsch rport rzone hm hip lo room = true) :
    (t3wGrants.filter (fun x => decide (x.dom_id = 5) && decide (x.zone_mask != 4))) = [] /\
    rzone = 3 := by
  refine And.intro rfl ?_
  unfold t2hGrants at hg
  rcases mem_cons_elim hg with rfl | hg
  . unfold os_net_access_os_net_dial_allowed_core_typed at hok
    simp only [dite_true_iff] at hok
    exact zone_eq_of_mask4 hz61 untr lo hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases mem_cons_elim hg with rfl | hg
  . contradiction
  exact (not_mem_nil_elim hg).elim

-- counter (dom 9) in t1 admits dial only on ZONE-LAN (2), UDP (32), port 9000.
theorem manifest_counter_udp_lan_only
    (g : NetGrantRec) (hg : List.Mem g t1Grants) (hd : g.dom_id = 9)
    (act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
     untr hwm fhwm dsks rop rsch rport rzone hm hip lo room : Int)
    (hz61 : inFix61 rzone) (hs61 : inFix61 rsch) (hp61 : inFix61 rport)
    (hok : os_net_access_os_net_dial_allowed_core_typed
      act anc boot lb own cd gen cg nep lnep sep lsep now ls quar
      untr hwm fhwm dsks g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask
      g.tls_mode g.port_min g.port_max rop rsch rport rzone hm hip lo room = true) :
    rzone = 2 /\ rsch = 32 /\ rport = 9000 := by
  unfold t1Grants at hg
  rcases mem_cons_elim hg with rfl | hg
  . unfold os_net_access_os_net_dial_allowed_core_typed at hok
    simp only [dite_true_iff] at hok
    have hs : rsch = 32 := scheme_eq_of_mask32 hs61 hok.2.2.2.2.2.2.2.2.2.2.1
    have hp : rport = 9000 := port_eq_of_eq hp61 (by unfold inFix61; omega) hok.2.2.2.2.2.2.2.2.2.2.2.1
    have hz : rzone = 2 := zone_eq_of_mask2 hz61 untr lo hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact And.intro hz (And.intro hs hp)
  exact (not_mem_nil_elim hg).elim

-- No demo policy certifies any untrusted boot domain row.
theorem manifest_no_untrusted_boot_rows :
    (t1Domains.filter (fun d => d.untrusted)) = [] /\
    (t3wDomains.filter (fun d => d.untrusted)) = [] /\
    (t2hDomains.filter (fun d => d.untrusted)) = [] := by
  exact And.intro rfl (And.intro rfl rfl)

-- Positive table-bound witnesses over the decoded demo rows.
theorem manifest_alienpic_flow_witness :
    Exists fun g => List.Mem g t2hGrants /\ g.dom_id = 6 /\
      os_net_access_os_net_flow_allowed_core_typed
        1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27
        g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask g.tls_mode
        g.port_min g.port_max 1 443 3 1 0 0 g.max_conns
        2 3 1 16 4000000 g.max_req_bytes g.flow_method 1 g.max_redirects = true := by
  refine Exists.intro { dom_id := 6, grant_id := 1, cap_kind := 0, op_mask := 2, sink_mask := 16,
                        zone_mask := 4, scheme_mask := 1, tls_mode := 1, meta_mask := 0, flags := 0,
                        port_min := 443, port_max := 443, max_conns := 2, max_redirects := 0,
                        max_req_bytes := 16777216, max_resp_bytes := 65536, flow_method := 1 } ?_
  exact And.intro (List.Mem.tail _ (List.Mem.head _)) (And.intro rfl (by decide))

theorem manifest_counter_udp_witness :
    Exists fun g => List.Mem g t1Grants /\ g.dom_id = 9 /\
      os_net_access_os_net_dial_allowed_core_typed
        1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 0 0 63
        g.cap_kind g.op_mask g.flags g.sink_mask g.zone_mask g.scheme_mask g.tls_mode
        g.port_min g.port_max 1 32 9000 2 1 0 0 g.max_conns = true := by
  refine Exists.intro { dom_id := 9, grant_id := 1, cap_kind := 0, op_mask := 1, sink_mask := 16,
                        zone_mask := 2, scheme_mask := 32, tls_mode := 0, meta_mask := 0, flags := 0,
                        port_min := 9000, port_max := 9000, max_conns := 1, max_redirects := 0,
                        max_req_bytes := 65536, max_resp_bytes := 65536, flow_method := 0 } ?_
  exact And.intro (List.Mem.head _) (And.intro rfl (by decide))

end AlienOsNetCert

#print axioms AlienOsNetCert.mem_cons_elim
#print axioms AlienOsNetCert.not_mem_nil_elim
#print axioms AlienOsNetCert.manifest_aosn1_digests_pinned
#print axioms AlienOsNetCert.manifest_files_never_net
#print axioms AlienOsNetCert.manifest_alienpic_flow_only
#print axioms AlienOsNetCert.manifest_alienpic_public_https_443
#print axioms AlienOsNetCert.manifest_browser_public_only
#print axioms AlienOsNetCert.manifest_counter_udp_lan_only
#print axioms AlienOsNetCert.manifest_no_untrusted_boot_rows
#print axioms AlienOsNetCert.manifest_alienpic_flow_witness
#print axioms AlienOsNetCert.manifest_counter_udp_witness
