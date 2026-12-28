/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__joinCluster.lean` over `joinCluster` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__joinCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__checkCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__registerSelf
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__waitPeers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Len
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__getInitClusterStr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

set_option maxHeartbeats 1600000 in
theorem discovery.joinCluster.wp_proof
    (wp_check : discovery.checkCluster.spec (GF := GF) (hG := hG))
    (wp_register : discovery.registerSelf.spec (GF := GF) (hG := hG))
    (wp_wait : discovery.waitPeers.spec (GF := GF) (hG := hG))
    (wp_Len : clusterInfo.Len.spec (GF := GF) (hG := hG))
    (wp_text : clusterInfo.getInitClusterStr.spec (GF := GF) (hG := hG)) :
    discovery.joinCluster.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup size config htok hcon
  unfold discTextOk at htok hcon
  wp_start as ⟨Hlt, Hd, #Hlaw, #Hreads, #Hputs⟩
  ihave #Hinit := discInit_of_isPkgInit $$ Hpkg
  ihave ⟨%σ0, #Hp0⟩ : (∃ σ : KVState, kvPast γ σ : IProp GF) $$ []
  · iunfold discReads at Hreads
    icases Hreads with ⟨#H, -⟩; iexact H
  try wp_auto
  wp_apply wp_check d dc dq t tok id γ dup size σ0 htok $$ [Hlt Hd] as %cls0 %n0 %rev0 %err ⟨Hlt, Hd, Hc⟩
  · iframe Hlt Hd
    iframe #
  icases Hc with (⟨%H, -⟩ | He)
  rotate_left
  · ihave #Hrd := checkErr_readable _ _ _ _ _ _ _ $$ Hinit He
    ihave %Hne := errReadable_ne _ $$ Hrd
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    iapply HΦ
    iframe Hlt Hd
    iright; iexact Hrd
  obtain ⟨rfl, rfl⟩ := H
  try wp_auto
  wp_apply wp_register d dc dq t tok id γ dup config htok hcon $$ [Hlt Hd] as %err ⟨Hlt, Hd, Hr⟩
  · iframe Hlt Hd
    iframe #
  icases Hr with (⟨%H, %σ1, #Hp1, %Hm1⟩ | #Hrd)
  rotate_left
  · ihave %Hne := errReadable_ne _ $$ Hrd
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    iapply HΦ
    iframe Hlt Hd
    iright; iexact Hrd
  subst H
  try wp_auto
  wp_apply wp_check d dc dq t tok id γ dup n0 σ1 htok $$ [Hlt Hd] as %cls %n1 %rev %err ⟨Hlt, Hd, Hc⟩
  · iframe Hlt Hd
    iframe #
  icases Hc with (⟨%H, %c, %ms, Hcls, #Hregs, %Hms⟩ | He)
  rotate_left
  · ihave #Hrd := checkErr_readable _ _ _ _ _ _ _ $$ Hinit He
    ihave %Hne := errReadable_ne _ $$ Hrd
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    iapply HΦ
    iframe Hlt Hd
    iright; iexact Hrd
  obtain ⟨rfl, rfl⟩ := H
  obtain ⟨hge, rfl, hself⟩ := Hms
  -- this member's registration is one of the first `size`
  ihave ⟨%σ, #Hpσ, %Hσ⟩ : (∃ σ : KVState, kvPast γ σ ∗
      ⌜DiscLaw tok n1 σ ∧ c ≤ σ.rev ∧ IsRegs tok σ c ms⌝ : IProp GF) $$ []
  · iunfold regsAt at Hregs; iexact Hregs
  obtain ⟨Hw, hcσ, Hir⟩ := Hσ
  ihave #Hlaw' := Hlaw
  iunfold discLaw at Hlaw'
  imod Hlaw' $$ %σ1 Hp1 with %Hw1
  ihave %ha := past_agree γ σ1 σ $$ [$Hp1 $Hpσ]
  obtain ⟨m, hm, hmk, hmv⟩ := Hm1
  have hmin : m ∈ ms.take (sint.nat n1) := by
    refine hself m ((Hir.2.2 m).2 ?_) hmk
    exact Hw.keep σ1.rev c m hge hcσ ((reg_agree Hw1 Hw ha (Nat.le_refl _) (by omega) m).1 hm)
  have hcb := (log_facts Hw.log).2.2
  have hsz := Hw.size
  try wp_auto
  ihave HI : (∃ (c' : Nat) (ms' : List memberInfo), "Hd" ∷ ownDisc d dc dq t tok id γ dup ∗
      "Hcls" ∷ ownCls cls tok ms' ∗ "#Hregs'" ∷ regsAt γ tok n1 c' ms' ∗ "%Hc'" ∷ ⌜c ≤ c'⌝ : IProp GF) $$ [Hd Hcls]
  · iexists c, ms
    iframe
    iframe #
    ipureintro; exact Nat.le_refl _
  wp_for HI
  wp_apply wp_Len cls tok ms' $$ [Hcls] as ⟨Hcls, %Hlm⟩
  · iframe Hcls
  try wp_auto
  by_cases hlt : sint.Z (W64 (ms'.length : Int)) < sint.Z n1
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_wait d dc dq t tok id γ dup n1 cls n1 (W64 (c : Int)) c' ms' htok (by word) (by word) $$ [Hd Hcls]
      as ⟨Hd, %c2, %ms2, Hcls, #Hregs2, %hc2⟩
    · iframe Hd Hcls
      iframe #
    try wp_auto
    wp_for_post
    iframe
    iexists c2, ms2
    iframe
    iframe #
    ipureintro; omega
  simp only [hlt, _root_.decide_false, Bool.false_eq_true,
    show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
  try wp_auto
  ihave %hpre := regsAt_prefix γ tok n1 c c' Hc' ms ms' $$ [$Hregs $Hregs']
  ihave %Hσ' : ⌜∃ σ', DiscLaw tok n1 σ' ∧ c' ≤ σ'.rev ∧ IsRegs tok σ' c' ms'⌝ $$ []
  · iunfold regsAt at Hregs'
    icases Hregs' with ⟨%σ', -, %h⟩
    ipureintro; exact ⟨σ', h⟩
  obtain ⟨σ', Hw', hcσ', Hir'⟩ := Hσ'
  obtain ⟨ess, he1, he2, he3⟩ := regs_vals Hw' hcσ' ms' fun m hm => (Hir'.2.2 m).1 hm
  have htl : ((go!"," : GoString).intercalate ((ms'.take (sint.nat n1)).map (·.peerURLsMap'))).length < 2 ^ 61 := by
    have h1 := intercalate_length_le (2 ^ 27) ((ms'.take (sint.nat n1)).map (·.peerURLsMap')) (by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      exact reg_val_length Hw' hcσ' ((Hir'.2.2 x).1 (List.mem_of_mem_take hx)))
    rw [List.length_map, List.length_take] at h1
    have hz1 := hsz.2.1
    have hz2 : sint.nat n1 ≤ 2 ^ 31 := by word
    have h2 : min (sint.nat n1) ms'.length ≤ 2 ^ 31 := by omega
    have h3 := Nat.mul_le_mul_right (2 ^ 27 + 1) h2
    omega
  wp_apply wp_text cls tok ms' n1 ess (by omega) he1 he2 he3 htl $$ [Hcls] as -
  · iframe Hcls
  try wp_auto
  iapply HΦ
  iframe Hlt Hd
  ileft
  isplitr
  · ipureintro; rfl
  iunfold joined
  iexists c', ms'
  iframe Hregs'
  ipureintro
  refine ⟨by word, rfl, m, ?_, hmk, hmv⟩
  obtain ⟨u, rfl⟩ := hpre
  exact List.mem_of_mem_take (i := sint.nat n1) (by
    rw [List.take_append, List.take_append]
    simp only [List.take_take, Nat.min_self]
    exact List.mem_append_left _ hmin)

end proof

end v3discovery
end EtcdGrove
end Perennial
