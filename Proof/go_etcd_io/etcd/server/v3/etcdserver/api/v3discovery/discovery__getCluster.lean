/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__getCluster.lean` over `getCluster` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__checkCluster
public import Spec.errors.IsStatusErr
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
theorem discovery.getCluster.wp_proof
    (wp_check : discovery.checkCluster.spec (GF := GF) (hG := hG))
    (wp_wait : discovery.waitPeers.spec (GF := GF) (hG := hG))
    (wp_Len : clusterInfo.Len.spec (GF := GF) (hG := hG))
    (wp_text : clusterInfo.getInitClusterStr.spec (GF := GF) (hG := hG))
    (wp_Is : EtcdGrove.errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    discovery.getCluster.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup size htok
  unfold discTextOk at htok
  wp_start as ⟨Hlt, Hd, #Hlaw, #Hreads⟩
  ihave #Hinit := discInit_of_isPkgInit $$ Hpkg
  ihave ⟨%xfc, #Hxfc, #Hxfcok, #Hfcd⟩ := discErr_val fullMsg_mem $$ Hinit
  ihave ⟨%σ0, #Hp0⟩ : (∃ σ : KVState, kvPast γ σ : IProp GF) $$ []
  · iunfold discReads at Hreads
    icases Hreads with ⟨#H, -⟩; iexact H
  try wp_auto
  wp_apply wp_check d dc dq t tok id γ dup size σ0 htok $$ [Hlt Hd] as %cls %n1 %rev %err ⟨Hlt, Hd, Hc⟩
  · iframe Hlt Hd
    iframe #
  icases Hc with (⟨%H, %c, %ms, Hcls, #Hregs, %Hms⟩ | He)
  rotate_left
  · iunfold checkErr at He
    icases He with (⟨#Hfv, %Hn, %c, %ms, Hcls, #Hregs, %Hms⟩ | #Hnf)
    · -- the cluster is full
      icombine Hfv Hxfc gives %he
      subst he
      obtain ⟨-, rfl⟩ := Hn
      try wp_auto
      wp_apply (wp_Is _ _ none (Or.inr (Or.inl ⟨_, rfl, _root_.Perennial.errors.newVar_isPointerError xfc⟩))) $$ [] as %b ⟨-, %Hb⟩
      · iframe #
        iapply go_etcd_io.etcd.cache.v3.isDescs_none
      cases b
      case false => exact absurd rfl (Hb rfl)
      try wp_auto
      ihave %Hσ : ⌜∃ σ, DiscLaw tok n1 σ ∧ c ≤ σ.rev ∧ IsRegs tok σ c ms⌝ $$ []
      · iunfold regsAt at Hregs
        icases Hregs with ⟨%σ, -, %h⟩
        ipureintro; exact ⟨σ, h⟩
      obtain ⟨σ, Hw, hcσ, Hir⟩ := Hσ
      have hsz := Hw.size
      obtain ⟨ess, he1, he2, he3, htl⟩ := regs_text Hw hcσ Hir
      wp_apply wp_text cls tok ms n1 ess (by omega) he1 he2 he3 htl $$ [Hcls] as -
      · iframe Hcls
      try wp_auto
      iapply HΦ
      iframe Hlt Hd
      ileft
      isplitr
      · ipureintro; rfl
      iunfold clusterGot
      iexists c, ms
      iframe Hregs
      ipureintro
      exact ⟨Hms.2, rfl⟩
    · iunfold notFull at Hnf
      icases Hnf with ⟨#Hrd, #Hok, ⟨%v, #Hv, %Hnv⟩, %m, #Hm, %Hmf⟩
      icombine Hv Hxfc gives %he
      subst he
      ihave %Hne := errReadable_ne _ $$ Hrd
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
      try wp_auto
      wp_apply (wp_Is _ _ (some (m, fullMsg)) (Or.inr (Or.inl ⟨_, rfl, _root_.Perennial.errors.newVar_isPointerError xfc⟩))) $$ [] as %b ⟨%Hb, -⟩
      · iframe #
        iapply go_etcd_io.etcd.cache.v3.isDescs_some $$ Hm Hfcd
      cases b
      case true => exact absurd ((Hb rfl).1 _ _ rfl) (fun h => h.elim Hnv Hmf)
      try wp_auto
      iapply HΦ
      iframe Hlt Hd
      iright; iexact Hrd
  obtain ⟨rfl, rfl⟩ := H
  obtain ⟨-, rfl, -⟩ := Hms
  ihave %Hσ0 : ⌜∃ σ, DiscLaw tok n1 σ ∧ c ≤ σ.rev⌝ $$ []
  · iunfold regsAt at Hregs
    icases Hregs with ⟨%σ, -, %h⟩
    ipureintro; exact ⟨σ, h.1, h.2.1⟩
  obtain ⟨σ1, Hw1, hc1⟩ := Hσ0
  have hcb := (log_facts Hw1.log).2.2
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
  have hl0 := Hw1.size
  ihave %Hσ : ⌜∃ σ, DiscLaw tok n1 σ ∧ c' ≤ σ.rev ∧ IsRegs tok σ c' ms'⌝ $$ []
  · iunfold regsAt at Hregs'
    icases Hregs' with ⟨%σ, -, %h⟩
    ipureintro; exact ⟨σ, h⟩
  obtain ⟨σ, Hw, hcσ, Hir⟩ := Hσ
  have hsz := Hw.size
  obtain ⟨ess, he1, he2, he3, htl⟩ := regs_text Hw hcσ Hir
  wp_apply wp_text cls tok ms' n1 ess (by omega) he1 he2 he3 htl $$ [Hcls] as -
  · iframe Hcls
  try wp_auto
  iapply HΦ
  iframe Hlt Hd
  ileft
  isplitr
  · ipureintro; rfl
  iunfold clusterGot
  iexists c', ms'
  iframe Hregs'
  ipureintro
  exact ⟨by word, rfl⟩

end proof

end v3discovery
end EtcdGrove
end Perennial
