/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/wait/list__Trigger.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.wait.list__Trigger

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.wait.Assumptions]

/-- `Trigger`'s premise, at `id`'s shard (names `γs`, `γr`, its live map `M`): its gone case
(linkv-txn stage B1: a gone final registration of `id` is not in the live map), its `nil` case
(etcd#21401 follow-up 4: the proposer's registration, final or with its escrow, brought to
`waitShard_take` as `o`), or the registration condition's expectations met. -/
theorem trigPre (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γw γs γr : GName) (id k : w64) (x : GoInterface) (M : GMap w64 Loc) (hk : k = id % W64 64) :
    ⊢ inv waitShardN (waitShardInv γi R γs γr) -∗ k ↪[γw]□ (γs, γr) -∗ £ 1 -∗
      ghostMapAuth γs (1 : Qp).half M -∗
      ((∃ t : GName, waitGone γw id t) ∨
        (∃ γh : HandoffNames, ⌜x = GoInterface.nil⌝ ∗ handoffConsumer γh false ∗
          (waitRegd γw id γh.takenName ∨ ∃ g : GName, waitEsc γw id γh.takenName g)) ∨
        waitTrig R id x) ={⊤}=∗
      ghostMapAuth γs (1 : Qp).half M ∗ ∃ o : Option (GName × WaitRec), waitNilPre γr id o ∗
        (⌜M !! id = none⌝ ∨
         (∃ (γh : HandoffNames) (g' : GName) (v' : WaitRec),
           ⌜x = GoInterface.nil ∧ o = some (g', v') ∧ v'.2.1 = γh.takenName⌝ ∗
           g' ↪[γr]□ v' ∗ handoffConsumer γh false) ∨
         waitTrig R id x) := by
  iintro #Hinv #Hnm Hlc Hga Hpre
  icases Hpre with (⟨%t, #Hgone⟩ | ⟨%γh, %Hx, Hc, Hr⟩ | HP)
  · iunfold waitGone at Hgone
    icases Hgone with ⟨%γs', %γr', %g, %e, #Hnm', #Hr, #Hd⟩
    rw [← hk]
    ihave %Hag := ghostMapElem_agree $$ Hnm Hnm'
    cases Hag
    imod waitShard_gone_absent γi R γs γr id M t g e $$ Hinv Hlc Hga Hr Hd with ⟨Hga, %Hn⟩
    iframe Hga
    imodintro
    iexists none
    isplitr
    · iunfold waitNilPre; itrivial
    ileft; ipureintro; exact Hn
  · icases Hr with (#Hr | ⟨%g, He⟩)
    · iunfold waitRegd at Hr
      icases Hr with ⟨%γs', %γr', %g, %e, #Hnm', #Hr⟩
      rw [← hk]
      ihave %Hag := ghostMapElem_agree $$ Hnm Hnm'
      cases Hag
      iframe Hga
      imodintro
      iexists some (g, ((id, γh.takenName, true, e) : WaitRec))
      isplitr
      · simp only [waitNilPre, ↓reduceIte]
        iframe Hr
        isplit <;> itrivial
      iright; ileft
      iexists γh, g, ((id, γh.takenName, true, e) : WaitRec)
      iframe Hc Hr
      ipureintro; exact ⟨Hx, rfl, rfl⟩
    · iunfold waitEsc at He
      icases He with ⟨%γs', %γr', %e, #Hnm', #Hr, He⟩
      rw [← hk]
      ihave %Hag := ghostMapElem_agree $$ Hnm Hnm'
      cases Hag
      iframe Hga
      imodintro
      iexists some (g, ((id, γh.takenName, false, e) : WaitRec))
      isplitl [He]
      · simp only [waitNilPre, Bool.false_eq_true, ↓reduceIte]
        iframe Hr
        iframe He
      iright; ileft
      iexists γh, g, ((id, γh.takenName, false, e) : WaitRec)
      iframe Hc Hr
      ipureintro; exact ⟨Hx, rfl, rfl⟩
  · iframe Hga
    imodintro
    iexists none
    isplitr
    · iunfold waitNilPre; itrivial
    iright; iright; iexact HP

theorem wait.list.Trigger.wp_proof : wait.list.Trigger.spec (GF := GF) (hG := hG) := by
  intro l γi γw R id x
  wp_start as ⟨#Hl, Hpre⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold waitList at Hl
  icases Hl with ⟨%sl, #He, %Hlen, #Hsh⟩
  have hidx : 0 ≤ sint.Z (id % W64 64) ∧ sint.Z (id % W64 64) < sint.Z sl.len := by
    rw [Hlen]; word
  generalize hn : (sint.Z (id % W64 64)).toNat = n
  have hn' : sint.Z (id % W64 64) = (n : Int) := by omega
  have hn64 : n < 64 := by omega
  have hk : (W64 (n : Int)) = id % W64 64 := by rw [← hn']; simp [W64, sint.Z]
  ihave #Hs := Hsh $$ %n %hn64
  iunfold waitShard at Hs
  icases Hs with ⟨%mref, %γs, %γr, #Hnm, #Hm, #Hg, #Hinv⟩
  wp_auto
  simp only [hidx, and_self, ↓reduceIte]
  rw [hn']
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hg] as ⟨Hlk, HP⟩
  iunfold waitShardP at HP
  icases HP with ⟨%M, Hmap, Hga⟩
  simp only [hidx, and_self, ↓reduceIte]
  rw [hn']
  wp_auto
  wp_apply wp_map_lookup1 $$ [$Hmap] as Hmap
  simp only [hidx, and_self, ↓reduceIte]
  rw [hn']
  wp_auto
  wp_apply wp_mapDelete $$ [$Hmap] as Hmap
  simp only [hidx, and_self, ↓reduceIte]
  rw [hn']
  wp_auto_lc 2
  imod trigPre γi R γw γs γr id (W64 n) x M hk $$ Hinv Hnm Hlc2 Hga Hpre
    with ⟨Hga, %o, Hnp, Hpre⟩
  imod waitShard_take γi R γs γr id M o $$ Hinv Hlc1 Hga Hnp with ⟨Hga, Hent⟩
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hga Hmap]
  · inext; iunfold waitShardP; iexists _; iframe
  cases hM : M !! id with
  | none =>
    wp_auto
    iapply HΦ; itrivial
  | some ch =>
    icases Hent with ⟨%g, Hent, #Hd, %Hog⟩
    iunfold waitEntry at Hent
    icases Hent with ⟨%γh, %Ψ, %Ψ', %fin, %e, #Hh, Hp, #HR, #Hr, #HΨ⟩
    ihave #Hh' := Hh
    iunfold isHandoff at Hh'
    icases Hh' with ⟨#Hch, -⟩
    ihave %Hnn := isChan_not_null $$ Hch
    simp only [Option.getD_some]
    rw [decide_eq_false (show ¬ ch = chan.nil from Hnn)]
    wp_auto
    ihave HV : iprop(waitVal γh Ψ' x) $$ [Hpre]
    · iunfold waitVal
      icases Hpre with (%Hn | ⟨%γh', %g', %v', %Hx, #Hr', Hc⟩ | Ht)
      · simp_all
      · obtain ⟨Hx, Ho, Hv'⟩ := Hx
        have hgg := Hog _ Ho
        simp only at hgg
        subst hgg
        ihave %Ht := ghostMapElem_agree $$ Hr Hr'
        iright
        have hc : handoffConsumer (GF := GF) γh false = handoffConsumer γh' false := by
          unfold handoffConsumer; rw [← Ht] at Hv'; simp only at Hv'; rw [Hv']
        rw [hc]
        iframe Hc
        ipureintro; exact Hx
      · ileft
        iunfold waitTrig at Ht
        ihave HΨx := Ht $$ HR
        iapply HΨ $$ HΨx Hd
    wp_apply wp_handoff_send γh ch (waitVal γh Ψ') iprop(True) iprop(False) x $$ [$Hh $Hp $HV] as Hp
    wp_apply wp_handoff_close (V := GoInterface) γh ch (waitVal γh Ψ') iprop(True) iprop(False) true
      $$ [$Hh $Hp]
    · simp only [↓reduceIte]; itrivial
    (try wp_auto)
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
