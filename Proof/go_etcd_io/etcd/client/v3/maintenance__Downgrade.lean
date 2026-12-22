/-
Proof of `Spec/go_etcd_io/etcd/client/v3/maintenance__Downgrade.lean` (#102 item 10). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.maintenance__Downgrade
public import Spec.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Downgrade
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- An unknown action returns `errors.New`'s error. A known one is stored unchanged; the request
literal goes to the retry client with the client's call options, and `ContextError` keeps `nil` as
`nil` and an error a client error. -/
theorem maintenance.Downgrade.wp_proof
    (wp_retry : retryMaintenanceClient.Downgrade.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    maintenance.Downgrade.spec (GF := GF) (hG := hG) := by
  intro mp conn addr Spec Q ci om cd action ver
  wp_start as ⟨Hlt, #Hrm, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, #Hce, %Hsz⟩
  iunfold maintenanceRemoteAt at Hrm
  icases Hrm with ⟨%r, %sl, #Hremote, #Hr, #Hopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  by_cases hk : downgradeActionOk action
  rotate_left
  · have h0 : action ≠ W32 0 := fun h => hk (Or.inl h)
    have h1 : action ≠ W32 1 := fun h => hk (Or.inr (Or.inl h))
    have h2 : action ≠ W32 2 := fun h => hk (Or.inr (Or.inr h))
    ihave #HeN := client.errorsNewOk_of (GF := GF) rpctypesEtcdError_asTarget
    iunfold client.errorsNewOk at HeN
    wp_auto
    simp only [h0, _root_.decide_false]
    wp_auto
    simp only [h1, _root_.decide_false]
    wp_auto
    simp only [h2, _root_.decide_false]
    wp_auto
    wp_apply HeN as %e %He #Hse
    iapply HΦ
    iframe Hlt
    isplitl []
    · ipureintro; exact fun h => absurd h He.1
    unfold downgradeCallOut
    iright
    isplitl []
    · ipureintro; exact ⟨He.1, He.2, rfl⟩
    iapply closeErrOk_status $$ Hse
  ihave #Hpre' := Hpre $$ []
  · ipureintro; exact hk
  have hk' := hk
  rcases hk' with h | h | h <;> subst h
  all_goals
    wp_auto
    wp_apply wp_retry r conn addr Spec Q ci om cd _ _ sl vs $$ [Hlt «$a1»] as %resp %err ⟨Hlt, -, Hres⟩
    · iframe #
      iframe
      isplitl []
      · iexact Hpre'
      ipureintro; exact ⟨rfl, downgradeReq_wireLen_lt _ _ Hsz⟩
    iunfold downgradeCallOut at Hres
    icases Hres with (⟨%Herr, %m, Hrd, HQ⟩ | ⟨%Herr, #Hse⟩)
    · subst Herr
      (try wp_auto)
      ihave #Hse := go_etcd_io.etcd.cache.v3.statusErrOk_nil (GF := GF)
      ihave #Hd := go_etcd_io.etcd.cache.v3.descIs_nil (GF := GF)
      wp_apply wp_ContextError ci cd GoInterface.nil go!"" $$ [$Hse $Hd] as %err' ⟨%Herr', -, -, -⟩
      · iframe #; ipureintro; intro h; exact absurd rfl h
      obtain ⟨h0, -⟩ := Herr'
      rw [h0 rfl]
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      isplitl []
      · ipureintro; exact fun _ => hk
      unfold downgradeCallOut
      ileft
      isplitl []
      · ipureintro; rfl
      iexists m
      iframe Hrd HQ
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      subst Hnull
      (try wp_auto)
      ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
      wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', -, -⟩
      · iframe #; ipureintro; exact fun _ => Hce'
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      isplitl []
      · ipureintro; exact fun _ => hk
      unfold downgradeCallOut
      iright
      iframe Hse'
      ipureintro
      exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, rfl⟩

end proof

end EtcdGrove
end Perennial
