/-
Proof of `Spec/go_etcd_io/etcd/client/v3/maintenance__MoveLeader.lean` (#101 item 10). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.maintenance__MoveLeader
public import Spec.go_etcd_io.etcd.client.v3.retryMaintenanceClient__MoveLeader
public import Spec.go_etcd_io.etcd.client.v3.ContextError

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

/-- The request literal goes to the retry client with the client's call options; `ContextError`
keeps `nil` as `nil` and an error a client error. -/
theorem maintenance.MoveLeader.wp_proof
    (wp_retry : retryMaintenanceClient.MoveLeader.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    maintenance.MoveLeader.spec (GF := GF) (hG := hG) := by
  intro mp conn addr Spec Q ci om cd t
  wp_start as ⟨Hlt, #Hrm, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, #Hce⟩
  iunfold maintenanceRemoteAt at Hrm
  icases Hrm with ⟨%r, %sl, #Hremote, #Hr, #Hopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  wp_auto
  wp_apply wp_retry r conn addr Spec Q ci om cd _ _ sl vs $$ [Hlt «$a1»] as %resp %err ⟨Hlt, -, Hres⟩
  · iframe #
    iframe
    isplitl []
    · iexact Hpre
    isplitl []
    · ipureintro; exact Hcap
    ipureintro; rfl
  iunfold moveLeaderCallOut at Hres
  icases Hres with (⟨%Herr, %m, %Hnn, HQ⟩ | ⟨%Herr, #Hse⟩)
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
    unfold moveLeaderCallOut
    ileft
    isplitl []
    · ipureintro; rfl
    iexists m
    iframe HQ
    ipureintro; exact Hnn
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    subst Hnull
    (try wp_auto)
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', -, -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    unfold moveLeaderCallOut
    iright
    iframe Hse'
    ipureintro
    exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, rfl⟩

end proof

end EtcdGrove
end Perennial
