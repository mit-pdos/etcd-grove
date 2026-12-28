/-
Proof of `Spec/go_etcd_io/etcd/client/v3/NewMaintenance.lean` (a trust-boundary axiom of item 5
until 2026-11-22). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.NewMaintenance
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger
public import Spec.go_etcd_io.etcd.client.v3.RetryMaintenanceClient

public import Spec.go_etcd_io.etcd.client.v3.Client__Dial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The dial closure is only built (`maintenance.dial`), never called here. -/
theorem NewMaintenance.wp_proof (wp_GetLogger : Client.GetLogger.spec (GF := GF) (hG := hG))
    (wp_Dial : Client.Dial.spec (GF := GF) (hG := hG))
    (wp_RetryMaintenanceClient : RetryMaintenanceClient.spec (GF := GF) (hG := hG)) :
    NewMaintenance.spec (GF := GF) (hG := hG) := by
  intro c conn
  wp_start as ⟨#Hc, #Hkv⟩
  iunfold clientCoreAt at Hc
  icases Hc with ⟨-, #Hlg, -, -, -⟩
  iunfold clientKVAtS at Hkv
  icases Hkv with ⟨%Hne, %sl, #Hconn, #Hcopts, #Hok⟩
  wp_auto
  wp_apply wp_GetLogger c $$ [Hlg] as %lg #Hzap
  · iexact Hlg
  wp_apply wp_RetryMaintenanceClient c conn as %v ⟨%r, %Hv, #Hr⟩
  subst Hv
  wp_func_lits
  wp_auto
  ihave %Hmpn := typedPointsto_not_null $$ «$r0»
  iStructNamed «$r0»
  ipersist lg
  ipersist remote
  ipersist dial
  ipersist c
  simp only [decide_eq_false Hne]
  iapply wp_fupd
  wp_auto
  ipersist callOpts
  imodintro
  iapply HΦ
  iexists _
  isplitl []
  · ipureintro; exact ⟨Hmpn, rfl⟩
  iunfold maintenanceObjS
  iexists r, sl, _
  iframe remote Hr callOpts Hok dial
  isplitr
  rotate_left
  · iunfold maintenanceLogger
    iexists _
    iframe lg Hzap
  iunfold maintenanceDial
  iintro !> %ep %Ψ Hlt Hep HΨ
  iunfold maintenanceEndpoint at Hep
  icases Hep with ⟨%cfg, %esl, %n, #Hrc, #Hcfg, #Hno, #Hdir, #Hab, #Hcr, #Heps, #Hesl, %Hp⟩
  wp_auto
  wp_apply wp_Dial c cfg GoInterface.nil esl ep GoInterface.nil (fun _ => iprop(True)) n
    $$ [$Hlt $Hrc $Hcfg $Hno $Hdir $Hab $Hcr $Heps $Hesl] as %cc %err ⟨Hlt, Hres⟩
  · isplitr
    · ileft; ipureintro; rfl
    ipureintro; exact ⟨Hp.1, Or.inl rfl⟩
  icases Hres with (⟨%He, #Hcc, -⟩ | %He)
  · subst He
    wp_auto
    wp_apply wp_RetryMaintenanceClient c cc as %v' ⟨%r', %Hv', #Hr'⟩
    subst Hv'
    ispecialize HΨ $$ %r' %cc
    iapply HΨ $$ %_ Hlt Hr' Hcc

    iunfold maintenanceCancel
    iintro %Φ' Hclose
    wp_auto
    wp_bind (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"Close")) (Val #()))
    iapply wp_wand $$ Hclose
    iintro %u ⟨%e, %Hu, Hdone⟩
    subst Hu
    wp_auto
    iexact Hdone
  exact False.elim (He.2 (by simpa using Hp.2))

end proof

end EtcdGrove
end Perennial
