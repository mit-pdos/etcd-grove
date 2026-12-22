/-
Proof of `Spec/go_etcd_io/etcd/client/v3/concurrency/Session__Close.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.concurrency.Session__Close
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Session__Orphan

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem Session.Close.wp_proofRevoke [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (hO : Session.Orphan.spec (GF := GF) (hG := hG)) :
    Session.Close.specRevoke (GF := GF) (hG := hG) := by
  intro s γ client id
  wp_start as ⟨Hlt, #Hs, #Hlease⟩
  ihave #Hs' := Hs
  iunfold isSession at Hs'
  icases Hs' with ⟨%ops, %o, %octx, %ocs, %ctx, %cs, %cancel, %donec, #HC, #HO, #HI, #Hx, #Hcn,
    #HD, #Hops, %Ho, #Hoctx, #HoctxC, #Hctx, #HctxC, #Hcancel, #Hdone, -⟩
  (try wp_auto)
  wp_apply hO s γ client id $$ [$Hs] as #Hsd
  (try wp_auto)
  obtain ⟨hoc, -⟩ := Ho
  unfold SessionOpts.val
  rw [hoc]
  iStructNamed Hops
  (try wp_auto)
  wp_apply context.wp_WithTimeout $$ [$Hoctx] as %tctx %tγ %tcancel %d ⟨#Htc, #Htctx, #Htfrom⟩
  (try wp_auto)
  iunfold sessionRevokeClient at Hlease
  icases Hlease with ⟨%l, #Hlf, #HRev⟩
  (try wp_auto)
  ihave #HtC := metadata.outgoingCtxOkC_from octx tctx $$ [$Htfrom $HoctxC]
  wp_apply HRev $$ [$Hlt $Htctx $HtC] as %resp %err Hlt
  (try wp_auto)
  wp_apply Htc
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  iexact Hsd

theorem Session.Close.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (hO : Session.Orphan.spec (GF := GF) (hG := hG)) :
    Session.Close.spec (GF := GF) (hG := hG) := by
  intro s γ client id
  iintro %Φ ⟨#P, Hlt, #Hs, #Hrv⟩ HΦ
  ihave #Hs' := Hs
  iunfold isSession at Hs'
  icases Hs' with ⟨%ops, %o, %octx, %ocs, %ctx, %cs, %cancel, %donec, #HC, #HO, #HI, #Hx, #Hcn,
    #HD, #Hops, %Ho, #Hoctx, #HoctxC, #Hctx, #HctxC, #Hcancel, #Hdone, #Hready⟩
  iunfold sessionRevokeReady at Hready
  ihave #Hlease := Hready $$ %id Hrv
  iunfold isEtcdLeaseClient at Hlease
  icases Hlease with ⟨%l, #Hlf, #Hl⟩
  unfold isEtcdLease
  icases Hl with ⟨-, -, #HRev⟩
  iapply Session.Close.wp_proofRevoke hO s γ client id $$ [Hlt] HΦ
  iframe P Hlt Hs
  unfold sessionRevokeClient
  iexists l
  iframe Hlf
  iintro !> %ctx %cs %Ψ !> ⟨Hlt, #Hctx, #Hmd⟩ HΨ
  ihave #Hcall := HRev $$ %ctx %cs %id
  iapply Hcall $$ [Hlt] [HΨ]
  · iframe Hlt Hctx Hmd Hrv
  inext
  iintro %resp %err ⟨Hlt, -⟩
  iapply HΨ
  iexact Hlt

end proof

end concurrency
end EtcdGrove
end Perennial
