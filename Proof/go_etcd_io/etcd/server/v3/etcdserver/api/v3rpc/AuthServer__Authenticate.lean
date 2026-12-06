/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/AuthServer__Authenticate.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__Authenticate
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCError
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.AuthServer.Authenticate.wp_proof
    (hTog : v3rpc.togRPCError.spec (GF := GF) (hG := hG)) :
    v3rpc.AuthServer.Authenticate.spec (GF := GF) (hG := hG) := by
  intro p s ctx r P Q Pm
  wp_start as ⟨#Has, HP, #Hin, #HPm⟩
  iunfold v3rpc.authServerIs at Has
  icases Has with ⟨%Hpn, #Hauth⟩
  (try wp_auto)
  iunfold v3rpc.authInnerOk at Hin
  wp_apply Hin $$ [$HP] as %resp %err ⟨#Herr, Hout⟩
  iunfold authEntryOut at Hout
  icases Hout with (⟨%He, HQ⟩ | ⟨⟨%Hres, %He⟩, HQ⟩)
  · subst He
    (try wp_auto)
    iapply HΦ
    iunfold v3rpc.authWrapOutP
    ileft
    iframe HQ
    ipureintro; rfl
  · subst Hres
    rcases err with ei | _
    · (try wp_auto)
      ihave #Hsi := v3rpc.srvErrIs_applyErrIs (GoInterface.ok ei) (by intro h; cases h) $$ Herr
      ihave ⟨HQ, #HMs⟩ := HPm $$ %(GoInterface.ok ei) HQ Hsi
      wp_apply hTog Pm False (GoInterface.ok ei) $$ [] as %e ⟨%Hne, #HSe, #Hgo⟩
      · iframe #
        isplitl []
        · iapply (v3rpc.errMsgUnlisted_of_errMsgP (GoInterface.ok ei) Pm) $$ HMs
        iintro !> %h; exact h.elim
      (try wp_auto)
      iapply HΦ
      iunfold v3rpc.authWrapOutP
      iright
      isplitr
      · ipureintro; exact ⟨rfl, Hne⟩
      iframe HSe
      iexists (GoInterface.ok ei)
      iframe HQ Hgo
      ipureintro; exact He
    · exact absurd rfl He

end proof

end EtcdGrove
end Perennial
