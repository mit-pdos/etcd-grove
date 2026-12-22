/-
Proof of `Spec/go_etcd_io/etcd/client/v3/retryAuthClient__UserRevokeRole.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.retryAuthClient__UserRevokeRole
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.authClient__UserRevokeRole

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

theorem retryAuthClient.UserRevokeRole.wp_proof
    (wp_authClient_UserRevokeRole : etcdserverpb.authClient.UserRevokeRole.spec (GF := GF) (hG := hG)) :
    retryAuthClient.UserRevokeRole.spec (GF := GF) (hG := hG) := by
  intro rac conn addr Spec Q ctx om cd inp m opts vs
  wp_start as ⟨Hlt, #Hrac, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hin, #Hopts, #Hok, %Hsz⟩
  iunfold retryAuthAt at Hrac
  icases Hrac with ⟨%ac, #Hac, #Hstub⟩
  wp_auto
  wp_apply +noauto wp_authClient_UserRevokeRole ac conn addr Spec Q ctx om cd inp m opts vs $$ [Hlt Hin Hpre]
  · iframe #
    iframe
    try (ipureintro; exact Hsz)
  iintro %resp %err Hres
  wp_auto
  iapply HΦ
  iexact Hres

end proof

end EtcdGrove
end Perennial
