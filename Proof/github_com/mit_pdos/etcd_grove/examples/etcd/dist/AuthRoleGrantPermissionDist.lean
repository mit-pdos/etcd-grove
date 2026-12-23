/-
`(*authClient).RoleGrantPermission` across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`): its persistent-update
form, from `Auth_RoleGrantPermission_dist.specO` (#101 item 6 D, 2026-12-21: at the empty lower bound `L₀ = []` and the persistent arm;
until then proved over the client's `authClient.RoleGrantPermission.spec` directly, #92 authd G2, 2026-12-10; before that an interim
trust-boundary axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleGrantPermissionDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleGrantPermissionDistO

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode in
/-- **`Auth_RoleGrantPermission_dist`** from `Auth_RoleGrantPermission_dist.specO` (#101 item 6 D): no lower bound of the requested log is known (the
empty one, `srvReqLogLb_nil`), the update persistent; the reply's lower bound forgotten (`adminRepliedD_of_DL`). -/
theorem Auth_RoleGrantPermission_dist.wp_proof (wp_RoleGrantPermissionO : Auth_RoleGrantPermission_dist.specO (GF := GF) (hG := hG)) :
    Auth_RoleGrantPermission_dist.spec (GF := GF) (hG := hG) := by
  intro π cl ap eps V Γ cfg γR ctx cd om name key rangeEnd permType Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, Hac, Hom, Hctx, Hce, %Hp, #Hau⟩ HΦ
  imod (srvReqLogLb_nil (GF := GF) γR) with #HL0
  wp_apply (wp_RoleGrantPermissionO cl ap eps V Γ cfg γR ctx cd om name key rangeEnd permType Q [] hauth hr ho) $$ [Hlt Hac Hom Hctx Hce]
    as %resp %err ⟨Hlt, Hr⟩
  · iframe Hlt Hac Hom Hctx Hce HL0
    (try (isplitr; ipureintro; exact Hp))
    iapply histAu1_of_histAu
    iexact Hau
  iapply HΦ
  iframe Hlt
  icases Hr with (⟨%He, Hr⟩ | %He)
  · ileft
    isplitr
    · ipureintro; exact He
    iapply adminRepliedD_of_DL
    iexact Hr
  · iright
    ipureintro; exact He

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
