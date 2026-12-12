/-
`(*lessor).Revoke(ctx, id)` at a member, revocable lease mode, auth off, by a client of members at another machine, at
the cluster view (#90 D3 (2b), 2026-12-11): from the client's `lessor.Revoke.spec` at every endpoint's table entry.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__Revoke
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseRevokeLiveDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace view

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`(*lessor).Revoke(ctx, id)` by a client of members' endpoints, auth-off view, revocable lease mode** (#90 D3
(2b)): the in-process `lessor.Revoke.spec` at the entry `etcdLeaseRevokeSpecV Γ.kv`, which every admitted member's
table has (`etcdSvc_leaseRevoke_live`); (#90 keepAliveOnce N (2b)) the caller's revoke right made the right handed to
the server (`revokeGiveK`, allocated as `revokeGiveK_alloc`). -/
theorem Lease_RevokeLive_dist.wp_proof (wp_Revoke : lessor.Revoke.spec (GF := GF) (hG := hG)) :
    Lease_RevokeLive_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp eps V Γ M ctx cd id Q hlm hauth _
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, Htk, #HQ⟩ HΦ
  -- (#90 keepAliveOnce N (2b)) the right handed to the server, persistent: every send carries it
  -- (`revokeGiveK_alloc`'s proof, at this file's invariant instance)
  imod (inv_alloc ((nroot .@ "revokeGive") .@ id) ⊤
    iprop(revokeTokK (GF := GF) Γ.kv id ∨ revokeSpentK Γ.kv id)) $$ [Htk] with #Hgv
  · inext; ileft; iexact Htk
  icases view.lessorRemote_of_leaseClientAtL cl lp eps V Γ M $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, -, #Hms⟩
  ihave #Hreg := view.leaseRegs_of_members (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse)
    eps Γ M go!"/etcdserverpb.Lease/LeaseRevoke"
    (fun _ => etcdLeaseRevokeSpecV (Gg := hG.goose_globalGS) Γ.kv)
    (etcdLeaseRevokeSpecV (Gg := hG.goose_globalGS) Γ.kv)
    (fun mid _ => view.etcdSvc_leaseRevoke_live Γ mid hauth hlm)
    (fun _ _ _ _ => .rfl) $$ Hms
  icases view.outMD_of_ctxOk ctx cd $$ Hctx with ⟨%om, #Hom⟩
  wp_apply (wp_Revoke lp conn eps
      (GrpcSpec.md (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse)
        (etcdLeaseRevokeSpecV (Gg := hG.goose_globalGS) Γ.kv))
      (fun (_ : LeaseRevokeRespM) => (iprop(∃ σ : KVState, Q σ) : IProp GF))
      ctx om cd id) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iintro !>
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    · unfold etcdLeaseRevokeSpecV revokeGiveK
      iexists Q
      iframe Hgv
      isplitr
      · iexact HQ
      · iintro %m H
        iexact H
    · iintro !> %_
      itrivial
  icases Hres with (⟨%He, %m, Hmsg, HQs⟩ | ⟨%He, -⟩)
  · iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro
      exact He
    iexists m
    iframe Hmsg HQs
  · iapply HΦ
    iframe Hlt
    iright
    ipureintro
    exact ⟨He.1, He.2.2⟩

end proof

end view
end etcd_dist
end EtcdGrove
end Perennial
