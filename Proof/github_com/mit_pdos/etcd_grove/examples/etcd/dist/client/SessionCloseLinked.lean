/- Session.Close over the distributed client's retrying Revoke. The caller
justifies each attempt with the same key history invariant. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.SessionStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LocksLease
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Session__Close
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Session__Orphan

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client concurrency etcd_dist etcd_dist.view
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [api_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

abbrev RevokeTable (Γ : DistView) : Prop :=
  ∀ mid : w64, etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseRevoke" =
    some (.unary ⟨(pbLeaseRevokeRequestU (GF := GF)).wire, (pbLeaseRevokeResponse (GF := GF)).wire,
      GrpcSpec.md (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse)
        (etcdLeaseRevokeSpecV Γ.kv), false⟩)

theorem revokeTable_of_revocable (Γ : DistView) (ha : Γ.auth = false) (hl : Γ.kv.lm = .revocable) :
    RevokeTable (GF := GF) (hG := hG) Γ := by
  intro mid
  unfold etcdSvc etcdKvSvc etcdKvSvcW etcdLeaseSvc
  simp (config := { decide := true }) [ha, hl]
  exact ⟨⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, HEq.rfl⟩

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem sessionRevokeClient_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString)
    (V : WEnv GF) (Γ : DistView) (γ : KMNames) (id : w64)
    (hrev : ∀ σ : KVState, γ.W σ.changes → γ.W (kvOpStep (.leaseRevoke id) σ).changes)
    (hk : γ.kv = Γ.kv)
    (htable : RevokeTable (GF := GF) (hG := hG) Γ)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kmInv γ ⊢ sessionRevokeClient cl id := by
  iintro ⟨#Pc, #Pctx, #Hcl, #Hnp, #Hm, #Hinv⟩
  ihave #Hcl' := Hcl
  iunfold isNewClient at Hcl'
  icases Hcl' with ⟨-, -, -, -, ⟨%lp, #Hlf, -⟩, -⟩
  ihave #Hlc := leaseClientAtL_of_members cl lp eps V Γ $$ [$Hcl $Hnp $Hlf $Hm]
  icases lessorRemote_of_leaseClientAtL cl lp eps V Γ (fun _ => True) $$ Hlc with ⟨%conn, #Hrem⟩
  iunfold leaseClientAtL at Hlc
  icases Hlc with ⟨-, -, -, #Hms⟩
  ihave #Hreg := leaseRegs_of_members (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse)
    eps Γ (fun _ => True) go!"/etcdserverpb.Lease/LeaseRevoke"
    (fun _ => etcdLeaseRevokeSpecV Γ.kv) (etcdLeaseRevokeSpecV Γ.kv)
    (fun mid _ => htable mid) (fun _ _ _ _ => .rfl) $$ Hms
  ihave #Hall := client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  unfold sessionRevokeClient
  iexists lessorIfaceOf lp
  iframe Hlf
  iintro !> %ci %cd %Φ !> ⟨Hlt, #Hctx, #Hmd⟩ HΦ
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hmd]
  iunfold client.ctxErrClientAllW at Hall
  ihave #Hce := Hall $$ %ci %cd Hctx
  icases outMD_of_ctxOk ci cd $$ Hok with ⟨%om, #Hom⟩
  iapply (client.v3.lessor.wp_Revoke lp conn eps
    (GrpcSpec.md (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse) (etcdLeaseRevokeSpecV Γ.kv))
    (fun _ => iprop(True)) ci om cd id) $$ [Hlt]
  · iframe Pc Hlt Hrem Hreg Hom Hok Hce
    imodintro
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    rotate_left
    · iintro !> %_; itrivial
    unfold etcdLeaseRevokeSpecV
    isplitr
    · rw [← hk]
      iapply kmWriteAu_ignore γ (.leaseRevoke id) (fun σ _ h => hrev σ h)
      iexact Hinv
    iintro %_
    itrivial
  inext
  iintro %resp %err ⟨Hlt, -⟩
  iapply HΦ
  iexact Hlt

end Perennial.EtcdGrove.etcd_dist_client
