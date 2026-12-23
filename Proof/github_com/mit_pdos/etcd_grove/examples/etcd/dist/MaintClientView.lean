/- A caller needs its methods to be present with their original entries.
It does not require every other name to be unregistered. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section view
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [π : NetProtoGS]

theorem callerAddrAt_of_maint (a : GoString) (Γ : DistView) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) :
    etcdAddrAtMaintW a Γ none mid H fl ⊢ callerAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAtMaintW
  iintro ⟨%σ, #Ha⟩
  iexists σ, (etcdSvcMaintW Γ none mid H fl)
  iframe Ha
  isplitl []
  · ipureintro; exact etcdSvcMaintW_serves Γ mid H fl
  ipureintro; exact etcdSvcMaintW_authOn Γ none mid H fl

theorem watchReg_of_callerAddr (a : GoString) (Γ : DistView) (mid : w64) (ha : Γ.auth = false) :
    callerAddrAt (GF := GF) a Γ mid ⊢
      ∃ σ : NetSlotGS, grpcStreamSvcAt (Gg := Gg) (π := π) (σ := σ) a go!"/etcdserverpb.Watch/Watch"
        watchReqWire watchRespWire watchUpV (etcdWatchSpecV Γ.kv mid) := by
  unfold callerAddrAt
  iintro ⟨%σ, %Svc, #Ha, %h, -⟩
  iexists σ
  iapply (grpcStreamSvcAt_of_addr (Gg := Gg) (π := π) (σ := σ)
    a go!"/etcdserverpb.Watch/Watch" Svc watchReqWire watchRespWire watchUpV
    (etcdWatchDnV Γ.kv mid) (etcdWatchSpecV Γ.kv mid)
    (h.ne (by unfold etcdSvc; rw [ite_eq_left ha]; rfl) (by decide)))
  iframe Ha
  iapply etcdWatchSpecV_own

theorem callerMembersAt_of_maint (eps : List GoString) (Γ : DistView)
    (H : w64 → w64 → w32 → IProp GF) :
    ([∗list] a ∈ eps, ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW a Γ none mid H fl) ⊢
      callerMembersAt eps Γ := by
  unfold callerMembersAt
  iintro Hms
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ Hms
  iintro ⟨%mid, %fl, Ha⟩
  iexists mid
  iapply callerAddrAt_of_maint $$ Ha

end view

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem leaseReg_of_callerAddr {Req Rep : ProtoMsg GF} [π : NetProtoGS] (a : GoString) (Γ : DistView)
    (M : w64 → Prop) (name : GoString) (S : w64 → GrpcSpec Req Rep) (S' : GrpcSpec Req Rep)
    (h : ∀ mid, M mid → etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid name =
      some (.unary ⟨Req.wire, Rep.wire, GrpcSpec.md (S mid), false⟩))
    (hw : ∀ mid, M mid → ∀ m Φ, S' m Φ ⊢ S mid m Φ)
    (hn : name ≠ go!"/etcdserverpb.KV/Range" := by decide) :
    (∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcRpcMd a name (GrpcSpec.md S') := by
  iintro ⟨%mid, %hM, #Ha⟩
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hSvc, -⟩
  ihave #Hr := (isGrpcRpcMd_of_addr (σ := σ) a name _ (GrpcSpec.md (S mid)) false (hSvc.ne (h mid hM) hn)) $$ Ha
  iapply (isGrpcRpcMd_mono a name (GrpcSpec.md (S mid)) (GrpcSpec.md S') (fun md m Φ Ψe => by
    iintro ⟨H, #H'⟩
    isplitl [H]
    · iapply (hw mid hM m Φ) $$ H
    iexact H')) $$ Hr

end kv

end Perennial.EtcdGrove.etcd_dist
end
