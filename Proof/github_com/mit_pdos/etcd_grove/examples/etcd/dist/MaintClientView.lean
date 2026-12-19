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

/-- A single real service at `a`, preserving every member method with
its original specification and refusal flag. Auth-on stays exact. -/
def callerAddrAt (a : GoString) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(∃ (σ : NetSlotGS) (Svc : GrpcSvc GF),
    grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a Svc ∗
    ⌜∀ name e, etcdSvc (GF := GF) Γ mid name = some e → Svc name = some e⌝ ∗
    ⌜Γ.auth = true → Svc = etcdSvc Γ mid⌝)

instance callerAddrAt_persistent (a : GoString) (Γ : DistView) (mid : w64) :
    Persistent (callerAddrAt (GF := GF) a Γ mid) := by
  unfold callerAddrAt; infer_instance

theorem callerAddrAt_of_addr (a : GoString) (Γ : DistView) (mid : w64) :
    etcdAddrAt (GF := GF) a Γ mid ⊢ callerAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAt
  iintro ⟨%σ, #Ha⟩
  iexists σ, (etcdSvc (GF := GF) Γ mid)
  iframe Ha
  isplitl []
  · ipureintro; exact fun _ _ h => h
  ipureintro; exact fun _ => rfl

theorem callerAddrAt_of_maint (a : GoString) (Γ : DistView) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) :
    etcdAddrAtMaintW a Γ none mid H ⊢ callerAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAtMaintW
  iintro ⟨%σ, #Ha⟩
  iexists σ, (etcdSvcMaintW Γ none mid H)
  iframe Ha
  isplitl []
  · ipureintro; exact etcdSvcMaintW_preserves Γ none mid H
  ipureintro; exact etcdSvcMaintW_authOn Γ none mid H

theorem callerAddrAt_authOn (a : GoString) (Γ : DistView) (mid : w64) (ha : Γ.auth = true) :
    callerAddrAt (GF := GF) a Γ mid ⊢ etcdAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAt
  iintro ⟨%σ, %Svc, #Ha, -, %h⟩
  have heq := h ha
  subst Svc
  iexists σ
  iexact Ha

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
    (h _ _ (by unfold etcdSvc; rw [ite_eq_left ha]; rfl)))
  iframe Ha
  iapply etcdWatchSpecV_own

/-- Caller knowledge per endpoint, including the same member index on
each client's unary and streaming views of the endpoint. -/
def callerMembersAt (eps : List GoString) (Γ : DistView) : IProp GF :=
  iprop([∗list] a ∈ eps, ∃ mid : w64, callerAddrAt (GF := GF) a Γ mid)

instance callerMembersAt_persistent (eps : List GoString) (Γ : DistView) :
    Persistent (callerMembersAt (GF := GF) eps Γ) := by
  unfold callerMembersAt; infer_instance

theorem callerMembersAt_of_members (eps : List GoString) (Γ : DistView) :
    membersAt (GF := GF) eps Γ ⊢ callerMembersAt eps Γ := by
  unfold membersAt callerMembersAt
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, Ha⟩
  iexists mid
  iapply callerAddrAt_of_addr $$ Ha

theorem callerMembersAt_of_maint (eps : List GoString) (Γ : DistView)
    (H : w64 → w64 → w32 → IProp GF) :
    ([∗list] a ∈ eps, ∃ mid : w64, etcdAddrAtMaintW a Γ none mid H) ⊢
      callerMembersAt eps Γ := by
  unfold callerMembersAt
  iintro Hms
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ Hms
  iintro ⟨%mid, Ha⟩
  iexists mid
  iapply callerAddrAt_of_maint $$ Ha

theorem callerMembersAt_authOn (eps : List GoString) (Γ : DistView) (ha : Γ.auth = true) :
    callerMembersAt (GF := GF) eps Γ ⊢ membersAt eps Γ := by
  unfold callerMembersAt membersAt
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, Ha⟩
  iexists mid
  iapply callerAddrAt_authOn _ Γ mid ha $$ Ha

end view

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem kvRegsV_of_callerAddr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64)
    (hauth : Γ.auth = false) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ client.kvRegsV a Γ.kv := by
  iintro #Ha
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hSvc, -⟩
  unfold client.kvRegsV
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbPutRequest) (Rep := pbPutResponse) _ _ _ _
      (client.etcdPutSpecVW_none Γ.kv))
    iapply (isGrpcRpcMd_of_addr (Req := pbPutRequest) (Rep := pbPutResponse) (σ := σ) a
      go!"/etcdserverpb.KV/Put" Svc (client.etcdPutSpecVW Γ.kv none) true
      (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_put Γ.kv)))) $$ Ha
  isplitl []
  · iapply (isGrpcRpcMd_of_addr (Req := pbRangeRequest) (Rep := pbRangeResponse) (σ := σ) a
      go!"/etcdserverpb.KV/Range" Svc (client.etcdRangeSpecV Γ.kv) true
      (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_range Γ.kv)))) $$ Ha
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) _ _ _ _
      (client.etcdDeleteSpecVW_none Γ.kv))
    iapply (isGrpcRpcMd_of_addr (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse)
      (σ := σ) a go!"/etcdserverpb.KV/DeleteRange" Svc (client.etcdDeleteSpecVW Γ.kv none)
      true (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_delete Γ.kv)))) $$ Ha
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbTxnRequest) (Rep := pbTxnResponse) _ _ _ _
      (client.etcdTxnSpecVLW_none Γ.kv))
    iapply (isGrpcRpcMd_of_addr (Req := pbTxnRequest) (Rep := pbTxnResponse) (σ := σ) a
      go!"/etcdserverpb.KV/Txn" Svc (client.etcdTxnSpecVLW Γ.kv none) true
      (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_txn Γ.kv)))) $$ Ha
  · iapply (isGrpcRpcMd_of_addr (Req := pbCompactionRequest) (Rep := pbCompactionResponse)
      (σ := σ) a go!"/etcdserverpb.KV/Compact" Svc (client.etcdCompactSpecV Γ.kv)
      true (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_compact Γ.kv)))) $$ Ha

theorem kvViewAt_of_callerAddr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64)
    (hauth : Γ.auth = false) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ kvViewAt a Γ.kv := by
  iintro #Ha
  ihave #Hr := kvRegsV_of_callerAddr a Γ mid hauth $$ Ha
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hSvc, -⟩
  unfold kvViewAt
  isplitl []
  · iexact Hr
  isplitl []
  · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/Put" Svc _
      (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_put Γ.kv))) rfl) $$ Ha
  isplitl []
  · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/DeleteRange" Svc _
      (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_delete Γ.kv))) rfl) $$ Ha
  isplitl []
  · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/Txn" Svc _
      (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_txn Γ.kv))) rfl) $$ Ha
  · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/Range" Svc _
      (hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_range Γ.kv))) rfl) $$ Ha

theorem leaseReg_of_callerAddr {Req Rep : ProtoMsg GF} [π : NetProtoGS] (a : GoString) (Γ : DistView)
    (M : w64 → Prop) (name : GoString) (S : w64 → GrpcSpec Req Rep) (S' : GrpcSpec Req Rep)
    (h : ∀ mid, M mid → etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid name =
      some (.unary ⟨Req.wire, Rep.wire, GrpcSpec.md (S mid), false⟩))
    (hw : ∀ mid, M mid → ∀ m Φ, S' m Φ ⊢ S mid m Φ) :
    (∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcRpcMd a name (GrpcSpec.md S') := by
  iintro ⟨%mid, %hM, #Ha⟩
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hSvc, -⟩
  ihave #Hr := (isGrpcRpcMd_of_addr (σ := σ) a name _ (GrpcSpec.md (S mid)) false (hSvc _ _ (h mid hM))) $$ Ha
  iapply (isGrpcRpcMd_mono a name (GrpcSpec.md (S mid)) (GrpcSpec.md S') (fun md m Φ Ψe => by
    iintro ⟨H, #H'⟩
    isplitl [H]
    · iapply (hw mid hM m Φ) $$ H
    iexact H')) $$ Hr

end kv

end Perennial.EtcdGrove.etcd_dist
end
