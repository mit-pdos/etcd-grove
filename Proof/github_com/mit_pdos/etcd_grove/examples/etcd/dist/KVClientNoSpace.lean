/- Lean-first (no Rocq counterpart).

# The dist deployment's KV clients whose reads, deletes and compactions no member answers "no space" (#89)

`isKvNS_of_kvClientAt`: with auth off, `New`'s client of the view's endpoints is one whose `Get`, `Delete` and `Compact`
return no error of `ErrNoSpace`'s text (`client.isKvNS`): each member's table registers those methods as never answered
so (`etcdKvSvc`), and none of its KV methods refuses.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.NoSpaceCalls

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **What an auth-off member's address registers of the methods that store nothing** (persistent): never answered "no
space", and `Compact` never refused (the others: `kvViewAt`). -/
def kvNSAt (a : GoString) (γk : KVNames) : IProp GF :=
  iprop(isGrpcRpcMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) a go!"/etcdserverpb.KV/Range"
      (neverNoSpace (etcdRangeSpecV γk)) ∗
    isGrpcRpcMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) a go!"/etcdserverpb.KV/DeleteRange"
      (neverNoSpace (etcdDeleteSpecV γk)) ∗
    isGrpcRpcMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse) a go!"/etcdserverpb.KV/Compact"
      (neverNoSpace (etcdCompactSpecV γk)) ∗
    isGrpcRpcNR a go!"/etcdserverpb.KV/Compact")

instance kvNSAt_persistent (a : GoString) (γk : KVNames) : Persistent (kvNSAt (GF := GF) a γk) := by
  unfold kvNSAt; infer_instance

theorem kvNSAt_of_callerAddr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ kvNSAt a Γ.kv := by
  iintro #Ha
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hSvc, -⟩
  unfold kvNSAt
  isplitl []
  · rcases hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_range Γ.kv)) with h | ⟨-, fl, h⟩
    · iapply (isGrpcRpcMd_of_addr (Req := pbRangeRequestU) (Rep := pbRangeResponse) (σ := σ) a
        go!"/etcdserverpb.KV/Range" Svc (neverNoSpace (etcdRangeSpecV Γ.kv)) true h) $$ Ha
    · iapply (isGrpcRpcMd_mono (Req := pbRangeRequestU) (Rep := pbRangeResponse) a go!"/etcdserverpb.KV/Range"
        (neverNoSpace (etcdRangeSpecVF Γ.kv fl)) (neverNoSpace (etcdRangeSpecV Γ.kv))
        (etcdRangeSpecV_VF_never Γ.kv fl))
      iapply (isGrpcRpcMd_of_addr (Req := pbRangeRequestU) (Rep := pbRangeResponse) (σ := σ) a
        go!"/etcdserverpb.KV/Range" Svc (neverNoSpace (etcdRangeSpecVF Γ.kv fl)) true h) $$ Ha
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) a
      go!"/etcdserverpb.KV/DeleteRange" (neverNoSpace (etcdDeleteSpecVW Γ.kv none))
      (neverNoSpace (etcdDeleteSpecV Γ.kv))
      (fun md o Φ Ψe => etcdDeleteSpecVW_none Γ.kv md o Φ (butNoSpace Ψe)))
    iapply (isGrpcRpcMd_of_addr (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
      (σ := σ) a go!"/etcdserverpb.KV/DeleteRange" Svc (neverNoSpace (etcdDeleteSpecVW Γ.kv none))
      true (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_delete Γ.kv)) (by decide))) $$ Ha
  isplitl []
  · iapply (isGrpcRpcMd_of_addr (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
      (σ := σ) a go!"/etcdserverpb.KV/Compact" Svc (neverNoSpace (etcdCompactSpecV Γ.kv))
      true (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_compact Γ.kv)) (by decide))) $$ Ha
  · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/Compact" Svc _
      (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_compact Γ.kv)) (by decide)) rfl) $$ Ha

theorem kvNSAt_of_callers [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = false) (eps : List GoString) :
    callerMembersAt (Gg := hG.goose_globalGS) eps Γ ⊢ [∗list] a ∈ eps, kvNSAt a Γ.kv := by
  unfold callerMembersAt
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, Ha⟩
  iapply kvNSAt_of_callerAddr _ Γ mid hauth $$ Ha

/-- **A KV client of an auth-off view's members is never answered "no space" to a read, a delete or a compaction.** -/
theorem isKvNS_of_kvClientAt [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) :
    kvClientAt cl api eps V Γ ⊢ client.isKvNS api Γ.kv := by
  iintro #H
  iunfold kvClientAt at H
  icases H with ⟨#Hcl, -, #Hkf, #Hms⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, ⟨%api', #Hkf', #Hobj⟩, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hkf Hkf'
  have hapi : api' = api := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hapi
  ihave #Hv := kvViewAt_of_callers Γ hauth eps $$ Hms
  ihave #Hn := kvNSAt_of_callers Γ hauth eps $$ Hms
  unfold client.isKvNS
  iexists eps
  iframe Hobj
  isplitl []
  · iapply (isGrpcRpcsMd_of_each (Req := pbRangeRequestU) (Rep := pbRangeResponse) _ _ (fun a => kvNSAt (GF := GF) a Γ.kv)
      (fun a => by unfold kvNSAt; iintro ⟨H, -⟩; iexact H) eps) $$ Hn
  isplitl []
  · iapply (isGrpcRpcsMd_of_each (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) _ _ (fun a => kvNSAt (GF := GF) a Γ.kv)
      (fun a => by unfold kvNSAt; iintro ⟨-, H, -⟩; iexact H) eps) $$ Hn
  isplitl []
  · iapply (isGrpcRpcsMd_of_each (Req := pbCompactionRequestU) (Rep := pbCompactionResponse) _ _ (fun a => kvNSAt (GF := GF) a Γ.kv)
      (fun a => by unfold kvNSAt; iintro ⟨-, -, H, -⟩; iexact H) eps) $$ Hn
  isplitl []; rotate_left
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvNSAt (GF := GF) a Γ.kv)
      (fun a => by unfold kvNSAt; iintro ⟨-, -, -, H⟩; iexact H) eps) $$ Hn
  unfold kvWriteNR
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_put a Γ.kv) eps) $$ Hv
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_del a Γ.kv) eps) $$ Hv
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_txn a Γ.kv) eps) $$ Hv
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_range a Γ.kv) eps) $$ Hv

end kv

end etcd_dist
end EtcdGrove
end Perennial
