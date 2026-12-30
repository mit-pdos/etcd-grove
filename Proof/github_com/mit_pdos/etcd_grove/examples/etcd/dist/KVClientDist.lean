/- Lean-first (no Rocq counterpart).

# What the clientv3 KV contracts across machines take of the client (`notes/etcd-dist-plan.md` §18.4)

`kvClientAt cl api eps V Γ`: `New`'s client `cl` of the endpoints `eps` (no proxy dial path), its `KV`
field the `*kv` `api`, every endpoint serving a member of the cluster view `Γ` (`callerMembersAt`);
`kvClient_of_new` builds it from `New`'s result. With auth off it is a client of the cluster's KV that
sends a write at most once (`isKv_of_kvClientAt`, stage B′): each endpoint's table (`etcdSvc`) registers
etcd's KV methods at the view specs, flagged as never refusing, so the client's specs (`kv.Put.spec`, ...)
apply across machines.

`putGetInvK γk γf key val`: putget's client invariant (`client.putGetInv`) at KV names, not read names
(`client.putGetInv γ = putGetInvK γ.kv`, `putGetInv_eq_K`): what a deployment's start allocates at the cluster's
view's KV names (`putGetInvK_alloc`), with its put and read updates (`putAu_of_putGetInvK`,
`getAu_of_putGetInvK`, `client.putAu_of_putGetInv`'s and `client.getAu_of_putGetInv`'s proofs at KV names):
the start of a deployment whose configuration the programs refuse has no read names to give.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CallerView
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.PutThenGet
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV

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

/-- **What every KV contract across machines takes of the client** (persistent; see the file header). -/
def kvClientAt [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) :
    IProp GF :=
  iprop(isNewClient cl eps V ∗ clientNoProxy cl ∗
    clientF cl go!"KV" ↦□ interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
    callerMembersAt (Gg := hG.goose_globalGS) eps Γ)

instance kvClientAt_persistent [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) : Persistent (kvClientAt cl api eps V Γ) := by
  unfold kvClientAt; infer_instance

/-- **`New`'s client of endpoints serving the view, with no proxy dial path, is a KV client of it**:
`isNewClient` names its `KV` field's `*kv`. -/
theorem kvClient_of_callers [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) :
    isNewClient cl eps V ∗ clientNoProxy cl ∗ callerMembersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      ∃ api : Loc, kvClientAt cl api eps V Γ := by
  iintro ⟨#Hcl, #Hnp, #Hms⟩
  ihave #Hcl' := Hcl
  iunfold isNewClient at Hcl'
  icases Hcl' with ⟨-, -, ⟨%api, #Hkvf, -⟩, -⟩
  iexists api
  iunfold kvClientAt
  iframe #

theorem kvClient_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) :
    isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      ∃ api : Loc, kvClientAt cl api eps V Γ := by
  iintro ⟨Hcl, Hnp, Hms⟩
  ihave Hms := callerMembersAt_of_members eps Γ $$ Hms
  iapply kvClient_of_callers cl eps V Γ $$ [$Hcl $Hnp $Hms]

/-- **Each endpoint's flagged entries are the endpoints'**: a no-refusal registration at each endpoint
of `addrs` is one at `addrs` (`isGrpcRpcsNR`). -/
theorem isGrpcRpcsNR_of_each (name : GoString) (P : GoString → IProp GF)
    (h : ∀ a, P a ⊢ isGrpcRpcNR a name) :
    ∀ addrs : List GoString, ([∗list] a ∈ addrs, P a) ⊢ isGrpcRpcsNR addrs name
  | [] => by iintro -; unfold isGrpcRpcsNR; itrivial
  | [a] => by
    iintro H
    iapply (h a)
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF) (Φ := fun _ a => P a)).1 $$ H
  | a :: b :: rest => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, Hr⟩
    unfold isGrpcRpcsNR
    isplitl [Ha]
    · iapply (h a) $$ Ha
    · iapply (isGrpcRpcsNR_of_each name P h (b :: rest)) $$ Hr

/-- **What an auth-off member's address gives a client** (persistent): an address serving etcd's table
for a member of an auth-off view registers etcd's KV methods at the view specs (`kvRegsV`), and its
`Put`, `DeleteRange`, `Txn` and (K8-51) `Range` entries are flagged as never refusing (`etcdKvSvc`). -/
def kvViewAt (a : GoString) (γk : KVNames) : IProp GF :=
  iprop(client.kvRegsV a γk ∗ isGrpcRpcNR a go!"/etcdserverpb.KV/Put" ∗
    isGrpcRpcNR a go!"/etcdserverpb.KV/DeleteRange" ∗ isGrpcRpcNR a go!"/etcdserverpb.KV/Txn" ∗
    isGrpcRpcNR a go!"/etcdserverpb.KV/Range")

instance kvViewAt_persistent (a : GoString) (γk : KVNames) : Persistent (kvViewAt (GF := GF) a γk) := by
  unfold kvViewAt; infer_instance

theorem kvViewAt_regs (a : GoString) (γk : KVNames) : kvViewAt (GF := GF) a γk ⊢ client.kvRegsV a γk := by
  unfold kvViewAt; iintro ⟨H, -⟩; iexact H

theorem kvViewAt_put (a : GoString) (γk : KVNames) :
    kvViewAt (GF := GF) a γk ⊢ isGrpcRpcNR a go!"/etcdserverpb.KV/Put" := by
  unfold kvViewAt; iintro ⟨-, H, -⟩; iexact H

theorem kvViewAt_del (a : GoString) (γk : KVNames) :
    kvViewAt (GF := GF) a γk ⊢ isGrpcRpcNR a go!"/etcdserverpb.KV/DeleteRange" := by
  unfold kvViewAt; iintro ⟨-, -, H, -⟩; iexact H

theorem kvViewAt_txn (a : GoString) (γk : KVNames) :
    kvViewAt (GF := GF) a γk ⊢ isGrpcRpcNR a go!"/etcdserverpb.KV/Txn" := by
  unfold kvViewAt; iintro ⟨-, -, -, H, -⟩; iexact H

theorem kvViewAt_range (a : GoString) (γk : KVNames) :
    kvViewAt (GF := GF) a γk ⊢ isGrpcRpcNR a go!"/etcdserverpb.KV/Range" := by
  unfold kvViewAt; iintro ⟨-, -, -, -, H⟩; iexact H

theorem kvRegsV_of_callerAddr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64)
    (hauth : Γ.auth = false) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ client.kvRegsV a Γ.kv := by
  iintro #Ha
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hSvc, -⟩
  unfold client.kvRegsV
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _ _
      (client.etcdPutSpecVW_none Γ.kv))
    iapply (isGrpcRpcMd_of_addr (Req := pbPutRequestU) (Rep := pbPutResponse) (σ := σ) a
      go!"/etcdserverpb.KV/Put" Svc (client.etcdPutSpecVW Γ.kv none) true
      (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_put Γ.kv)) (by decide))) $$ Ha
  isplitl []
  · rcases hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_range Γ.kv)) with h | ⟨-, fl, h⟩
    · iapply (isGrpcRpcMd_mono (Req := pbRangeRequestU) (Rep := pbRangeResponse) a go!"/etcdserverpb.KV/Range"
        (client.neverNoSpace (client.etcdRangeSpecV Γ.kv)) (client.etcdRangeSpecV Γ.kv)
        (client.etcdRangeSpecV_never Γ.kv))
      iapply (isGrpcRpcMd_of_addr (Req := pbRangeRequestU) (Rep := pbRangeResponse) (σ := σ) a
        go!"/etcdserverpb.KV/Range" Svc (client.neverNoSpace (client.etcdRangeSpecV Γ.kv)) true h) $$ Ha
    · iapply (isGrpcRpcMd_mono (Req := pbRangeRequestU) (Rep := pbRangeResponse) a go!"/etcdserverpb.KV/Range"
        (client.neverNoSpace (client.etcdRangeSpecVF Γ.kv fl)) (client.etcdRangeSpecV Γ.kv)
        (fun md o Φ Ψe => (client.etcdRangeSpecV_never Γ.kv md o Φ Ψe).trans
          (client.etcdRangeSpecV_VF_never Γ.kv fl md o Φ Ψe)))
      iapply (isGrpcRpcMd_of_addr (Req := pbRangeRequestU) (Rep := pbRangeResponse) (σ := σ) a
        go!"/etcdserverpb.KV/Range" Svc (client.neverNoSpace (client.etcdRangeSpecVF Γ.kv fl)) true h) $$ Ha
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) a
      go!"/etcdserverpb.KV/DeleteRange" (client.neverNoSpace (client.etcdDeleteSpecVW Γ.kv none))
      (client.etcdDeleteSpecV Γ.kv)
      (fun md o Φ Ψe => (client.etcdDeleteSpecVW_none Γ.kv md o Φ Ψe).trans
        (client.etcdDeleteSpecVW_never Γ.kv none md o Φ Ψe)))
    iapply (isGrpcRpcMd_of_addr (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
      (σ := σ) a go!"/etcdserverpb.KV/DeleteRange" Svc (client.neverNoSpace (client.etcdDeleteSpecVW Γ.kv none))
      true (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_delete Γ.kv)) (by decide))) $$ Ha
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _
      (client.etcdTxnSpecVLW_none Γ.kv))
    iapply (isGrpcRpcMd_of_addr (Req := pbTxnRequestU) (Rep := pbTxnResponse) (σ := σ) a
      go!"/etcdserverpb.KV/Txn" Svc (client.etcdTxnSpecVLW Γ.kv none) true
      (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_txn Γ.kv)) (by decide))) $$ Ha
  · iapply (isGrpcRpcMd_mono (Req := pbCompactionRequestU) (Rep := pbCompactionResponse) a go!"/etcdserverpb.KV/Compact"
      (client.neverNoSpace (client.etcdCompactSpecV Γ.kv)) (client.etcdCompactSpecV Γ.kv)
      (client.etcdCompactSpecV_never Γ.kv))
    iapply (isGrpcRpcMd_of_addr (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
      (σ := σ) a go!"/etcdserverpb.KV/Compact" Svc (client.neverNoSpace (client.etcdCompactSpecV Γ.kv))
      true (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_compact Γ.kv)) (by decide))) $$ Ha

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
      (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_put Γ.kv)) (by decide)) rfl) $$ Ha
  isplitl []
  · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/DeleteRange" Svc _
      (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_delete Γ.kv)) (by decide)) rfl) $$ Ha
  isplitl []
  · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/Txn" Svc _
      (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_txn Γ.kv)) (by decide)) rfl) $$ Ha
  · rcases hSvc _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_range Γ.kv)) with h | ⟨-, fl, h⟩
    · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/Range" Svc _ h rfl) $$ Ha
    · iapply (isGrpcRpcNR_of_addr (σ := σ) a go!"/etcdserverpb.KV/Range" Svc _ h rfl) $$ Ha

theorem kvViewAt_of_callers [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = false) (eps : List GoString) :
    callerMembersAt (Gg := hG.goose_globalGS) eps Γ ⊢ [∗list] a ∈ eps, kvViewAt a Γ.kv := by
  unfold callerMembersAt
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, Ha⟩
  iapply kvViewAt_of_callerAddr _ Γ mid hauth $$ Ha

theorem kvRegsV_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64)
    (hauth : Γ.auth = false) :
    etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ client.kvRegsV a Γ.kv := by
  iintro Ha
  iapply kvRegsV_of_callerAddr a Γ mid hauth
  iapply callerAddrAt_of_addr $$ Ha

theorem kvViewAt_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64)
    (hauth : Γ.auth = false) :
    etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ kvViewAt a Γ.kv := by
  iintro Ha
  iapply kvViewAt_of_callerAddr a Γ mid hauth
  iapply callerAddrAt_of_addr $$ Ha

theorem kvViewAt_of_members [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = false) :
    ∀ eps : List GoString, membersAt (Gg := hG.goose_globalGS) eps Γ ⊢ [∗list] a ∈ eps, kvViewAt a Γ.kv := by
  intro eps
  iintro Hms
  iapply kvViewAt_of_callers Γ hauth eps
  iapply callerMembersAt_of_members $$ Hms

/-- The registrations at the client's actual targets suffice even when
each member also serves unrelated methods. -/
theorem isKv_of_views (api : Loc) (eps : List GoString) (γk : KVNames) :
    kvObjAt (GF := GF) api eps ∗ ([∗list] a ∈ eps, kvViewAt a γk) ⊢ client.isKv api γk false := by
  iintro ⟨#Hobj, #Hv⟩
  unfold client.isKv
  iexists eps
  iframe Hobj
  isplitl []
  · iapply (BigSepL.bigSepL_mono (PROP := IProp GF) (Φ := fun _ a => kvViewAt a γk)
      (Ψ := fun _ a => client.kvRegsV a γk) (l := eps) (fun _ => kvViewAt_regs _ _)) $$ Hv
  unfold client.kvDupNR kvWriteNR
  iright
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a γk)
      (fun a => kvViewAt_put a γk) eps) $$ Hv
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a γk)
      (fun a => kvViewAt_del a γk) eps) $$ Hv
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a γk)
      (fun a => kvViewAt_txn a γk) eps) $$ Hv
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a γk)
      (fun a => kvViewAt_range a γk) eps) $$ Hv

/-- Exactly what the promoted Put and Get calls use: the `KV` field and its `*kv`. -/
def kvCallsAt (cl api : Loc) (Γ : DistView) : IProp GF :=
  iprop(clientF cl go!"KV" ↦□ interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
    client.isKv api Γ.kv false)

instance kvCallsAt_persistent (cl api : Loc) (Γ : DistView) :
    Persistent (kvCallsAt (GF := GF) cl api Γ) := by unfold kvCallsAt; infer_instance

/-- The client's `KV` field, which a promoted call loads. -/
theorem kvCallsAt_kv (cl api : Loc) (Γ : DistView) :
    kvCallsAt (GF := GF) cl api Γ ⊢ clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api := by
  unfold kvCallsAt
  iintro ⟨#H, -⟩
  iexact H

/-- The client's `KV` field, which a promoted call loads. -/
theorem kvClientAt_kv [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) :
    kvClientAt cl api eps V Γ ⊢ clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api := by
  unfold kvClientAt
  iintro ⟨-, -, #H, -⟩
  iexact H

theorem kvCallsAt_of_new (cl : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) :
    isNewClient cl eps V ∗ clientNoProxy cl ∗ ([∗list] a ∈ eps, kvViewAt a Γ.kv) ⊢
      ∃ api : Loc, kvCallsAt cl api Γ := by
  iintro ⟨#Hcl, -, #Hv⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, ⟨%api, #Hkf, #Hobj⟩, -⟩
  iexists api
  iunfold kvCallsAt; iframe Hkf
  iapply isKv_of_views api eps Γ.kv $$ [$Hobj $Hv]

/-- **A KV client of an auth-off view's members is a client of the cluster's KV that sends a write at
most once** (stage B′, 2026-11-28): `kvClientAt`'s `*kv` over the endpoints, each endpoint registering
etcd's KV methods at the view specs, every write method (and, K8-51, `Range`) flagged as never refusing at every endpoint. -/
theorem isKv_of_kvClientAt [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) :
    kvClientAt cl api eps V Γ ⊢ client.isKv api Γ.kv false := by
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
  iapply isKv_of_views _ eps Γ.kv $$ [$Hobj $Hv]

theorem kvCallsAt_of_kvClientAt [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) :
    kvClientAt cl api eps V Γ ⊢ kvCallsAt cl api Γ := by
  iintro #Hkc
  ihave #Hkv := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkc
  iunfold kvClientAt at Hkc
  icases Hkc with ⟨-, -, #Hkf, -⟩
  iunfold kvCallsAt; iframe Hkf Hkv

/-- An auth-off member's address registers `Txn` at the wide view spec (its table's entry, `etcdKvSvc_txn`). -/
theorem txnRegL_of_caller [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢
      isGrpcRpcMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) a go!"/etcdserverpb.KV/Txn"
        (client.etcdTxnSpecVLW Γ.kv none) := by
  iintro #Ha
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hSvc, -⟩
  iapply (isGrpcRpcMd_of_addr (Req := pbTxnRequestU) (Rep := pbTxnResponse) (σ := σ) a
    go!"/etcdserverpb.KV/Txn" Svc (client.etcdTxnSpecVLW Γ.kv none) true
    (hSvc.ne (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_txn Γ.kv)) (by decide))) $$ Ha

theorem txnRegsL_of_callers [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = false) :
    ∀ eps : List GoString, callerMembersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      [∗list] a ∈ eps, isGrpcRpcMd (Req := pbTxnRequestU (GF := GF)) (Rep := pbTxnResponse) a
        go!"/etcdserverpb.KV/Txn" (client.etcdTxnSpecVLW Γ.kv none)
  | [] => by iintro -; iapply BigSepL.bigSepL_nil.2; itrivial
  | a :: eps => by
    iintro H
    iunfold callerMembersAt at H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%mid, Ha⟩, Hr⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · iapply (txnRegL_of_caller a Γ mid hauth) $$ Ha
    · iapply (txnRegsL_of_callers Γ hauth eps)
      iunfold callerMembersAt
      iexact Hr

theorem txnRegL_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) :
    etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢
      isGrpcRpcMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) a go!"/etcdserverpb.KV/Txn"
        (client.etcdTxnSpecVLW Γ.kv none) := by
  iintro Ha
  iapply txnRegL_of_caller a Γ mid hauth
  iapply callerAddrAt_of_addr $$ Ha

theorem txnRegsL_of_members [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = false) :
    ∀ eps : List GoString, membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      [∗list] a ∈ eps, isGrpcRpcMd (Req := pbTxnRequestU (GF := GF)) (Rep := pbTxnResponse) a
        go!"/etcdserverpb.KV/Txn" (client.etcdTxnSpecVLW Γ.kv none) := by
  intro eps
  iintro Hms
  iapply txnRegsL_of_callers Γ hauth eps
  iapply callerMembersAt_of_members $$ Hms

/-- **A KV client of an auth-off view's members may send a leased transaction** (#90, 2026-12-08): `kvClientAt`'s
`*kv` over endpoints registering `Txn` at the wide view spec (`client.isKvL`, what `txn.Commit.spec`'s leased arm
takes), its writes sent at most once (as `isKv_of_kvClientAt`). -/
theorem isKvL_of_kvClientAt [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) :
    kvClientAt cl api eps V Γ ⊢ client.isKvL api Γ.kv none false := by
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
  unfold client.isKvL
  iexists eps
  iframe Hobj
  isplitl []
  · iapply (txnRegsL_of_callers Γ hauth eps) $$ Hms
  unfold client.kvDupNR kvWriteNR
  iright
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

section inv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **putget's client invariant at KV names** (see the file header). -/
def putGetInvK (γk : KVNames) (γf : GName) (key val : GoString) : IProp GF :=
  inv client.kvClientN iprop(∃ (σ : KVState) (n : Nat), etcdKV γk σ ∗ monoNatAuthOwn γf 1 n ∗
    ⌜client.putGetOk key val σ n⌝)

instance putGetInvK_persistent (γk : KVNames) (γf : GName) (key val : GoString) :
    Persistent (putGetInvK (GF := GF) γk γf key val) := by
  unfold putGetInvK; infer_instance

/-- `client.putGetInv` reads its read names only through their KV names. -/
theorem putGetInv_eq_K (γ : ReadNames) (γf : GName) (key val : GoString) :
    client.putGetInv (GF := GF) γ γf key val = putGetInvK γ.kv γf key val := rfl

/-- **The put's update** (persistent): each firing writes `key ↦ val` and sets the flag; its
result is the flag's lower bound `1`. -/
theorem putAu_of_putGetInvK (γk : KVNames) (γf : GName) (key val : GoString) :
    putGetInvK γk γf key val ⊢
      kvOpAu (GF := GF) γk (.put (putKeyOp key val)) (fun _ => monoNatLbOwn γf 1) := by
  have Hm := client.kvClientN_mask
  iintro #Hinv
  iunfold kvOpAu
  iunfold putGetInvK at Hinv
  iunfold kvAu
  iintro !>
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %n, Hσ, Hmn, %Hok⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hclose $$ [Hσ Hmn] with -
    · inext; iexists σ, n; iframe Hσ Hmn; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hmask with -
    imod (mono_nat_own_update (GF := GF) (γ := γf) (max n 1) (Nat.le_max_left n 1))
      $$ Hmn with ⟨Hmn, #Hlb⟩
    have Hstep := client.kvOpStep_putKey key val σ Hok.1
    imod Hclose $$ [Hσ Hmn] with -
    · inext; iexists (kvOpStep (.put (putKeyOp key val)) σ), (max n 1); iframe Hσ Hmn
      ipureintro; exact ⟨Hstep.1, fun _ => Hstep.2⟩
    imodintro
    iintro !>
    iapply monoNatLbOwn_le 1 (Nat.le_max_right n 1) $$ Hlb

/-- **A get's update after the put fired** (persistent): a read update whose result is that the
state's value of `key` is `val`. -/
theorem getAu_of_putGetInvK (γk : KVNames) (γf : GName) (key val : GoString) :
    putGetInvK γk γf key val ∗ monoNatLbOwn γf 1 ⊢
      kvReadAu (GF := GF) γk
        (fun σ => iprop(⌜(mvcc.findKey key σ.kvs).map EtcdKv.value = some val⌝)) := by
  have Hm := client.kvClientN_mask
  iintro ⟨#Hinv, #Hlb⟩
  iunfold kvReadAu
  iunfold kvAu
  iintro !>
  iauintro
  unfold atomic_acc
  iunfold putGetInvK at Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %n, Hσ, Hmn, %Hok⟩
  ihave %Hv := monoNatLbOwn_valid γf 1 n 1 $$ Hmn Hlb
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hclose $$ [Hσ Hmn] with -
    · inext; iexists σ, n; iframe Hσ Hmn; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hmask with -
    imod Hclose $$ [Hσ Hmn] with -
    · inext; iexists σ, n; iframe Hσ Hmn; ipureintro; exact Hok
    imodintro
    iintro !>
    ipureintro; exact Hok.2 Hv.2

end inv

end etcd_dist
end EtcdGrove
end Perennial

end
