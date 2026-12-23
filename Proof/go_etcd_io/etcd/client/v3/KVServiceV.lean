/-
**etcd's KV methods at the view: the member quantified away** (stage S1 of the defined `etcdSvc`,
2026-11-27). Lean-first (no Rocq counterpart).

The view specs (`etcdPutSpecV`, ...: heap-free, at the cluster's KV names `γk` alone, in the
client's own terms) are `KVService.lean`'s, where the client's `isKv` registers them; with the
conversions from the member's auth-off specs (`etcdPutSpecV_E`, `etcdTxnSpecV_E`, ...). Here:

* **The messages' wire parts** (heap-free, `putReqWire`, ...; `pbPutRequest_wire`, ... at a machine's
  heap, `rfl`), as `grpcdriver/SvcG.lean`'s.
* **A member serving its specs over the mode serves the view** (`etcdPutSpecV_M`, ...: the view's
  caller meets the member's spec over the mode, after an update): `Range` in either mode; `DeleteRange`
  in either; `Compact` with auth
  off (the only mode its spec covers); `Put` and `Txn` with auth off (with auth on the member's spec
  gives no revision bound for a write's reply yet).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVServiceOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The messages' wire parts (no heap) -/

section wire
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- A `PutRequest`'s wire part (`pbPutRequest.wire`). -/
abbrev putReqWire : ProtoWire := ⟨etcdserverpb.PutRequest.ty, OpFull, putReqTree, inferInstance⟩

/-- A `PutResponse`'s wire part (`pbPutResponse.wire`). -/
abbrev putRespWire : ProtoWire :=
  ⟨etcdserverpb.PutResponse.ty, PutRespM, putRespTree, inferInstance⟩

/-- A `RangeRequest`'s wire part (`pbRangeRequest.wire`). -/
abbrev rangeReqWire : ProtoWire :=
  ⟨etcdserverpb.RangeRequest.ty, OpFull, rangeReqTree, inferInstance⟩

/-- A `RangeResponse`'s wire part (`pbRangeResponse.wire`). -/
abbrev rangeRespWire : ProtoWire :=
  ⟨etcdserverpb.RangeResponse.ty, RangeRespM, rangeRespTree, inferInstance⟩

/-- A `DeleteRangeRequest`'s wire part (`pbDeleteRangeRequest.wire`). -/
abbrev delReqWire : ProtoWire :=
  ⟨etcdserverpb.DeleteRangeRequest.ty, OpFull, delReqTree, inferInstance⟩

/-- A `DeleteRangeResponse`'s wire part (`pbDeleteRangeResponse.wire`). -/
abbrev delRespWire : ProtoWire :=
  ⟨etcdserverpb.DeleteRangeResponse.ty, DelRespM, delRespTree, inferInstance⟩

/-- A `TxnRequest`'s wire part (`pbTxnRequest.wire`). -/
abbrev txnReqWire : ProtoWire :=
  ⟨etcdserverpb.TxnRequest.ty, TxnModel, txnReqTree, inferInstance⟩

/-- A `TxnResponse`'s wire part (`pbTxnResponse.wire`). -/
abbrev txnRespWire : ProtoWire :=
  ⟨etcdserverpb.TxnResponse.ty, TxnRespM, txnRespTree, inferInstance⟩

/-- A `CompactionRequest`'s wire part (`pbCompactionRequest.wire`). -/
abbrev compactReqWire : ProtoWire :=
  ⟨etcdserverpb.CompactionRequest.ty, CompactReqM, compactReqTree, inferInstance⟩

/-- A `CompactionResponse`'s wire part (`pbCompactionResponse.wire`). -/
abbrev compactRespWire : ProtoWire :=
  ⟨etcdserverpb.CompactionResponse.ty, CompactRespM, compactRespTree, inferInstance⟩

end wire

/-! ## At a machine's heap -/

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbPutRequest_wire : (pbPutRequest (GF := GF)).wire = putReqWire := rfl
theorem pbPutResponse_wire : (pbPutResponse (GF := GF)).wire = putRespWire := rfl
theorem pbRangeRequest_wire : (pbRangeRequest (GF := GF)).wire = rangeReqWire := rfl
theorem pbRangeResponse_wire : (pbRangeResponse (GF := GF)).wire = rangeRespWire := rfl
theorem pbDeleteRangeRequest_wire : (pbDeleteRangeRequest (GF := GF)).wire = delReqWire := rfl
theorem pbDeleteRangeResponse_wire : (pbDeleteRangeResponse (GF := GF)).wire = delRespWire := rfl
theorem pbTxnRequest_wire : (pbTxnRequest (GF := GF)).wire = txnReqWire := rfl
theorem pbTxnResponse_wire : (pbTxnResponse (GF := GF)).wire = txnRespWire := rfl
theorem pbCompactionRequest_wire : (pbCompactionRequest (GF := GF)).wire = compactReqWire := rfl
theorem pbCompactionResponse_wire :
    (pbCompactionResponse (GF := GF)).wire = compactRespWire := rfl

end heap

/-! ## The view's `Txn` with leased writes (#90 step 2 (c), 2026-12-08; ported onto the refusal view 2026-12-08)

The dist table's `Txn` entry (`etcdKvSvcW`): `etcdTxnSpecV` widened by the member's leased arm (`etcdTxnSpecW`'s: at
the revocable lease mode, a writing transaction plain but for its puts' leases and keeping no key's lease,
`txnPlainL`). The in-process `kvRegsV`/`isKv` keep the plain `etcdTxnSpecV` (their members are tied to the view by
`kvSame`, which omits the lease mode); an auth-off member at `kvCongr` serves the wide one (`etcdTxnSpecVL_M`). -/

section viewL
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`txnUpdKV` with leased writes**: a writing transaction plain (`txn.txnPlainK`), or, at the revocable lease
mode, plain but for its puts' leases and keeping no key's lease (`txnPlainL`, the member's `etcdTxnSpecW`'s leased
arm). -/
def txnUpdKVL (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
    (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γ Q) ∨
    (⌜txn.txnReadonly t = false ∧ (txn.txnPlainK t ∨ (γ.lm = .revocable ∧ txnPlainL t))⌝ ∗
      kvOpAu1 γ (.txn t) Q))

/-- **etcd's `Txn` at the view, leased writes admitted**: `etcdTxnSpecV` with `txnUpdKVL` (the refusal, the
shape premises and the error outcome `etcdTxnSpecV`'s). -/
def etcdTxnSpecVL (γk : KVNames) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
  match txnRefusal t with
  | some e => iprop((□ ∀ d, ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗ Ψe e.desc)
  | none =>
    iprop((□ ∀ d, ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗
      ⌜txnNestOk t ∧ txnDepthOk t ∧ (txn.txnReadonly t = true → txnModelIn t)⌝ ∗
      ∃ Q : KVState → IProp GF, txnUpdKVL γk t Q ∗
        ((∀ m : TxnRespM, txnStOkV γk t Q m -∗ Φ m) ∧
         ((∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝) -∗ Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc)))

/-- **`etcdTxnSpecVL` within the cluster's workload `wl`** (as `etcdTxnSpecVW`). -/
def etcdTxnSpecVLW (γk : KVNames) (wl : Option KVWl) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(⌜txn.txnReadonly t = false → KVOp.inWO wl (.txn t)⌝ ∗ etcdTxnSpecVL γk md t Φ Ψe)

/-- The plain view spec's caller meets the leased one's. -/
theorem etcdTxnSpecV_VL (γk : KVNames) md t Φ Ψe :
    etcdTxnSpecV (GF := GF) γk md t Φ Ψe ⊢ etcdTxnSpecVL γk md t Φ Ψe := by
  unfold etcdTxnSpecV etcdTxnSpecVL
  cases txnRefusal t with
  | some e => exact .rfl
  | none =>
  simp only
  unfold txnUpdKV txnUpdKVL
  iintro ⟨#HΨe, %Hpl, %Q, Hd, Hk⟩
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; exact Hpl
  iexists Q
  iframe Hk
  icases Hd with (%H | ⟨%H, #Ha⟩ | ⟨%H, Ha⟩)
  · ileft; ipureintro; exact H
  · iright; ileft; iframe Ha; ipureintro; exact H
  · iright; iright; iframe Ha; ipureintro; exact ⟨H.1, Or.inl H.2⟩

theorem etcdTxnSpecVW_VLW (γk : KVNames) (wl : Option KVWl) md t Φ Ψe :
    etcdTxnSpecVW (GF := GF) γk wl md t Φ Ψe ⊢ etcdTxnSpecVLW γk wl md t Φ Ψe := by
  unfold etcdTxnSpecVW etcdTxnSpecVLW
  iintro ⟨%Hw, H⟩
  isplitr
  · ipureintro; exact Hw
  iapply (etcdTxnSpecV_VL γk md t Φ Ψe) $$ H

theorem etcdTxnSpecVLW_none (γk : KVNames) md t Φ Ψe :
    etcdTxnSpecV (GF := GF) γk md t Φ Ψe ⊢ etcdTxnSpecVLW γk none md t Φ Ψe :=
  (etcdTxnSpecVW_none γk md t Φ Ψe).trans (etcdTxnSpecVW_VLW γk none md t Φ Ψe)

end viewL

/-! ## A client registered at the wide `Txn` (#90 step 2, 2026-12-08: `txn.Commit.spec`'s leased arm)

`isKvL`: `isKvW`'s `Txn` part at the wide view spec `etcdTxnSpecVLW`, which only the dist view registers (its
`Txn` entry, `etcdKvSvcW`; `etcd_dist.isKvL_of_kvClientAt`). What `txn.Commit.spec`'s leased arm asks. -/

section kvL
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The `*kv` `api`'s endpoints serve `Txn` at the wide view spec** (persistent): `api` over endpoints `addrs`, each
registering `Txn` at `etcdTxnSpecVLW γ wl` (leased writes admitted at the revocable lease mode), and the client's
writes sent at most once unless `dup` (`kvDupNR`). -/
def isKvL (api : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) : IProp GF :=
  iprop(∃ addrs : List GoString, kvObjAt api addrs ∗
    ([∗list] a ∈ addrs, isGrpcRpcMd (Req := pbTxnRequest) (Rep := pbTxnResponse) a go!"/etcdserverpb.KV/Txn"
      (etcdTxnSpecVLW γ wl)) ∗ kvDupNR dup addrs)

instance isKvL_persistent (api : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    Persistent (isKvL (GF := GF) api γ wl dup) := by
  have : ∀ a, Persistent (isGrpcRpcMd (Req := pbTxnRequest (GF := GF)) (Rep := pbTxnResponse (GF := GF)) a
      go!"/etcdserverpb.KV/Txn" (etcdTxnSpecVLW (GF := GF) γ wl)) := fun a =>
    isGrpcRpcMd_persistent (Req := pbTxnRequest (GF := GF)) (Rep := pbTxnResponse (GF := GF)) a
      go!"/etcdserverpb.KV/Txn" (etcdTxnSpecVLW (GF := GF) γ wl)
  unfold isKvL; infer_instance

theorem isKvL_rpcTxn (addrs : List GoString) (γ : KVNames) (wl : Option KVWl) :
    ([∗list] a ∈ addrs, isGrpcRpcMd (Req := pbTxnRequest (GF := GF)) (Rep := pbTxnResponse) a
      go!"/etcdserverpb.KV/Txn" (etcdTxnSpecVLW γ wl)) ⊢
      isGrpcRpcsMd (Req := pbTxnRequest) (Rep := pbTxnResponse) addrs go!"/etcdserverpb.KV/Txn"
        (etcdTxnSpecVLW γ wl) :=
  isGrpcRpcsMd_of_each _ _ _ (fun _ => .rfl) addrs

/-- A leased writing transaction's update at `γ` (at the revocable lease mode) is the wide view's `Txn`
precondition at every attempt, with the error outcome `txnErrV` (as `txnPre_V`'s). -/
theorem txnPre_VL (conn : Loc) (om : GrpcMd) (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF)
    (hok : txnRefusal t = none →
      txnNestOk t ∧ txnDepthOk t ∧ (txn.txnReadonly t = true → txnModelIn t))
    (hro : txn.txnReadonly t = false) (hl : γ.lm = .revocable ∧ txnPlainL t) :
    kvOpAu1 γ (.txn t) Q ⊢
      attemptPre (Req := pbTxnRequest) (Rep := pbTxnResponse) conn om
        (etcdTxnSpecVL γ) t (txnStOk γ t Q) (txnErrV t Q) := by
  iintro Hu
  unfold attemptPre etcdTxnSpecVL
  iintro %md -
  have hbox : ⊢ (□ ∀ d, ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → txnErrV (GF := GF) t Q d : IProp GF) := by
    iintro !> %d %hd
    unfold txnErrV
    isplit
    · iintro %he
      subst he
      exfalso; apply hd
      unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs; simp
    · ipureintro
      rintro (he | he) <;> (subst he; exfalso; apply hd; unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs; simp)
  cases hr : txnRefusal t with
  | some e =>
    simp only
    isplitr
    · iapply hbox
    unfold txnErrV
    isplit
    · iintro %he
      exact absurd he (txnRefusal_desc_ne hr)
    · ipureintro
      intro _
      exact ⟨e, hr, rfl⟩
  | none =>
  simp only
  isplitr
  · iapply hbox
  isplitr
  · ipureintro; exact hok hr
  iexists Q
  isplitl [Hu]
  · unfold txnUpdKVL
    iright; iright
    isplitr
    · ipureintro; exact ⟨hro, Or.inr hl⟩
    iexact Hu
  isplit
  · iintro %m Hm
    iapply (txnStOkV_K γ t Q m hr) $$ Hm
  · iintro H
    unfold txnErrV
    isplit
    · iintro -
      iexact H
    · ipureintro
      rintro (he | he)
      · exfalso
        revert he
        unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc
        decide
      · exfalso
        revert he
        unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc
        decide

/-- `txnPre_VL` within the cluster's workload `wl` (as `txnPre_VW`). -/
theorem txnPre_VLW (conn : Loc) (om : GrpcMd) (γ : KVNames) (wl : Option KVWl) (t : TxnModel)
    (Q : KVState → IProp GF)
    (hok : txnRefusal t = none →
      txnNestOk t ∧ txnDepthOk t ∧ (txn.txnReadonly t = true → txnModelIn t))
    (hro : txn.txnReadonly t = false) (hl : γ.lm = .revocable ∧ txnPlainL t)
    (hw : KVOp.inWO wl (.txn t)) :
    kvOpAu1 γ (.txn t) Q ⊢ attemptPre (Req := pbTxnRequest) (Rep := pbTxnResponse) conn om
      (etcdTxnSpecVLW γ wl) t (txnStOk γ t Q) (txnErrV t Q) := by
  iintro Hu
  ihave H := txnPre_VL conn om γ t Q hok hro hl $$ Hu
  unfold attemptPre etcdTxnSpecVLW
  iintro %md Hc
  isplitr
  · ipureintro; exact fun _ => hw
  ispecialize H $$ %md Hc
  iexact H

/-- **`txn.Commit.spec`'s update, split**: the refused case and the plain arms (what `txnAu_updR` takes), or the
leased arm's facts, its registration `isKvL` and its update by the client's kind. -/
theorem txnAuL_split (dup : Bool) (api : Loc) (γ : KVNames) (wl : Option KVWl) (t : TxnModel)
    (Q : KVState → IProp GF) :
    iprop(⌜txnRefusal t ≠ none⌝ ∨ □?dup (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
      (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗
        □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
      (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∨
      (⌜txn.txnReadonly t = false ∧ γ.lm = .revocable ∧ txnPlainL t⌝ ∗ isKvL api γ wl dup ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ⊢
    iprop((⌜txnRefusal t ≠ none⌝ ∨ □?dup (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
      (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗
        □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
      (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ∨
      (⌜txn.txnReadonly t = false ∧ γ.lm = .revocable ∧ txnPlainL t⌝ ∗
        isKvL api γ wl dup ∗ writeUpd (!dup) (kvOpAu1 γ (.txn t) Q))) := by
  cases dup
  · simp only [intuitionisticallyIf, Bool.not_false]
    unfold writeUpd kvOpAu1 kvAu1
    iintro (%Hr | H | H | H | ⟨%h, #HK, Ha⟩)
    · ileft; ileft; ipureintro; exact Hr
    · ileft; iright; ileft; iexact H
    · ileft; iright; iright; ileft; iexact H
    · ileft; iright; iright; iright; iexact H
    · iright
      isplitl []
      · ipureintro; exact h
      isplitl []
      · iexact HK
      iright
      isplitl []
      · ipureintro; rfl
      iexact Ha
  · simp only [intuitionisticallyIf, Bool.not_true]
    unfold writeUpd kvOpAu1 kvAu1
    iintro (%Hr | #H)
    · ileft; ileft; ipureintro; exact Hr
    icases H with (#H | #H | #H | ⟨%h, #HK, #Ha⟩)
    · ileft; iright; imodintro; ileft; iexact H
    · ileft; iright; imodintro; iright; ileft; iexact H
    · ileft; iright; imodintro; iright; iright; iexact H
    · iright
      isplitl []
      · ipureintro; exact h
      isplitl []
      · iexact HK
      ileft
      imodintro
      iexact Ha

end kvL

/-- Names the KV invariant cannot tell apart are of the same KV. -/
theorem kvSame_of_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') : kvSame γk γk' := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, -⟩ := h
  exact ⟨h1, h2, h3, h4, h7, h8⟩

section members
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The view's `Put` meets a member's auth-off spec over the mode** (after an update; through
`etcdPutSpecV_E`, `etcdPutSpecE_M`): at names of the same KV (`kvSame`), with the store's receipts bounded. -/
theorem etcdPutSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (cid mid : w64) (γk : KVNames) (hk : kvSame ρ.rd.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md o Φ Ψe, etcdPutSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdPutSpecM false T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  iintro H
  imod (etcdPutSpecV_E E ρ.rd cid mid γk hk hrb md o Φ Ψe) $$ H with H
  iapply (etcdPutSpecE_M T E ρ cid mid md o Φ Ψe) $$ H

/-- **The view's `Range` meets a member's spec in either auth mode, at a floor `F` of the member's store** (after an
update): at names of the same KV, with the store's receipts bounded; the auth index's lower bound `0`
(`authPubLbM_zero`), the reply's auth facts unused. (#102 item 9, 2026-12-22) The state read is of a log extending
`F`, so the reply's revision is at least `F`'s. -/
theorem etcdRangeSpecV_MF (on : Bool) (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) (γk : KVNames) (hk : kvSame γr.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ (F : mvcc.Log) md o Φ Ψe, srvApi.kvLogLb E.γs F ∗ etcdRangeSpecV (GF := GF) γk md o
        (fun m => iprop(⌜(F.length : Int) ≤ sint.Z m.hdr.revision + 1⌝ -∗ Φ m)) Ψe ⊢
      |==> etcdRangeSpecM on T E γr cid mid md o Φ Ψe := by
  intro F md o Φ Ψe
  unfold etcdRangeSpecV etcdRangeSpecM etcdRangeSpecMW
  iintro ⟨#HF, HΨc, #HΨo, %Q, #Hq, Hf, Hk⟩
  ihave %hq : ⌜Q = (fun _ => iprop(True)) ∨ o.base.serializable = false⌝ $$ [Hq]
  · iunfold rangeUpdKV at Hq
    icases Hq with (%h | ⟨%h, -⟩)
    · ipureintro; exact Or.inl h
    · ipureintro; exact Or.inr h
  imod (srvStart_free (GF := GF) E γr) with ⟨#Hc, -⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  imodintro
  iexists (W64 0), F, Q, 0
  isplitr
  · iexact Hc
  isplitr
  · iexact HF
  isplitr
  · iexact Hn
  isplitr
  · iunfold rangeUpdKV at Hq
    icases Hq with (%h | ⟨%h, #Ha⟩)
    · ileft; ipureintro; exact h
    · iright
      isplitr
      · ipureintro; exact h
      rw [kvReadAu_names γr.kv γk hk.1]; iexact Ha
  isplitl [HΨc]
  · iintro %h
    ihave #HΨc := HΨc $$ %h
    iintro !> %d -; iapply HΨc
  isplitr
  · iintro !> %d %h1 %h2 %h3 -; iapply HΨo $$ %d %h1 %h2 %h3
  isplitl [Hf]
  · isplit
    · iintro #Hr
      icases Hf with ⟨Hf, -⟩
      iapply Hf
      iapply (rangeErrReply_futureV E γr (W64 0) F o Q hq) $$ Hr
    · iintro #Hr
      icases Hf with ⟨-, Hf⟩
      iapply Hf
      iapply (rangeErrReply_compactedV E γr (W64 0) F o Q hq) $$ Hr
  iintro %m #Hm -
  ihave %hrev : ⌜(F.length : Int) ≤ sint.Z m.hdr.revision + 1⌝ $$ []
  · iunfold rangeReplyOk at Hm
    icases Hm with ⟨%l, -, -, %hl, -, -⟩
    obtain ⟨h2, h3, hr, -, -, -, -, -, hp⟩ := hl
    ipureintro
    have hw : sint.Z (W64 ((l.length : Int) - 1)) = (l.length : Int) - 1 := by word
    have hle := hp.length_le
    rw [hr, hw]; omega
  iapply Hk $$ [] %hrev
  iapply (rangeStOk_V γk o Q m)
  iapply (rangeAns_st hrb [srvV E γr cid mid] γk (srvV_same hk E cid mid) (W64 0) F o Q m)
  iunfold rangeAns
  iexists srvV E γr cid mid
  simp only [srvV]
  isplitr
  · ipureintro; exact List.mem_singleton_self _
  iexact Hm

/-- **The member of the store `E` keeps the floor `fl`** (persistent; #102 item 9): who shows `fl n`, while this
generation of the member runs, learns that its store has a log of at least `n` entries. Of `fun _ => False` it holds
of every member (`rangeFloorOk_none`). -/
def rangeFloorOk (E : apply.AEnv GF) (fl : Nat → IProp GF) : IProp GF :=
  iprop(□ ∀ n : Nat, fl n -∗ notCrashed ={⊤}=∗ notCrashed ∗
    ∃ F : mvcc.Log, ⌜n ≤ F.length⌝ ∗ srvApi.kvLogLb E.γs F)

instance rangeFloorOk_persistent (E : apply.AEnv GF) (fl : Nat → IProp GF) :
    Persistent (rangeFloorOk E fl) := by unfold rangeFloorOk; infer_instance

theorem rangeFloorOk_none (E : apply.AEnv GF) : ⊢ rangeFloorOk (GF := GF) E (fun _ => iprop(False)) := by
  unfold rangeFloorOk
  iintro !> %n Hf
  iexfalso; iexact Hf

/-- `etcdRangeSpecV_MF` with no floor. -/
theorem etcdRangeSpecV_M (on : Bool) (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) (γk : KVNames) (hk : kvSame γr.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md o Φ Ψe, etcdRangeSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdRangeSpecM on T E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  iintro H
  imod (srvStart_free (GF := GF) E γr) with ⟨-, #HF⟩
  iapply (etcdRangeSpecV_MF on T E γr cid mid γk hk hrb [] md o Φ Ψe)
  iframe HF
  iapply (etcdRangeSpecV_mono γk md o Φ _ Ψe) $$ [] H
  iintro %m H -; iexact H

/-- **The view's `DeleteRange` meets a member's spec in the mode `on`** (after an update): in either
mode (N1b-1: until then, with auth on, only for requests of the shape `auth.reqShape`); the reply's
grant unused. -/
theorem etcdDeleteSpecV_M (on : Bool) (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (cid mid : w64) (γk : KVNames) (hk : kvSame ρ.rd.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md o Φ Ψe, etcdDeleteSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdDeleteSpecM on T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdDeleteSpecV etcdDeleteSpecM etcdDeleteSpecMW
  iintro ⟨#HΨe, %Q, Hau, Hk⟩
  imod (srvStart_free (GF := GF) E ρ.rd) with ⟨-, #HF⟩
  ihave Hau : kvOpAu1 ρ.rd.kv (.deleteRange o) Q $$ [Hau]
  · rw [kvOpAu1_names ρ.rd.kv γk hk.1]; iexact Hau
  imod (kvOpAuM_of_au1 on T E ρ (auth.mdTokenOf md) (.deleteRange o) Q) $$ Hau with Hau
  imodintro
  isplitr
  · iexact HΨe
  iexists []
  isplitr
  · iexact HF
  iexists Q
  isplitl [Hau]
  · iexact Hau
  iintro %m Hm -
  iapply Hk
  iapply (delStOk_V o Q m)
  iapply (delAns_st hrb [srvV E ρ.rd cid mid] [] o Q m)
  iunfold delAns
  iexists srvV E ρ.rd cid mid
  simp only [srvV]
  isplitr
  · ipureintro; exact List.mem_singleton_self _
  iexact Hm

/-- **The view's `Txn` meets a member's auth-off spec over the mode** (after an update; through
`etcdTxnSpecV_E`, `etcdTxnSpecE_M`): its write and read names one (`ρ.rd = γr`, as an auth-off server's), of the
same KV. -/
theorem etcdTxnSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (cid mid : w64) (γk : KVNames) (hρ : ρ.rd = γr) (hk : kvSame γr.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md t Φ Ψe, etcdTxnSpecV (GF := GF) γk md t Φ Ψe ⊢
      |==> etcdTxnSpecM false T E ρ γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  subst hρ
  iintro H
  imod (etcdTxnSpecV_E E ρ.rd cid mid γk hk hrb md t Φ Ψe) $$ H with H
  iapply (etcdTxnSpecE_M T E ρ ρ.rd cid mid md t Φ Ψe) $$ H

/-- **The view's leased `Txn` meets a member's auth-off spec with the caller's error outcome** (after an update): as
`etcdTxnSpecV_E`, at names the KV invariant cannot tell apart (`kvCongr`, which keeps the lease mode the member's
leased arm reads). -/
theorem etcdTxnSpecVL_E (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) (γk : KVNames)
    (hk : kvCongr γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md t Φ Ψe, etcdTxnSpecVL (GF := GF) γk md t Φ Ψe ⊢
      |==> etcdTxnSpecE E γr γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  have hs : kvSame γr.kv γk := kvSame_of_kvCongr hk
  have hlm : γr.kv.lm = γk.lm := hk.2.2.2.2.2.2.2.2.1
  unfold etcdTxnSpecVL etcdTxnSpecE etcdTxnSpecEW
  cases txnRefusal t with
  | some e =>
    simp only
    iintro ⟨#HΨe, He⟩
    imodintro
    iframe HΨe He
  | none =>
  simp only
  iintro ⟨#HΨe, %Hpl, %Q, Hd, Hk⟩
  imod (srvStart_free (GF := GF) E γr) with ⟨#Hc, #HF⟩
  imodintro
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; exact Hpl.2.2
  iexists Q
  isplitl [Hd]
  · iunfold txnUpdKVL at Hd
    icases Hd with (%H | ⟨%H, #Ha⟩ | ⟨%H, Ha⟩)
    · ileft; ipureintro; exact H
    · iright; ileft
      isplitr
      · ipureintro; exact H
      rw [kvReadAu_names γr.kv γk hs.1]; iexact Ha
    · iright; iright
      isplitr
      · ipureintro
        refine ⟨H.1, H.2.imp_right (fun h => ?_), Hpl.1⟩
        have h2 := h.2
        unfold txnPlainL at h2
        exact ⟨hlm.trans h.1, h2.1, h2.2⟩
      rw [kvOpAu1_names γr.kv γk hs.1]; iexact Ha
  iexists (W64 0), []
  isplitr
  · iexact Hc
  isplitr
  · iexact HF
  isplit
  · iintro %m Hm Hr
    icases Hk with ⟨Hk, -⟩
    iapply Hk
    iapply (txnAns_stV hrb [srvV E γr cid mid] γk (srvV_same hs E cid mid) (W64 0) [] t Q m)
    iunfold txnAns
    iexists srvV E γr cid mid
    simp only [srvV]
    isplitr
    · ipureintro; exact List.mem_singleton_self _
    isplitl [Hm]
    · iexact Hm
    iexact Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

/-- **The view's leased `Txn` meets a member's auth-off spec over the mode** (#90 step 2 (c); through
`etcdTxnSpecVL_E`, `etcdTxnSpecE_M`): as `etcdTxnSpecV_M`, at names the KV invariant cannot tell apart (`kvCongr`).
The route by which `Serve_dist.kvNR.law`'s `Txn` entry is met. -/
theorem etcdTxnSpecVL_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (cid mid : w64) (γk : KVNames) (hρ : ρ.rd = γr) (hk : kvCongr γr.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md t Φ Ψe, etcdTxnSpecVL (GF := GF) γk md t Φ Ψe ⊢
      |==> etcdTxnSpecM false T E ρ γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  subst hρ
  iintro H
  imod (etcdTxnSpecVL_E E ρ.rd cid mid γk hk hrb md t Φ Ψe) $$ H with H
  iapply (etcdTxnSpecE_M T E ρ ρ.rd cid mid md t Φ Ψe) $$ H

/-- **The view's `Compact` meets a member's spec in the mode `on`**, which specifies `Compact` with
auth off only (`etcdCompactSpecMW`'s `⌜on = false⌝`): at names of the same KV. -/
theorem etcdCompactSpecV_M (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64)
    (γk : KVNames) (hk : kvSame ρ.rd.kv γk) (hon : on = false) :
    ∀ md o Φ Ψe, etcdCompactSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> GrpcSpec.md (etcdCompactSpecM on E ρ cid mid) md o Φ Ψe := by
  intro md o Φ Ψe
  subst hon
  iintro H
  imod (etcdCompactSpecV_plain E ρ.rd cid mid γk hk md o Φ Ψe) $$ H with H
  iapply (etcdCompactSpecM_false E ρ cid mid md o Φ Ψe) $$ H

end members

end client
end EtcdGrove
end Perennial
