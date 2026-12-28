/- Lean-first (no Rocq counterpart).

# The client's calls that no server answers "no space" (#89, the quota workload)

`isKvNS kv γ`: a `*kv` whose endpoints registered `Range`, `DeleteRange` and `Compact` as never answered with the
no-space text (`neverNoSpace`), each method never refusing. Its `Get`, `Delete` and `Compact` return no error of that
text (`notNoSpaceErr`): `kv.Get.specNS`, `kv.Delete.specNS`, `kv.Compact.specNS`, the calls' specs with that clause.
`ErrNoSpace` is no such error (`notNoSpaceErr_ne`). A put, a transaction with a put and a `LeaseGrant` may be answered
so (`capped.go`, `quota.go`): nothing here speaks of them.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.NoSpaceSpec
public import Proof.go_etcd_io.etcd.client.v3.KVMembers
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The error `err` is not "no space"** (persistent): it has a description other than `ErrNoSpace`'s. -/
def notNoSpaceErr (err : GoInterface) : IProp GF :=
  iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ ⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝)

instance notNoSpaceErr_persistent (err : GoInterface) : Persistent (notNoSpaceErr (GF := GF) err) := by
  unfold notNoSpaceErr; infer_instance

/-- **A `*kv` of etcd's KV `γ` whose endpoints never answer a read, a delete or a compaction "no space"**
(persistent; the file header). -/
def isKvNS (api : Loc) (γ : KVNames) : IProp GF :=
  iprop(∃ addrs : List GoString, kvObjAt api addrs ∗
    isGrpcRpcsMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) addrs go!"/etcdserverpb.KV/Range"
      (neverNoSpace (etcdRangeSpecV γ)) ∗
    isGrpcRpcsMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) addrs
      go!"/etcdserverpb.KV/DeleteRange" (neverNoSpace (etcdDeleteSpecV γ)) ∗
    isGrpcRpcsMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse) addrs
      go!"/etcdserverpb.KV/Compact" (neverNoSpace (etcdCompactSpecV γ)) ∗
    kvWriteNR addrs ∗ isGrpcRpcsNR addrs go!"/etcdserverpb.KV/Compact")

instance isKvNS_persistent (api : Loc) (γ : KVNames) : Persistent (isKvNS (GF := GF) api γ) := by
  unfold isKvNS; infer_instance

theorem noSpaceDesc_mem_handlerDescs : go_etcd_io.etcd.cache.v3.noSpaceDesc ∈ handlerDescs := by
  unfold handlerDescs; simp

/-- An error of a method that never refuses, with the error outcome "not the no-space text". -/
theorem notNoSpaceErr_of_ifc (method : GoString) (addrs : List GoString) (err : GoInterface)
    (hm : kvMethod method) (hc : clientErr err) :
    noRefusalFor (GF := GF) method addrs ⊢
      (ifcErrOutA method addrs (fun d => iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝)) err ∨
        go_etcd_io.etcd.cache.v3.ctxErrIs err) -∗ notNoSpaceErr err := by
  iintro #Hnr (H | #H)
  · ihave H := ifcErrOutA_out $$ H
    iunfold ifcErrOut at H
    icases H with ⟨%d, #Hd, H⟩
    unfold notNoSpaceErr
    iexists d
    iframe Hd
    by_cases hd : d ∈ handlerDescs
    · iapply H $$ %hm Hnr %hd
    · ipureintro
      intro h
      exact hd (h ▸ noSpaceDesc_mem_handlerDescs)
  · ihave ⟨%m, #Hm, %h⟩ := ctxErrIs_descOut err hc $$ H
    unfold notNoSpaceErr
    iexists m
    iframe Hm
    ipureintro
    intro h'
    exact h (h' ▸ noSpaceDesc_mem_handlerDescs)

/-- `ErrNoSpace` is not such an error. -/
theorem notNoSpaceErr_ne [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions] (err : GoInterface) :
    (∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
      globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrNoSpace ↦□
        interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗
      ⌜x.desc' = go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ : IProp GF) ⊢
      (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrNoSpace ↦□ err : IProp GF) -∗ notNoSpaceErr err -∗ False := by
  iintro #Hx #He #Hn
  iunfold notNoSpaceErr at Hn
  icases Hn with ⟨%d, #Hd, %hd⟩
  ihave %h := go_etcd_io.etcd.cache.v3.descIs_of_etcdErrorVar
    go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrNoSpace go_etcd_io.etcd.cache.v3.noSpaceDesc d err $$ Hx He Hd
  exact absurd h hd

/-! ### The requests' preconditions at every attempt -/

theorem rangePre_NS (conn : Loc) (om : GrpcMd) (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    rangeUpdK γ o Q ⊢ attemptPre (Req := pbRangeRequestU) (Rep := pbRangeResponse) conn om
      (neverNoSpace (etcdRangeSpecV γ)) o (rangeStOk γ o Q)
      (fun d => iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝)) := by
  iintro Hu
  unfold attemptPre neverNoSpace etcdRangeSpecV
  iintro %md -
  isplitr
  · iintro -; imodintro; iintro %_ %h; ipureintro; exact h
  isplitr
  · imodintro; iintro %_ - - - %h; ipureintro; exact h
  iexists Q
  isplitl [Hu]
  · iapply (rangeUpdK_V γ o Q) $$ Hu
  isplitr
  · isplit
    · iintro - %h; ipureintro; exact h
    · iintro - %h; ipureintro; exact h
  iintro %m Hm
  iapply (rangeStOkV_K γ o Q m) $$ Hm

theorem delPre_NS (conn : Loc) (om : GrpcMd) (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    kvOpAu1 γ (.deleteRange o) Q ⊢
      attemptPre (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) conn om
        (neverNoSpace (etcdDeleteSpecV γ)) o (delStOk o Q)
        (fun d => iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝)) := by
  iintro Hau
  unfold attemptPre neverNoSpace etcdDeleteSpecV
  iintro %md -
  isplitr
  · imodintro; iintro %_ %h; ipureintro; exact h
  iexists Q
  isplitl [Hau]
  · iexact Hau
  iintro %m Hm
  iapply (delStOkV_K o Q m) $$ Hm

/-! ### The calls' specs -/

/-- **`kv.Get.spec` at a `*kv` never answered "no space"** (`isKvNS`): the same, for a valid sort option, and an error
is not "no space". -/
abbrev kv.Get.specNS : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (R : IProp GF) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvNS kv γ ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAtRes opts_sl opts R ∗ R ∗
      sortNamesIf (opGetModel key opts).base.sortSet ∗
      ⌜¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1 ∧ sortValid (opGetModel key opts) = true⌝ ∗
      □ (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜(rangeWireOf (opGetModel key opts)).base.serializable = false⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>)) ∗
      ⌜opSizeOk (opGetModel key opts)⌝) }}
    (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (R ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : RangeRespM) (σ : KVState), rangeRespMsg resp m ∗
          (if (rangeWireOf (opGetModel key opts)).base.serializable then iprop(kvPast γ σ) else iprop(□ Q σ)) ∗
          ⌜sint.Z (rangeWireOf (opGetModel key opts)).base.rev ≤ (σ.rev : Int) ∧
            txn.srvRangeOk (rangeWireOf (opGetModel key opts)) (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs m.kvs m.more ∧
            m.count = txn.srvCount (rangeWireOf (opGetModel key opts)) (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs true ∧
            m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝) ∨
        (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗ notNoSpaceErr err))) }}

/-- **`kv.Delete.spec` at a `*kv` never answered "no space"** (`isKvNS`, whose client sends a write once): the same,
and an error is not "no space". -/
abbrev kv.Delete.specNS : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvNS kv γ ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAt opts_sl opts ∗
      ⌜¬ opDeletePanics key opts ∧ (opDeleteModel key opts).t = W64 3⌝ ∗
      (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key opts))) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∗
      ⌜opSizeOk (opDeleteModel key opts)⌝) }}
    (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Delete")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : DelRespM) (σ : KVState), delRespMsgK resp m ∗ Q σ ∗
        ⌜m.deleted = W64 ((rangeIn σ.kvs (deleteWireOf (opDeleteModel key opts))).length : Int) ∧
          m.prevs = (if (deleteWireOf (opDeleteModel key opts)).base.prevKV then rangeIn σ.kvs (deleteWireOf (opDeleteModel key opts)) else []) ∧
          m.hdr.revision = W64 ((kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key opts))) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
          kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key opts))) σ)⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗ notNoSpaceErr err)) }}

/-- **`kv.Compact.spec` at a `*kv` never answered "no space"** (`isKvNS`): the same, and an error is not "no space". -/
abbrev kv.Compact.specNS : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (rev : w64),
  1 ≤ sint.Z rev →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvNS kv γ ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ kvRevLbZ γ (sint.Z rev + γ.cret)) }}
    (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Compact")) (Val #(GoInterface.ok ctx))) (Val #rev)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ m : CompactRespM, compactRespMsg resp m) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗ notNoSpaceErr err)) }}

end defs

end client
end EtcdGrove
end Perennial
