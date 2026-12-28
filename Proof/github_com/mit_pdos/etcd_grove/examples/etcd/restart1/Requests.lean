/-
**What restart1's in-process calls take of their arguments** (restart S7.5, steps c and f,
2026-11-14; P1's local lemmas, `notes/restart-s7-probe.md`). Lean-first (no Rocq counterpart).

- `putRequestIs_alloc`, `rangeRequestIs_alloc`: a request the program allocates
  (`&pb.PutRequest{...}`, `&pb.RangeRequest{...}`) denotes its operation (`txn.putRequestIsU`, its nil
  `unknownFields` included, and what `proto.Marshal` needs, `putReqMarshalOk`: there are none, and it is small;
  `txn.rangeRequestIs`, and the frozen message, `EtcdPb.rangeReqRoC`, which its `String()` needs: it has no unknown
  fields): its fields made read-only, and the size cache in its invariant. (The
  server's requests otherwise arrive decoded by gRPC's model.)
- `bgCtx_facts`: the context `context.WithTimeout(context.Background(), _)` returns (a child of
  `Background()`, `ctxValueFrom`) carries the library's keys (`context.libCtxOk`) and no span
  (`trace.spanCtxOk`) and no trace (`traceutil.ctxTraceIs _ none`: `traceutil.ctxTraceIs_bgFrom`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.restart1.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.client.v3.ReqFrozen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqFrozen
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.context.LibKeys
public import Proof.context.LibKeysChain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_restart1

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- A put request of a key and a value below `2 ^ 32` bytes, without unknown fields, encodes below `reqSizeMax`. -/
theorem putReqSize_small (k val : GoString) (lease : w64) (pk iv il : Bool) (hs : k.length + val.length < 2 ^ 32) :
    EtcdPb.putReqSize ⟨k, val, lease, pk, iv, il, []⟩ < EtcdPb.reqSizeMax := by
  have hl : ∀ bs : List w8, bs.length < 2 ^ 32 → EtcdPb.lenSize bs ≤ 10 + bs.length := by
    intro bs hb
    unfold EtcdPb.lenSize
    split
    · omega
    · have := EtcdPb.varintSize_le_nine (n := bs.length) (by omega)
      omega
  have h1 := hl k (by omega)
  have h2 := hl val (by omega)
  have h3 : varintSize (uint.nat lease) ≤ 9 + 1 :=
    varintSize_le_of_lt128 9 _ (Nat.lt_of_lt_of_le (BitVec.isLt lease) (by decide))
  unfold EtcdPb.putReqSize EtcdPb.reqSizeMax
  simp only [List.length_nil]
  split <;> split <;> split <;> split <;> omega

/-- **An allocated `*pb.PutRequest` denotes its put** (see the file header), its key and value below `2 ^ 32` bytes. -/
theorem putRequestIs_alloc (r : Loc) (v : etcdserverpb.PutRequest) (k val : GoString)
    (hk : sint.Z v.Key'.len < 2 ^ 63 - 1) (hu : v.unknownFields' = slice.nil)
    (hs : k.length + val.length < 2 ^ 32) :
    (r ↦ v : IProp GF) ∗ v.Key' ↦*□ k ∗ v.Value' ↦*□ val ⊢
      |={⊤}=> txn.putRequestIsU r
        (txn.putOpOf k val v.Lease' v.PrevKv' v.IgnoreValue' v.IgnoreLease') ∗
        putReqMarshalOk r (txn.putOpOf k val v.Lease' v.PrevKv' v.IgnoreValue' v.IgnoreLease') := by
  iintro ⟨Hr, #Hk, #Hv⟩
  icases typedPointsto_not_null_dup r v _ $$ Hr with ⟨Hr, %Hnn⟩
  iStructNamed Hr
  ipersist unknownFields
  ihave #Huf := EtcdPb.pbUfRo_of_eq_nil etcdserverpb.PutRequest r _ hu $$ unknownFields
  ipersist Key
  ipersist Value
  ipersist Lease
  ipersist PrevKv
  ipersist IgnoreValue
  ipersist IgnoreLease
  imod pbCacheInv_alloc etcdserverpb.PutRequest r [] _ _ ⊤ $$ state sizeCache with ⟨%γ, #Hinv⟩
  imodintro
  isplitr
  rotate_left
  · unfold putReqMarshalOk
    iexists []
    isplitr
    · iexact Huf
    ipureintro; exact ⟨ufWire_nil _, putReqSize_small k val v.Lease' v.PrevKv' v.IgnoreValue' v.IgnoreLease' hs⟩
  iunfold txn.putRequestIsU
  isplitr
  · iunfold txn.putRequestIs
    isplitr; · ipureintro; exact Hnn
    iexists v.Key', v.Value', k, val, v.Lease', v.PrevKv', v.IgnoreValue', v.IgnoreLease'
    iframe #
    ipureintro; exact ⟨rfl, hk⟩
  iexists []
  iexact Huf

/-- **An allocated `*pb.RangeRequest` denotes its range** (see the file header). -/
theorem rangeRequestIs_alloc (r : Loc) (v : etcdserverpb.RangeRequest) (k e : GoString)
    (hk : sint.Z v.Key'.len < 2 ^ 63 - 1) (he : v.RangeEnd' = slice.nil ∨ e ≠ [])
    (hu : v.unknownFields' = slice.nil) :
    (r ↦ v : IProp GF) ∗ v.Key' ↦*□ k ∗ v.RangeEnd' ↦*□ e ⊢
      |={⊤}=> txn.rangeRequestIs r
        (txn.rangeOpOf k (txn.rangeEndOf v.RangeEnd' e) v.Revision' v.Limit' v.SortOrder'
          v.SortTarget' v.Serializable' v.KeysOnly' v.CountOnly' v.MinModRevision'
          v.MaxModRevision' v.MinCreateRevision' v.MaxCreateRevision') ∗
        ∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc := by
  iintro ⟨Hr, #Hk, #He⟩
  icases typedPointsto_not_null_dup r v _ $$ Hr with ⟨Hr, %Hnn⟩
  iStructNamed Hr
  ipersist Key
  ipersist RangeEnd
  ipersist Limit
  ipersist Revision
  ipersist SortOrder
  ipersist SortTarget
  ipersist Serializable
  ipersist KeysOnly
  ipersist CountOnly
  ipersist MinModRevision
  ipersist MaxModRevision
  ipersist MinCreateRevision
  ipersist MaxCreateRevision
  rw [hu]
  imod pbMsg_alloc_nil etcdserverpb.RangeRequest r _ _ ⊤ $$ [$state $sizeCache $unknownFields] with #Hm
  imodintro
  ihave #Hq : txn.rangeRequestIs r
        (txn.rangeOpOf k (txn.rangeEndOf v.RangeEnd' e) v.Revision' v.Limit' v.SortOrder'
          v.SortTarget' v.Serializable' v.KeysOnly' v.CountOnly' v.MinModRevision'
          v.MaxModRevision' v.MinCreateRevision' v.MaxCreateRevision') $$ []
  rotate_left
  · iframe Hq
    iapply rangeReqRoC_of_is
    iframe Hq Hm
  iunfold txn.rangeRequestIs
  isplitr; · ipureintro; exact Hnn
  iexists v.Key', v.RangeEnd', k, e, v.Revision', v.Limit', v.SortOrder', v.SortTarget',
    v.Serializable', v.KeysOnly', v.CountOnly', v.MinModRevision', v.MaxModRevision',
    v.MinCreateRevision', v.MaxCreateRevision'
  iframe #
  ipureintro; exact ⟨rfl, hk, he⟩

end laws

/-- `TraceKey{}` is no `*int` key. -/
theorem traceKeyVal_notIntPtr [GooseExts] [GoGlobalContext] : _root_.Perennial.context.notIntPtrKey traceutil.traceKeyVal := by
  intro ki h
  simp only [interface.mkOk, GoInterface.ok.injEq] at h
  subst h
  unfold go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
  simp

section ctx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **A child of `Background()` carries no trace** (`traceutil.ctxTraceIs _ none`; see the file
header): its `Value(TraceKey{})` is `Background()`'s, `nil`. -/
theorem traceutil.ctxTraceIs_bgFrom (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx ⊢
      traceutil.ctxTraceIs ctx none := by
  iintro ⟨#Hpkg, #Hf⟩
  ihave #Hv : _root_.Perennial.context.ctxValue ctx traceutil.traceKeyVal (· = interface.nil) $$ []
  · iunfold _root_.Perennial.context.ctxValueFrom at Hf
    iapply Hf
    · ipureintro; exact traceKeyVal_notIntPtr
    iapply _root_.Perennial.context.ctxValue_background
  iunfold traceutil.ctxTraceIs
  imodintro
  iintro %Φ HΦ
  wp_apply _root_.Perennial.context.ctxValue_Value ctx traceutil.traceKeyVal _ $$ [] as %w %Hw
  · iframe #
  iapply HΦ
  ipureintro; left; exact Hw

/-- **What a request context made from `Background()` carries** (see the file header). -/
theorem bgCtx_facts (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx ⊢
      context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗ traceutil.ctxTraceIs ctx none := by
  iintro ⟨#Hpkg, #Hf⟩
  isplitl []
  · iapply context.libCtxOk_bgFrom; iframe #
  isplitl []
  · iapply trace.spanCtxOk_of_spanCtxOkC
    iframe #
    iapply trace.spanCtxOkC_from _root_.Perennial.context.backgroundCtxVal ctx
    iframe #
    iunfold trace.spanCtxOkC
    iexists (· = interface.nil)
    isplitl []
    · imodintro; iintro %v %hv; ileft; ipureintro; exact hv
    iapply _root_.Perennial.context.ctxValue_background
  iapply traceutil.ctxTraceIs_bgFrom; iframe #

end ctx

end etcd_restart1
end EtcdGrove
end Perennial
