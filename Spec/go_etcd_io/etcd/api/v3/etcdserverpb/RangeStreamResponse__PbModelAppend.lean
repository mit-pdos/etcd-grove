/-
`(*etcdserverpb.RangeStreamResponse).PbModelAppend(b, cached)` (#101 item 7, by the S4.1 recipe): appends `rangeStreamRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + rangeStreamRespSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeStreamResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev RangeStreamResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (pr : Loc) (us : GoSlice) (c : RangeStreamRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + rangeStreamRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦{dq} pr ∗
      optRangeResp pr c.resp ∗ (if cached then rangeStreamRespSubFresh pr c else True) ∗
      l.[etcdserverpb.RangeStreamResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeStreamResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦{dq} pr ∗
      l.[etcdserverpb.RangeStreamResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ rangeStreamRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **What `PbModelAppend` writes when it succeeds, at every size** (`PbExactSeqOk`'s append clause; the sub-messages'
witnesses, guarded by their sizes, as the size calls inside need them). -/
abbrev RangeStreamResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (pr : Loc) (us : GoSlice) (c : RangeStreamRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦{dq} pr ∗
      optRangeResp pr c.resp ∗ (if cached then rangeStreamRespSubFresh pr c else True) ∗
      l.[etcdserverpb.RangeStreamResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeStreamResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦{dq} pr ∗
      l.[etcdserverpb.RangeStreamResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ rangeStreamRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
