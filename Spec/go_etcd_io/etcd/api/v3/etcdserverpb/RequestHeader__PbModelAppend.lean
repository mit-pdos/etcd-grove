/-
`(*etcdserverpb.RequestHeader).PbModelAppend(b, cached)` (#37 IRR step 1, `DowngradeRequest`'s with its enum a `uint64` and a `uint64` field 3): appends `reqHeaderEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`reqHeaderFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Username` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeader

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
abbrev RequestHeader.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : ReqHeaderC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → reqHeaderStrOk c →
  {{ reqHeaderFields (GF := GF) l dq c ∗
      l.[etcdserverpb.RequestHeader, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestHeader.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      reqHeaderFields l dq c ∗
      l.[etcdserverpb.RequestHeader, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ reqHeaderEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
