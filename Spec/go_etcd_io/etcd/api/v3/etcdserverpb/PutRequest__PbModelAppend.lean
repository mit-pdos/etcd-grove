/-
`(*etcdserverpb.PutRequest).PbModelAppend(b, cached)` (the protobuf model's append method,
`pbmodel_gen.go`; #37 S4.1): appends `putReqEnc c` to `b` and returns `nil` (a `PutRequest` has no
message field, so `cached` is not read), the result's array `b`'s when it fits (`sliceKeep`). Stated over
the six visible fields and the unknown fields at any fraction (`putReqFields`), so that it serves a
frozen message (`putReqRoC`, every fraction `□`) and an owned one (its struct split into its fields)
alike. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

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
abbrev PutRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq dk dv du : DFrac) (ks vs us : GoSlice) (c : PutReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ putReqFields (GF := GF) l dq ks vs c ∗ ks ↦*{dk} c.key ∗ vs ↦*{dv} c.value ∗
      l.[etcdserverpb.PutRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      putReqFields l dq ks vs c ∗ ks ↦*{dk} c.key ∗ vs ↦*{dv} c.value ∗
      l.[etcdserverpb.PutRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ putReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
