/-
`(*etcdserverpb.PutResponse).PbModelAppend(b, cached)` (#37 S4.1): appends `putRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + putRespSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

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
abbrev PutResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph pk : Loc) (us : GoSlice) (c : PutRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + putRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.PutResponse, go!"Header"] ↦{dq} ph ∗ l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦{dq} pk ∗
      optHdr ph c.header ∗ optKv pk c.prevKv ∗ (if cached then putRespSubFresh ph pk c else True) ∗
      l.[etcdserverpb.PutResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.PutResponse, go!"Header"] ↦{dq} ph ∗ l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦{dq} pk ∗
      l.[etcdserverpb.PutResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ putRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
