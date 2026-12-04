/-
`(*etcdserverpb.DowngradeResponse).PbModelAppend(b, cached)` (#37 S4.3 batch D, by the S4.1 recipe): appends `downgradeRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + downgradeRespSize c < 2^48`), and the message must
marshal (its `Version` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponse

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
abbrev DowngradeResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : DowngradeRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.version = true → bs.length + downgradeRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.DowngradeResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.DowngradeResponse, go!"Version"] ↦{dq} c.version ∗
      optHdr ph c.header ∗ (if cached then downgradeRespSubFresh ph c else True) ∗
      l.[etcdserverpb.DowngradeResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.DowngradeResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.DowngradeResponse, go!"Version"] ↦{dq} c.version ∗
      l.[etcdserverpb.DowngradeResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ downgradeRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
