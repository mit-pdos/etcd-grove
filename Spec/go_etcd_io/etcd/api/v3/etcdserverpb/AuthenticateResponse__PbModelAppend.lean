/-
`(*etcdserverpb.AuthenticateResponse).PbModelAppend(b, cached)` (#37 S4.3 batch D, by the S4.1 recipe): appends `authenticateRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + authenticateRespSize c < 2^48`), and the message must
marshal (its `Token` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-04): the same call at any content: the method returns `nil`
only if `token` is valid UTF-8 (the fields and the buffer come back, and `b`'s array: `sliceKeep`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponse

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
abbrev AuthenticateResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : AuthenticateRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.token = true → bs.length + authenticateRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦{dq} c.token ∗
      optHdr ph c.header ∗ (if cached then authenticateRespSubFresh ph c else True) ∗
      l.[etcdserverpb.AuthenticateResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦{dq} c.token ∗
      l.[etcdserverpb.AuthenticateResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ authenticateRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, whatever the size caches hold** (K-a2's repair, `PbExactOk`): if `nil` comes back, the encoding was
appended and the strings are valid UTF-8. A sub-message's length prefix is compared with what follows it, so a stale or wrapped size is an error. -/
abbrev AuthenticateResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : AuthenticateRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦{dq} c.token ∗
      optHdr ph c.header ∗
      l.[etcdserverpb.AuthenticateResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦{dq} c.token ∗
      l.[etcdserverpb.AuthenticateResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ authenticateRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜models_lab.pbcodec.utf8Valid c.token = true⌝) }}

/-- See the file header (`specFail`). -/
abbrev AuthenticateResponse.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : AuthenticateRespC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + authenticateRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦{dq} c.token ∗
      optHdr ph c.header ∗ (if cached then authenticateRespSubFresh ph c else True) ∗
      l.[etcdserverpb.AuthenticateResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦{dq} c.token ∗
      l.[etcdserverpb.AuthenticateResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → models_lab.pbcodec.utf8Valid c.token = true⌝ }}

end spec

end EtcdGrove
end Perennial
