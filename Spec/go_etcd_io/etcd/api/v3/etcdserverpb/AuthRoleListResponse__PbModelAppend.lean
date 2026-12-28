/-
`(*etcdserverpb.AuthRoleListResponse).PbModelAppend(b, cached)` (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe): appends `authRoleListRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. Then each role's tag, length and bytes (`AppendString`). The result must fit an `int`
(`bs.length + authRoleListRespSize c < 2^48`), and the message must marshal (every role valid UTF-8: else the
method appends the first invalid one and returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponse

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
abbrev AuthRoleListResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq dr du : DFrac) (ph : Loc) (rs : GoSlice) (us : GoSlice) (c : AuthRoleListRespC) (b : GoSlice)
    (bs : List w8) (cached : Bool),
  l ≠ null → (∀ s ∈ c.roles, models_lab.pbcodec.utf8Valid s = true) →
  bs.length + authRoleListRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"Roles"] ↦{dq} rs ∗ rs ↦*{dr} c.roles ∗
      optHdr ph c.header ∗ (if cached then authRoleListRespSubFresh ph c else True) ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleListResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"Roles"] ↦{dq} rs ∗ rs ↦*{dr} c.roles ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ authRoleListRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, whatever the size caches hold** (K-a2's repair, `PbExactOk`): if `nil` comes back, the encoding was
appended and the strings are valid UTF-8. A sub-message's length prefix is compared with what follows it, so a stale or wrapped size is an error. -/
abbrev AuthRoleListResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq dr du : DFrac) (ph : Loc) (rs : GoSlice) (us : GoSlice) (c : AuthRoleListRespC) (b : GoSlice)
    (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"Roles"] ↦{dq} rs ∗ rs ↦*{dr} c.roles ∗
      optHdr ph c.header ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleListResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"Roles"] ↦{dq} rs ∗ rs ↦*{dr} c.roles ∗
      l.[etcdserverpb.AuthRoleListResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ authRoleListRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜∀ s ∈ c.roles, models_lab.pbcodec.utf8Valid s = true⌝) }}

end spec

end EtcdGrove
end Perennial
