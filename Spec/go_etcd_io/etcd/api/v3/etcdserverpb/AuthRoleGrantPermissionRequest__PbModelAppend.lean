/-
`(*etcdserverpb.AuthRoleGrantPermissionRequest).PbModelAppend(b, cached)` (#37 S4.3 batch H, by the S4.1 recipe): appends `authRoleGrantPermissionReqEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + authRoleGrantPermissionReqSize c < 2^48`), and the message must
marshal (its string valid UTF-8, `authRoleGrantPermissionReqStrOk`: else the method appends the first invalid one and
returns an error, `ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if its strings are valid UTF-8 (`authRoleGrantPermissionReqStrOk`; the fields and the buffer come back, and
`b`'s array: `sliceKeep`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequest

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
abbrev AuthRoleGrantPermissionRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (po : Loc) (us : GoSlice) (c : AuthRoleGrantPermissionReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → authRoleGrantPermissionReqStrOk c → bs.length + authRoleGrantPermissionReqSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦{dq} c.name ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦{dq} po ∗
      optGrPerm po c.perm ∗ (if cached then authRoleGrantPermissionReqSubFresh po c else True) ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦{dq} c.name ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦{dq} po ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ authRoleGrantPermissionReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev AuthRoleGrantPermissionRequest.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (po : Loc) (us : GoSlice) (c : AuthRoleGrantPermissionReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + authRoleGrantPermissionReqSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦{dq} c.name ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦{dq} po ∗
      optGrPerm po c.perm ∗ (if cached then authRoleGrantPermissionReqSubFresh po c else True) ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦{dq} c.name ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦{dq} po ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → authRoleGrantPermissionReqStrOk c⌝ }}

/-- **At every size, whatever the size caches hold** (K-a2's repair, `PbExactOk`): if `nil` comes back, the encoding was
appended and the strings are valid UTF-8. A sub-message's length prefix is compared with what follows it, so a stale or
wrapped size is an error. -/
abbrev AuthRoleGrantPermissionRequest.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (po : Loc) (us : GoSlice) (c : AuthRoleGrantPermissionReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦{dq} c.name ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦{dq} po ∗
      optGrPerm po c.perm ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦{dq} c.name ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦{dq} po ∗
      l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ authRoleGrantPermissionReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜authRoleGrantPermissionReqStrOk c⌝) }}

end spec

end EtcdGrove
end Perennial
