/-
`(*etcdserverpb.AuthRoleRevokePermissionRequest).PbModelAppend(b, cached)` (#37 S4.3, by the S4.1 recipe): appends `authRoleRevokePermissionReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`authRoleRevokePermissionReqFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Role` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionRequest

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
abbrev AuthRoleRevokePermissionRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d2 d3 du : DFrac) (s2 s3 us : GoSlice) (c : AuthRoleRevokePermissionReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → authRoleRevokePermissionReqStrOk c →
  {{ authRoleRevokePermissionReqFields (GF := GF) l dq s2 s3 c ∗ s2 ↦*{d2} c.key ∗ s3 ↦*{d3} c.rangeEnd ∗
      l.[etcdserverpb.AuthRoleRevokePermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      authRoleRevokePermissionReqFields l dq s2 s3 c ∗ s2 ↦*{d2} c.key ∗ s3 ↦*{d3} c.rangeEnd ∗
      l.[etcdserverpb.AuthRoleRevokePermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ authRoleRevokePermissionReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- At any content (`specFail`): `nil` only if the strings are valid UTF-8. -/
abbrev AuthRoleRevokePermissionRequest.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq d2 d3 du : DFrac) (s2 s3 us : GoSlice) (c : AuthRoleRevokePermissionReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ authRoleRevokePermissionReqFields (GF := GF) l dq s2 s3 c ∗ s2 ↦*{d2} c.key ∗ s3 ↦*{d3} c.rangeEnd ∗
      l.[etcdserverpb.AuthRoleRevokePermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      authRoleRevokePermissionReqFields l dq s2 s3 c ∗ s2 ↦*{d2} c.key ∗ s3 ↦*{d3} c.rangeEnd ∗
      l.[etcdserverpb.AuthRoleRevokePermissionRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → authRoleRevokePermissionReqStrOk c⌝ }}

end spec

end EtcdGrove
end Perennial
