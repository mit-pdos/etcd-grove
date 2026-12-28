/-
`(*etcdserverpb.AuthUserChangePasswordRequest).PbModelAppend(b, cached)` (#37 S4.3 batch D, by the S4.1 recipe): appends `authUserChangePasswordReqEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`authUserChangePasswordReqFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Name`, `Password` and `HashedPassword` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordRequest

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
abbrev AuthUserChangePasswordRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : AuthUserChangePasswordReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → authUserChangePasswordReqStrOk c →
  {{ authUserChangePasswordReqFields (GF := GF) l dq c ∗
      l.[etcdserverpb.AuthUserChangePasswordRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserChangePasswordRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      authUserChangePasswordReqFields l dq c ∗
      l.[etcdserverpb.AuthUserChangePasswordRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ authUserChangePasswordReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- At any content (`specFail`): `nil` only if the strings are valid UTF-8. -/
abbrev AuthUserChangePasswordRequest.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : AuthUserChangePasswordReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ authUserChangePasswordReqFields (GF := GF) l dq c ∗
      l.[etcdserverpb.AuthUserChangePasswordRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserChangePasswordRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      authUserChangePasswordReqFields l dq c ∗
      l.[etcdserverpb.AuthUserChangePasswordRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → authUserChangePasswordReqStrOk c⌝ }}

end spec

end EtcdGrove
end Perennial
