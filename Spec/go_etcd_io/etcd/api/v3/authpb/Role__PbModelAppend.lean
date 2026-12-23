/-
`(*authpb.Role).PbModelAppend(b, cached)` (#91 landing B2, by #37's S4.1 recipe): appends `authRoleEnc c` and returns `nil`:
`Name` if not empty, then each permission's tag, its size (its `PbModelSize(cached)`, under its witness when
cached) and its encoding, whose length is that size (so the size check passes), then the unknown fields. Over
the visible fields and slices at any fraction and frozen permissions. The result must fit an `int`
(`bs.length + authRoleSize c < 2 ^ 48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbRole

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
abbrev Role.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq dn ds du : DFrac) (nm ss us : GoSlice) (ps : List Loc) (c : AuthRoleC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + authRoleSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[authpb.Role, go!"Name"] ↦{dq} nm ∗ nm ↦*{dn} c.name ∗
      l.[authpb.Role, go!"KeyPermission"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.perm, permRoC p k) ∗
      (if cached then authRoleSubFresh ps c else True) ∗
      l.[authpb.Role, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType authpb.Role.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[authpb.Role, go!"Name"] ↦{dq} nm ∗ nm ↦*{dn} c.name ∗
      l.[authpb.Role, go!"KeyPermission"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[authpb.Role, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ authRoleEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
