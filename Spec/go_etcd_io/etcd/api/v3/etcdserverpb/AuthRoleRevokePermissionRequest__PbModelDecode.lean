/-
`(*etcdserverpb.AuthRoleRevokePermissionRequest).PbModelDecode(b, depth)` (#37 S4.3, by the S4.1 recipe): `b` decoded into a `AuthRoleRevokePermissionRequest` being
decoded (`authRoleRevokePermissionReqDecSt`), merging (`authRoleRevokePermissionReqDecodeInto`); `false` at depth 0 or where it errs. Lean-first.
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
abbrev AuthRoleRevokePermissionRequest.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleRevokePermissionReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ authRoleRevokePermissionReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionRequest.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', authRoleRevokePermissionReqDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match authRoleRevokePermissionReqDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
