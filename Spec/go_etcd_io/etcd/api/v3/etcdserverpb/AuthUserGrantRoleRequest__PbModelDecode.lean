/-
`(*etcdserverpb.AuthUserGrantRoleRequest).PbModelDecode(b, depth)` (#37 S4.3 batch D, by the S4.1 recipe): `b` decoded into a `AuthUserGrantRoleRequest` being
decoded (`authUserGrantRoleReqDecSt`), merging (`authUserGrantRoleReqDecodeInto`); `false` at depth 0 or where it errs. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleRequest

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
abbrev AuthUserGrantRoleRequest.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserGrantRoleReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ authUserGrantRoleReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGrantRoleRequest.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', authUserGrantRoleReqDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match authUserGrantRoleReqDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
