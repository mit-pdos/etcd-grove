/-
`(*authpb.Role).PbModelDecode(b, depth)` (#91 landing B2, by #37's S4.1 recipe): `authRoleDecodeInto`, merging, at
`depth ≥ 2`. Lean-first.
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
abbrev Role.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  2 ≤ uint.nat depth →
  {{ authRoleDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType authpb.Role.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', authRoleDecSt l c' ∗
      ⌜match authRoleDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
