/-
`(*authpb.Role).PbModelDecodeField(b, num, typ, depth)` (#91 landing B2, by #37's S4.1 recipe): `authRoleStep` (`Name`'s
bytes copied; a new permission decoded from a `KeyPermission` record's by its `PbModelDecode` at `depth - 1`); at
`depth ≥ 2`, so that the sub-message's decode is not refused for depth. Lean-first.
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
abbrev Role.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 2 ≤ uint.nat depth →
  {{ authRoleDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType authpb.Role.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match authRoleStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', authRoleDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ authRoleDecSt l c' }}

end spec

end EtcdGrove
end Perennial
