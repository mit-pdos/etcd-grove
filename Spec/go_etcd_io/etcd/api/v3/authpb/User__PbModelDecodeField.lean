/-
`(*authpb.User).PbModelDecodeField(b, num, typ, depth)` (#91 landing B2, 2026-12-23): `authUserStep` (a
sub-message's bytes decoded into it, allocated empty if nil, by its `PbModelDecode` at `depth - 1`); at
`depth ≥ 2`, so that the sub-message's decode is not refused for depth. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUser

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
abbrev User.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 2 ≤ uint.nat depth →
  {{ authUserDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType authpb.User.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match authUserStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', authUserDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ authUserDecSt l c' }}

end spec

end EtcdGrove
end Perennial
