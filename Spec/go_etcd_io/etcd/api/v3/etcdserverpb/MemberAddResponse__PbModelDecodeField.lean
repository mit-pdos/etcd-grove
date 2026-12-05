/-
`(*etcdserverpb.MemberAddResponse).PbModelDecodeField(b, num, typ, depth)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files with a singular `Member` (field 2) handled as its `Header` is (`optMember`, as `PutResponse`'s `optKv`), by the S4.1 recipe): `memberAddRespStep` (a
sub-message's bytes decoded into it, allocated empty if nil, by its `PbModelDecode` at `depth - 1`); at
`depth ≥ 2`, so that the sub-message's decode is not refused for depth. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddResponse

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
abbrev MemberAddResponse.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : MemberAddRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 2 ≤ uint.nat depth →
  {{ memberAddRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddResponse.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match memberAddRespStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', memberAddRespDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ memberAddRespDecSt l c' }}

end spec

end EtcdGrove
end Perennial
