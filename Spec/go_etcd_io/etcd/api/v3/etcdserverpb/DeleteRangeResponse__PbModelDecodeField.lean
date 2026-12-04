/-
`(*etcdserverpb.DeleteRangeResponse).PbModelDecodeField(b, num, typ, depth)` (#37 S4.3): one record's value decoded into a
`DeleteRangeResponse` being decoded, at a non-zero depth (`delRangeRespStepD (depth - 1)`: a sub-message's bytes decoded into it,
allocated empty if nil, by its `PbModelDecode` at `depth - 1`, which fails at 0). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse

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
abbrev DeleteRangeResponse.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : DelRangeRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 1 ≤ uint.nat depth →
  {{ delRangeRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match delRangeRespStepD (uint.nat depth - 1) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', delRangeRespDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ delRangeRespDecSt l c' }}

end spec

end EtcdGrove
end Perennial
