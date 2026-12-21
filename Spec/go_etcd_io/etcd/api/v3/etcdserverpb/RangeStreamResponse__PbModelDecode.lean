/-
`(*etcdserverpb.RangeStreamResponse).PbModelDecode(b, depth)` (#101 item 7, by the S4.1 recipe): `rangeStreamRespDecodeInto`, merging, at
`depth ≥ 3` (its `RangeResponse`'s own sub-messages decode at `depth - 2`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeStreamResponse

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
abbrev RangeStreamResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : RangeStreamRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  3 ≤ uint.nat depth →
  {{ rangeStreamRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeStreamResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', rangeStreamRespDecSt l c' ∗
      ⌜match rangeStreamRespDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
