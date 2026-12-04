/-
`(*mvccpb.Event).PbModelDecode(b, depth)` (#37 S4.3 batch G): `eventDecodeInto`, merging, at
`depth ≥ 2`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent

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
abbrev mvccpb.Event.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : EventC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  2 ≤ uint.nat depth →
  {{ eventDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', eventDecSt l c' ∗
      ⌜match eventDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
