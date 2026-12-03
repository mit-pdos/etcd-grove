/-
`(*client.ClientBatch).PbModelDecode(b, depth)` (#37 S5, pb37-h-cb): `b` decoded into a batch holding `c`
(`cbDecodeInto`), at `depth ≥ 2`; `false` where it errs. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.proto.client.PbClientBatch
public import Net.Proof.models_lab.pbcodec.SliceKeep

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Perennial.raxos.msg Perennial.EtcdGrove

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

/-- See the file header. -/
abbrev raxos.proto.client.ClientBatch.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : CbC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  2 ≤ uint.nat depth →
  {{ cbDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.proto.client.ClientBatch.ty @!! go!"PbModelDecode")) (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', cbDecSt l c' ∗
      ⌜match cbDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end Perennial
