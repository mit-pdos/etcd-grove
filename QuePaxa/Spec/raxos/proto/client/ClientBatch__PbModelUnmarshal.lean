/-
`(*client.ClientBatch).PbModelUnmarshal(b)` (#37 S5, pb37-h-cb): `proto.Unmarshal(b, m)` into a blank batch:
`cbDecodeC b` (an error where it is `none`); the decoded batch owned whole (`cbOwnC`). Lean-first.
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
abbrev raxos.proto.client.ClientBatch.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ typedPointsto (GF := GF) l (_root_.Perennial.zero_val raxos.proto.client.ClientBatch) (DFrac.own 1) ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raxos.proto.client.ClientBatch.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match cbDecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝
      | some c => ⌜err = GoInterface.nil⌝ ∗ cbOwnC l c }}

end spec

end Perennial
