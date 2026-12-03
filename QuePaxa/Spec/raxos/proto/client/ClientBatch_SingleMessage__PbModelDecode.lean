/-
`(*client.ClientBatch_SingleMessage).PbModelDecode(b, depth)` (#37 S5, pb37-h-cb): `b` decoded into a message
holding `s` (`cbSingleDecodeInto`); `false` where it errs or at depth 0. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.proto.client.PbClientBatch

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
abbrev raxos.proto.client.ClientBatch_SingleMessage.PbModelDecode.spec : Prop :=
  ∀ (p : Loc) (s : CbSingleC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ cbSingleDecSt (GF := GF) p s ∗ b ↦*{dq} bs }}
    (App (App (Val (p @!! go.GoType.PointerType raxos.proto.client.ClientBatch_SingleMessage.ty @!! go!"PbModelDecode")) (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ s', cbSingleDecSt p s' ∗
      ⌜if depth = W64 0 then ok = false
        else match cbSingleDecodeInto s bs with
          | none => ok = false
          | some s'' => ok = true ∧ s' = s''⌝ }}

end spec

end Perennial
