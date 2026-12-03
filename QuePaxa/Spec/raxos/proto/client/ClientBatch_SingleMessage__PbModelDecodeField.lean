/-
`(*client.ClientBatch_SingleMessage).PbModelDecodeField(b, num, typ, depth)` (#37 S5, pb37-h-cb): one record of
a message being decoded (`cbSingleStep`: its string, if valid UTF-8; any other record skipped and kept in the
unknown fields). Lean-first.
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
abbrev raxos.proto.client.ClientBatch_SingleMessage.PbModelDecodeField.spec : Prop :=
  ∀ (p : Loc) (s : CbSingleC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ cbSingleDecSt (GF := GF) p s ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (p @!! go.GoType.PointerType raxos.proto.client.ClientBatch_SingleMessage.ty @!! go!"PbModelDecodeField")) (Val #b))
      (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match cbSingleStep s (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ s', cbSingleDecSt p s'
      | some (s', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ cbSingleDecSt p s' }}

end spec

end Perennial
