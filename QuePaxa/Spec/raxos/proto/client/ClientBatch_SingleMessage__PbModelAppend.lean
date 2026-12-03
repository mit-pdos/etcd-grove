/-
`(*client.ClientBatch_SingleMessage).PbModelAppend(b, cached)` (#37 S5, pb37-h-cb) on a frozen message whose
string is valid UTF-8: `b` with the message's encoding appended (`cbSingleEnc`: the string, omitted when empty,
then the unknown fields), and no error; `b`'s array kept (`sliceKeep`). (A string that is not valid UTF-8: an
error, not claimed here.) Lean-first.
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
abbrev raxos.proto.client.ClientBatch_SingleMessage.PbModelAppend.spec : Prop :=
  ∀ (p : Loc) (s : CbSingleC) (b : GoSlice) (bs : List w8) (cached : Bool),
  models_lab.pbcodec.utf8Valid s.str = true →
  {{ cbSingleRoC (GF := GF) p s ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (p @!! go.GoType.PointerType raxos.proto.client.ClientBatch_SingleMessage.ty @!! go!"PbModelAppend")) (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil)); b' ↦* (bs ++ cbSingleEnc s) ∗
      ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end Perennial
