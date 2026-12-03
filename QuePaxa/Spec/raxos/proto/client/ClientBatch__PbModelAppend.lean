/-
`(*client.ClientBatch).PbModelAppend(b, cached)` (#37 S5, pb37-h-cb) on a frozen batch whose strings are valid
UTF-8, with `b`'s length and the size below `2^48`: `b` with the batch's encoding appended (`cbEnc`), and no
error (each message's length prefix is its `PbModelSize(cached)`, exact: cached only under the witness, as
`PbModelSize`'s); `b`'s array kept (`sliceKeep`). Lean-first.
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
abbrev raxos.proto.client.ClientBatch.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (c : CbC) (b : GoSlice) (bs : List w8) (cached fr : Bool), (cached = true → fr = true) →
  models_lab.pbcodec.utf8Valid c.id = true → (∀ s ∈ c.msgs, models_lab.pbcodec.utf8Valid s.str = true) →
  bs.length + cbSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ cbRoC (GF := GF) l c ∗
      (if fr then cbFresh l c else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.proto.client.ClientBatch.ty @!! go!"PbModelAppend")) (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil)); b' ↦* (bs ++ cbEnc c) ∗
      ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end Perennial
