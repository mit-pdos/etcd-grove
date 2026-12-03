/-
`(*client.ClientBatch_SingleMessage).PbModelMergeFrom(src)` (#37 S5, pb37-h-cb): a frozen message merged into
one being built (`cbSingleMergeC`: a non-empty string copied, the unknown fields appended). Lean-first.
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
abbrev raxos.proto.client.ClientBatch_SingleMessage.PbModelMergeFrom.spec : Prop :=
  ∀ (p q : Loc) (s t : CbSingleC),
  {{ cbSingleDecSt (GF := GF) p s ∗ cbSingleRoC q t }}
    (App (Val (p @!! go.GoType.PointerType raxos.proto.client.ClientBatch_SingleMessage.ty @!! go!"PbModelMergeFrom")) (Val #q))
  {{ RET #(); cbSingleDecSt p (cbSingleMergeC s t) }}

end spec

end Perennial
