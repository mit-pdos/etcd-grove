/-
`(*client.ClientBatch).PbModelMergeFrom(src)` (#37 S5, pb37-h-cb): a frozen batch merged into one being built
(`cbMergeC`: a non-zero sender and a non-empty id copied, each message merged into a new one and appended, the
unknown fields appended). Lean-first.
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
abbrev raxos.proto.client.ClientBatch.PbModelMergeFrom.spec : Prop :=
  ∀ (l src : Loc) (c t : CbC),
  {{ cbDecSt (GF := GF) l c ∗ cbRoC src t }}
    (App (Val (l @!! go.GoType.PointerType raxos.proto.client.ClientBatch.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); cbDecSt l (cbMergeC c t) }}

end spec

end Perennial
