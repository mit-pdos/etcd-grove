/-
`(*client.ClientBatch).PbModelIsInit()` (#37 S5, pb37-h-cb): `true` (`ClientBatch` has no required field, nor
do its messages). Lean-first.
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
abbrev raxos.proto.client.ClientBatch.PbModelIsInit.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType raxos.proto.client.ClientBatch.ty @!! go!"PbModelIsInit")) (Val #()))
  {{ RET #true; True }}

end spec

end Perennial
