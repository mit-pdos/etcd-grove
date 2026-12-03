/-
`(*client.ClientBatch).PbModelClone()` (#37 S5, pb37-h-cb): `proto.Clone` of a frozen batch: a new batch
holding exactly the same content, owned whole (`cbOwnC`). Lean-first.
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
abbrev raxos.proto.client.ClientBatch.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : CbC),
  {{ cbRoC (GF := GF) l c }}
    (App (Val (l @!! go.GoType.PointerType raxos.proto.client.ClientBatch.ty @!! go!"PbModelClone")) (Val #()))
  {{ (l' : Loc), RET #(interface.mkOk (go.GoType.PointerType raxos.proto.client.ClientBatch.ty) #l'); cbOwnC l' c }}

end spec

end Perennial
