/-
`(*raxos.replica.src.DecideResponse_ClientBatch).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`DecideResponse_ClientBatch{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev QpxDecideResponse_ClientBatch.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpDrBatchC),
  {{ (⌜l = null⌝ ∨ qpDrBatchRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch.ty) #l'⌝ ∗
        qpDrBatchOwnC l' c }}

end spec

end EtcdGrove
end Perennial
