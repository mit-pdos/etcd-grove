/-
kvraft's contract-mode node (`nodecontract.go`, #64 M5), the vocabulary of the `ContractNode` specs,
over `NodeDefs.lean`'s:

* `startLawC` (persistent), `startLaw` for `startContract`: it turns the start resource `R` into a new
  incarnation, in contract mode, with the same post as `start`'s (the replica, its raft node, `rep`,
  the stopper `stp`): an incarnation either function starts is one `nodeLockInv` holds.
* `isNodeSC F rep stp nd γ N id` (persistent): `isNodeS`, whose restart's laws hold `startLawC` beside
  `startLaw` at the same `R`. `ContractNode.restart` uses `stopLaw` and `startLawC`; `startLaw` stays
  so that `isNodeSC` gives `isNodeS` (`isNodeSC_isNodeS`), which the `Node` methods a `ContractNode`
  delegates to (`servePeer`, `handle`) take.
* `isContractNode F rep stp c γ N id` (persistent): the contract node `c`, its field `n` (read-only) a
  node `isNodeSC`.

These are new predicates beside `isNodeS`, not a change to it: `Node.restart`'s spec ties `isNodeS` to
`start` (its `startLaw`), so the contract node's restart needs the law of `startContract` as well.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.NodeDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- `startContract` turns `R` into a new incarnation and its stopper (see the file header). -/
def startLawC (F : KvFacts GF) (AP : w64 → GoString → IProp GF) (rep : Loc → w64 → IProp GF)
    (stp : NodeStopper GF)
    (cfg : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.NodeConfig) (M : GMap w64 GoString) (R : IProp GF) (γ : Cluster) (N : Namespace) :
    IProp GF :=
  iprop(□ ∀ (sts : Loc) (f : GoFunc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗ cfg.Addrs' ↦$□ M ∗ R ∗ isStats sts ∗
        ptCtor F γ N cfg.ID' AP f }}
      (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.startContract)) (Val #cfg)) (Val #sts)) (Val #f))
    {{ (r : Loc) (tv : GoInterface), RET (PairV #r #tv); ∃ n : NodeH,
        r.[github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Replica, go!"node"] ↦□ interface.mkOk (go.GoType.PointerType node.ty) #n.loc ∗
        □ rep r cfg.ID' ∗ isNode n γ N cfg.ID' ∗ stp cfg M r tv }})

instance startLawC_persistent F AP rep stp cfg M R γ N :
    Persistent (startLawC (GF := GF) F AP rep stp cfg M R γ N) := by
  unfold startLawC; infer_instance

/-- The node `nd`, with both start laws (see the file header). -/
def isNodeSC (F : KvFacts GF) (rep : Loc → w64 → IProp GF) (stp : NodeStopper GF) (nd : Loc)
    (γ : Cluster) (N : Namespace) (id : w64) : IProp GF :=
  iprop(∃ (cfg : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.NodeConfig) (M : GMap w64 GoString)
      (sp : Loc) (f : GoFunc),
    nd.[github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Node, go!"cfg"] ↦□ cfg ∗ ⌜cfg.ID' = id⌝ ∗
    cfg.Addrs' ↦$□ M ∗
    nd.[github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Node, go!"stats"] ↦□ sp ∗ isStats sp ∗
    nd.[github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Node, go!"newT"] ↦□ f ∗
    stepLaw F γ N id ∗ ⌜Cluster.trace γ = none⌝ ∗
    (∃ (AP : w64 → GoString → IProp GF) (R : IProp GF), ptCtor F γ N id AP f ∗
      stopLaw stp cfg M R ∗ startLaw F AP rep stp cfg M R γ N ∗ startLawC F AP rep stp cfg M R γ N) ∗
    sync.isMutex (nd.[github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Node, go!"mu"])
      (nodeLockInv rep stp nd cfg M γ N id))

instance isNodeSC_persistent F rep stp nd γ N id :
    Persistent (isNodeSC (GF := GF) F rep stp nd γ N id) := by
  unfold isNodeSC; infer_instance

/-- `isNodeSC` is `isNodeS` with one more law. -/
theorem isNodeSC_isNodeS (F : KvFacts GF) (rep : Loc → w64 → IProp GF) (stp : NodeStopper GF) (nd : Loc)
    (γ : Cluster) (N : Namespace) (id : w64) :
    isNodeSC F rep stp nd γ N id ⊢ isNodeS F rep stp nd γ N id := by
  iintro Hnd
  iunfold isNodeSC at Hnd
  icases Hnd with ⟨%cfg, %M, %sp, %f, #Hcfg, %Hid, #HM, #Hst, #Hstats, #HnewT, #Hstep, %Htr,
    ⟨%AP, %R, #Hctor, #Hstop, #Hstart, -⟩, #Hmu⟩
  iunfold isNodeS
  iexists cfg, M, sp, f
  iframe Hcfg HM Hst Hstats HnewT Hstep Hmu
  isplitr
  · ipureintro; exact Hid
  isplitr
  · ipureintro; exact Htr
  iexists AP, R
  iframe Hctor Hstop Hstart

/-- The contract node `c` (see the file header). -/
def isContractNode (F : KvFacts GF) (rep : Loc → w64 → IProp GF) (stp : NodeStopper GF) (c : Loc)
    (γ : Cluster) (N : Namespace) (id : w64) : IProp GF :=
  iprop(∃ (nd : Loc),
    c.[github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ContractNode, go!"n"] ↦□ nd ∗
    isNodeSC F rep stp nd γ N id)

instance isContractNode_persistent F rep stp c γ N id :
    Persistent (isContractNode (GF := GF) F rep stp c γ N id) := by
  unfold isContractNode; infer_instance

end defs

end kvraft
end EtcdGrove
end Perennial
