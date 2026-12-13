/- Lean-first (no Rocq counterpart).

**The owner-held restart's handoff** (member-start lead 24b, 2026-12-13; #92 7666370735, 7666274921): what the start
of raft's node at a seam (`NodeStartSpecRK γr id sdK Pr Qo`, proved by `seamStart_holds`,
`CodeRRestartSeamLinked.lean`) needs of the seam's raft input `Pr`, as one law (`seamStart.law`): the store hands
raft's durability over, allocated at the store's own history (`rnRestartAllocKT.law`, `InvWalCrashTail.lean`), before
`RestartNode` reads it there. Its producer at X04's seam is the store's (codex-1's `seamHandoff`).

Defs tier: definitions only. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-R, I-W, I-S; member-start lead 24b, ledger 2026-12-13) **The received-snapshot row of `isRaftNode`** at the
WAL hook `sdK` (#92 7666584121): a snapshot saved in the member's directory is, for one credit under an NC update at
`⊤`, durable at the hook. -/
def seamRecvRow (γr : SrvRaft) (id : w64) (sdK : w64 → IProp GF) : IProp GF :=
  iprop(□ (∀ j : w64, □ (∀ γd : GName, ⌜γr.snapLoc id = some γd⌝ -∗ snapSaved γd j) -∗
    £ 1 -∗ |NC={⊤}=> □ sdK j))

instance seamRecvRow_persistent (γr : SrvRaft) (id : w64) (sdK : w64 → IProp GF) :
    Persistent (seamRecvRow γr id sdK) := by
  unfold seamRecvRow; infer_instance

/-- (I-S; member-start lead 24b) **The seam's raft input carries the received-snapshot row** beside its base `PrB`
(the store's handoff input), as a separate persistent input (codex-1, #92 7666660707: `seamPr = seamBasePr ∗
seamRecv` at integration). -/
abbrev seamRecv.law (γr : SrvRaft) (id : w64) (sdK : w64 → IProp GF)
    (Pr PrB : WalH GF → StorContents → RaftState → IProp GF) : Prop :=
  ∀ (hw : WalH GF) (σ : StorContents) (S : RaftState),
    Pr hw σ S ⊢ PrB hw σ S ∗ seamRecvRow γr id sdK

/-- (I-R, I-W; member-start lead 24b, ledger 2026-12-13) **The seam's handoff of raft's durability**: from the seam's
base raft input `PrB hw σ S` (the store's open, pre-raft arm) and the restart's facts (the records' view at the
handed log `l₀`, the stored state holding `S`, the backend's log `A₀` within `S`'s commit), while the generation is
not crashed, the store allocates raft's crash-aware durability at the arm `x` raft's vacancy is armed at, with the WAL
hook `sdK` (`rnBootWal`'s owner-held restart row), and gives the facts of `S` that `RestartNode`'s caller takes
before the call (`cmtBefore`, the replay seed's, as `raftState_cmtBefore` and `replaySeed_facts` give them at
`raftState S`, which the durability now holds) and the seam's extra output `Qo` at the node's names once they carry
`νk`. The statement of codex-1's `X04.seamHandoff` (#92 7666660707), generic in the seam, `Qo` one-shot. -/
abbrev seamStart.law (γr : SrvRaft) (id : w64) (sdK : w64 → IProp GF)
    (PrB : WalH GF → StorContents → RaftState → IProp GF) (Qo : RNNames GF → IProp GF) : Prop :=
  ∀ (hw : WalH GF) (σ : StorContents) (S : RaftState) (l₀ : List LogEntry) (A₀ : List EntryModel),
    ViewOkB ⟨S, σ.hs, none, l₀⟩ σ → StorageHoldsHF S σ → A₀.length ≤ uint.nat S.commit →
    letI := srvStor (GF := GF) γr;
    ⊢ PrB hw σ S -∗ notCrashed -∗ isCluster γr.cl srvClusterN -∗ walSnapCert γr.cl σ -∗
      isCommittedLogLb γr.cl l₀ -∗ isCommittedLogLb γr.cl (A₀.map EntryModel.toLE) ={⊤}=∗
      notCrashed ∗ ∃ (x : CrashNames) (νk : WalNamesK GF), ⌜νk.x = x ∧ νk.sd = sdK ∧ νk.ν.h = hw⌝ ∗
        nodeVacantA γr.cl id x ∗ rnDurInvK γr id νk hw ∗ □ νk.bc ∗
        rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗ token νk.ν.app ∗ walCommitLb νk.ν l₀ ∗
        cmtBefore γr.cl id S.term (A₀.map EntryModel.toLE) ∗
        ⌜(σ.ents.map EntryModel.ofM).Pairwise
            (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
          PlogWf S.base S.ents ∧ DurAgrees S (A₀.map EntryModel.toLE)⌝ ∗
        (∀ n : RNNames GF, ⌜n.walK = νk⌝ -∗ Qo n)

end defs

end EtcdGrove
end Perennial
