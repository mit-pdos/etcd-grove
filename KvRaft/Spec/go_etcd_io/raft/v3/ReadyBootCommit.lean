-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/ReadyBootCommit.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart).

## A boot member's `Ready` hard states cover the bootstrap log (bootcommit, 2026-12-10)

The raft fact under the server's `walSavesBoot bootLen` (proving-2's S0b, #84 7592035383; E's
direction (T-b), #84 reply to 7592242521): at a node of a bootstrap voter, every `Ready` whose
`HardState` is non-empty has `Commit ≥ bootLen`. Go: `StartNode` commits the bootstrap log
(`RawNode.Bootstrap`, raft `bootstrap.go:77`, `committed = len(ents)`), `RestartNode` restores a
commit past it (its premise `γ.bootLen ≤ σ.rcommit`, for every node it restarts: E's ruling (3),
#84, restricts the server's crash contracts, not `RestartNode.spec`), and the commit only grows
(`raftLog.commitTo`). The proof (`ReadyBootCommitFacts.lean`) carries it from `run` (`RunNodeOk`: the
`RawNode`'s commit lower bound) through `readyCut` into `readyEnterAt`; it holds at every node of the
node API, so the boot voters' premise is unused.
Stated over the batch `readyEnterAt` (sealed), which only the node API (`StartNode`, `RestartNode`)
hands out: `RawNode`'s starts (`NewRawNode.restartSpec`, #33 parity B1, which may start a boot member
at commit `0`) never make one. In `readyGot`, `st' = st.afterReady ce es h L ss`, whose hard state is
`phsNext st.hardState h`: the `Ready`'s own `h` when non-empty.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvNode

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A boot member's `Ready` hard state covers the bootstrap log**: at the batch of a `Ready` of a
node of a bootstrap voter (`id ∈ γ.bootVoters`), the hard state after it (`st'.hardState`) is empty
(etcd's `raft.IsEmptyHardState`: term, vote and commit zero) or commits past the bootstrap log. -/
abbrev readyEnterAt_bootCommit.law : Prop :=
  ∀ (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState)
    (ms : List QMsg) (wp : WritePt),
    id ∈ γ.bootVoters →
    readyEnterAt (GF := GF) n γ N id st st' ms wp ⊢
      ⌜(st'.hardState.Term' = W64 0 ∧ st'.hardState.Vote' = W64 0 ∧ st'.hardState.Commit' = W64 0) ∨
        γ.bootLen ≤ uint.nat st'.hardState.Commit'⌝ ∗ readyEnterAt n γ N id st st' ms wp

end spec

end EtcdGrove
end Perennial
