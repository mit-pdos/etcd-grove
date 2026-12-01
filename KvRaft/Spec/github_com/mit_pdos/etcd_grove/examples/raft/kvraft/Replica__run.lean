/- Lean-first (no Rocq counterpart).

`r.run(send, snapIndex, hs, rafted)` (kv.go): the incarnation's loop, handling the node's `Ready`s
until `stopc` is closed (or a `Ready` would take the log past `maxIndex`, which does not happen), or
its write fails (the incarnation crashed), then handing `run`'s half of `nodeRunning` back on
`runDone`. It starts from `runStart` (the node as `RestartNode` left it, the replicated state at
the stored snapshot's prefix `ap`), `snapIndex` the stored snapshot's index, `hs` the storage's hard
state, `rafted` raft's applied index at start.

Per `Ready` (`readyGot`): its storage changes and its writes are all in one hold of `dmu`
(`saveReady`, then a `durable.Write` per image it returns): a commit-only batch is entered at once
(`readyEnterAt_init`; it moves only the durable state's commit index, which the file may lag); a cut
batch is written, its messages sent after its writes, except at role leader (`readyLeaderMsgs`),
then applied and advanced. Nothing is promised of its end: the loop's results are the store
invariant's.

The write (2026-11-29, #66): a `Ready` is written as several images, in etcd's order (`split.go`): its
snapshot alone, chunks of its entries, all its entries, each with the hard state before it, then the
image after it; each write either moves the batch's durable state to a cut (`readyEnterAt_cut`; of a
`Ready` that changes the term or the vote, a lag cut, `readyEnterAt_cutLag`) or enters it
(`readyEnterAt_live`), or moves nothing once it is entered (`SplitPlan.lean`). (#64, until 2026-11-29:
entries then hard state, `persistEntries` then `persist`; until 2026-12-01, #66 T3a, a `Ready` that
changes the term or the vote was the one image, `splitAllowed`.) The spec does not change.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- See the file header. -/
abbrev Replica.run.spec : Prop :=
  ∀ (γ : KdNames) (vs : List w64) (dir : GoString) (id : w64) (r : Loc) (n : NodeH) (st sts sq : Loc)
    (ρ : KdRepNames) (f : GoFunc) (l ap : List LogEntry) (hs : HardStateM) (hsp : Loc)
    (S : RaftState) (m : Membership) (snapIndex rafted : w64),
  uint.nat rafted = l.length → ap.length ≤ uint.nat snapIndex ∨ snapIndex = W64 ap.length →
  {{ isReplicaR γ vs dir id r n st sts sq ρ ∗ runStart γ id r n st ρ l hs S ap m ∗
      hsOpt (GF := GF) hsp hs ∗ sendSpec γ id f }}
    (App (App (App (App (Val (r @!! go.GoType.PointerType kReplicaTy @!! go!"run")) (Val #f)) (Val #snapIndex)) (Val #hsp))
      (Val #rafted))
  {{ RET #(); True }}

end spec

end kvraft
end EtcdGrove
end Perennial
