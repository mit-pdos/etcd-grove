/- Lean-first (no Rocq counterpart).

`runContract(r, send, snapIndex, hs, rafted)` (`examples/raft/kvraft/nodecontract.go`, #64): `Replica.run`
in contract mode, the same but for how a `Ready` that must be written is written. When `splitAllowed`
(no snapshot, the term and the vote unchanged), one time in two it is two durable writes of the file:
its entries with the commit before it (`persistEntries`, skipped if it has none), then the image with
its hard state (`persist`); otherwise the atomic image (`persist`), the tier-1 fallback. The spec is
`Replica.run.spec`'s: the loop's results are the store invariant's.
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
abbrev runContract.spec : Prop :=
  ∀ (γ : KdNames) (vs : List w64) (dir : GoString) (id : w64) (r : Loc) (n : NodeH) (st sts sq : Loc)
    (ρ : KdRepNames) (f : GoFunc) (l ap : List LogEntry) (hs : HardStateM) (hsp : Loc)
    (S : RaftState) (m : Membership) (snapIndex rafted : w64),
  uint.nat rafted = l.length → ap.length ≤ uint.nat snapIndex ∨ snapIndex = W64 ap.length →
  {{ isReplicaR γ vs dir id r n st sts sq ρ ∗ runStart γ id r n st ρ l hs S ap m ∗
      hsOpt (GF := GF) hsp hs ∗ sendSpec γ id f }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.runContract))
      (Val #r)) (Val #f)) (Val #snapIndex)) (Val #hsp)) (Val #rafted))
  {{ RET #(); True }}

end spec

end kvraft
end EtcdGrove
end Perennial
