/- Lean-first (no Rocq counterpart).

**chord: lookup safety of armon/go-chord over Go's net, with nodes that crash and restart**
(go-chord at `725de0d` with the case study's fixes and rewrites, and our self-checking workload
`chordnet`, `examples/dsverify/chord`; notes/chord-plain-plan.md), **over every deployment** `d`
(`chord_dist.Deployment`, Go's `chordnet.Deployment`: each node's address), passed to every machine's
program as a Go value (`chord_dist.deploymentLit d`). Every program first checks `d` (Go's
`chordnet.WellFormed`: 1 to 1000 nodes, every address valid and distinct from the others) and returns
at once if the check fails, so the statement assumes nothing of `d`.

**The machines** (`chord_dist.machines d σ`, from the local states `σ i`): node `i`'s machine runs
`chordnet.Node(d, i)`: a go-chord TCP transport at `d.Nodes[i]` (returning at once if it cannot
listen), then a ring (node 0 creates one; every other node joins through a random other node, retrying
until a join succeeds), then rounds forever: a lookup of a random key for a random number `n` of
successors, 1 to 8 (`Ring.Lookup`), and, one round in 200, a `Leave` of the ring and a join again.
**Every machine may crash at any step and restart**, rerunning its program as a fresh process: its
transport, its vnodes (with the same ids) and its ring are made again while the other nodes may still
hold its old vnodes, and a restarted node 0 creates a new ring.

**What each node checks itself.** A lookup that returns no error must return 1 to `n` vnodes, none
nil, each a vnode of the deployment: its host is a node's address and its id is go-chord's id of one
of that node's 8 vnodes (the SHA-1 hash of the address, then the vnode's index as two big-endian bytes)
(Go's `chordnet.LookupOk`); otherwise the node panics. Not checked: that the vnodes are the key's true
successors (under faults and churn Chord's ring need not be correct), nor that they are in ring order
without repeats (false of go-chord under churn: `nonissues/go-chord-lookup-repeats-vnodes.md`). A
lookup that returns an error constrains nothing.

In every execution of fewer than `bound` steps, along which every machine keeps fewer than `threads`
live threads, for every `bound` and `threads`, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). So, under every fault the net extension allows
(connections cut at any read or write, any delay, a dial refused) and every crash, every lookup answer
names only real vnodes of the deployment, at most as many as asked for; and go-chord's own panics (an
index out of range, a nil dereference: `issues/go-chord-*`) and data races (undefined behavior in the
semantics) are excluded too.

**The premise**: `crypto.fips140.GodebugFips140Off`, Perennial's: the `fips140` GODEBUG setting is
unset or `off`. go-chord's ids are SHA-1 hashes, and under `GODEBUG=fips140=only` `crypto/sha1`
panics, really and in the model; a real run can have that setting, so the theorem covers the runs
without it.

**The bounds.** Deployment: the code's (above). Steps and threads: none (every `bound`, every `threads`).

**The machines' initial state**: nothing beyond what `Robust` requires: every machine a fresh Go
process, the machines and the network in their extensions' initial states (no listener, no
connection). The class is the translation's package assumption (`chordnet.Assumptions`); the extension
is the net extension (`netExts`), closed world (only the deployment's machines use the network).
Trusted besides: the Goose translation of the fork and the workload (`Chord/Code/github_com/armon/`),
of `scw` (`Net/`), Perennial's translations and models of the standard library and `marshal`; the
axioms the proof rests on are listed in `etc/tcb-collections/chord.txt`.

This file holds only the statement; what it is stated in is in
`Chord/Proof/github_com/armon/go_chord/examples/chordnet/TopLevelDefs.lean`.
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Chord.GeneratedProof.github_com.armon.go_chord.examples.chordnet
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.TopLevelDefs
public import Robustness.Statement
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord.examples.chordnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- See the file header. -/
def chord_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [chordnet_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
    (d : chord_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads bound : Nat),
    crypto.fips140.GodebugFips140Off → threads ≤ 2 ^ 30 →
    Robustness.Robust (chord_dist.machines d σ) [] g threads bound

end github_com.armon.go_chord.examples.chordnet
end Perennial
