/- Lean-first (no Rocq counterpart).
# `raft/kvraft/kvsimple`: what its specs are stated in (2026-12-02)

kvsimple's specs (`KvRaft/Spec/.../kvraft/kvsimple/`, notes/scw-raft-simple.md, "The proof plan") over
kvraft's store and wire protocol, as kvcheck's are (`kvcheck/StoreDefs.lean`, `kvcheck/Client.lean`):

* `wellFormed ls voters dir`: Go's `WellFormed` (kvraft's `ValidAddrs`, and `MaxDirLen`);
* `simpleOpts voters`: the replicas' raft options, `Replica`'s constants, as kvraft's `Options`;
* `isClient F sl ls`: the replicas' addresses `ls` in the deployment's slice `sl`, each valid with
  kvraft's protocols at `F`, and the globals a request's connection reads (kvcheck's `isCheckerP`
  without the checker's object);
* `stepsOk sl chs`: a configuration's steps, the slice `sl` of read-only `*ConfChangeSingle`s
  holding `chs`;
* `configOk c ls`: a `configuration` at one of the replicas, with at most three steps.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Base
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.StoreDefs
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.StartDefs
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Addrs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Net kvraft go_etcd_io.raft.v3

/-- Go's `WellFormed(d)`, of the deployment's addresses `ls`, voters and directory. -/
def wellFormed (ls : List GoString) (voters : w64) (dir : GoString) : Bool :=
  validAddrs ls (uint.nat voters) && decide (dir.length < 2 ^ 39)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]

/-- `Replica`'s raft options (its constants), at the deployment's voters. -/
def simpleOpts (voters : w64) : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Options :=
  ⟨voters, true, true, true, W64 1048576, W64 1048576, W64 256⟩

/-- The deployment's replicas, from the checker's side (see the file header). -/
def isClient (F : KvFacts GF) (sl : GoSlice) (ls : List GoString) : IProp GF :=
  iprop(sl ↦*□ ls ∗ ⌜0 < ls.length ∧ ls.length < 2 ^ 32⌝ ∗ raft_kvcheck.addrsProto F ls ∗
    raft_kvcheck.connGlobals)

instance isClient_persistent (F : KvFacts GF) (sl : GoSlice) (ls : List GoString) :
    Persistent (isClient F sl ls) := by
  unfold isClient; infer_instance

/-- A configuration's steps (see the file header). -/
def stepsOk (sl : GoSlice) (chs : List ConfChangeSingleM) : IProp GF :=
  iprop(∃ ps : List Loc, sl ↦* ps ∗ [∗list] q;c ∈ ps;chs, ccsRO q c)

/-- A `configuration` at one of the replicas `ls`, with at most three steps. -/
def configOk (c : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.configuration)
    (ls : List GoString) : IProp GF :=
  iprop(∃ chs : List ConfChangeSingleM, ⌜c.to' ∈ ls ∧ chs.length ≤ 3⌝ ∗ stepsOk c.steps' chs)

end defs

end raft_kvsimple
end EtcdGrove
end Perennial
