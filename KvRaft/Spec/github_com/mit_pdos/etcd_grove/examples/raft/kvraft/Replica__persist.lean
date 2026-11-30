/- Lean-first (no Rocq counterpart).

`r.persist()` (`examples/raft/kvraft/replica.go`): under `dmu`, the storage's contents `M` written to the
replica's file (`durable.Write(file, string(storage.encode()))`, over fsExt: decision C,
`notes/kvraft-part.md`, "`persist`"), in `durable`'s two atomic updates. At the rename the file's
invariant (`kdFileInvK`) enters the write's window; at the directory's sync (with the crash token) it
closes. The write moves no durable state: no batch is pending while `dmu` is free (2026-11-29, #66:
`run` writes its `Ready`s in its own hold of `dmu`, `saveReady`; until then a batch pending in `dmu`
was entered by whichever writer wrote first, and `run` had its own `specRun`). Only the snapshotter
calls it.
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
abbrev Replica.persist.spec : Prop :=
  ∀ (γ : KdNames) (vs : List w64) (dir : GoString) (id : w64) (r : Loc) (n : NodeH) (st sts sq ms : Loc)
    (γs : MemStorNames) (ph : KdDmuNames) (q : Qp),
  {{ isReplica γ vs dir id r n st sts sq ms γs ph ∗ nodeRunning (GF := GF) n γ.r.cluster kdRaftN q }}
    (App (Val (r @!! go.GoType.PointerType kReplicaTy @!! go!"persist")) (Val #()))
  {{ RET #(); nodeRunning n γ.r.cluster kdRaftN q }}

end spec

end kvraft
end EtcdGrove
end Perennial
