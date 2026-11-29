/- Lean-first (no Rocq counterpart).

`persistEntries(r, prevCommit)` (`examples/raft/kvraft/nodecontract.go`, #64): `persist` with the hard
state `entriesHardState(img, prevCommit)` in place of the image's (the image's term and vote, a commit
between the image's snapshot index and log start and the image's own commit), computed under the same
hold of `dmu` as the write: a split `Ready`'s first write, its entries without its commit. As
`persist.spec` (the caller holds no claim on the pending batch): a batch pending in `dmu` is entered by
this write, which holds the batch's durable state with a lagging commit (raft's `StorageHolds` allows
it since #64), and left `fired` for `run`'s `persist`, which then takes its results back
(`persist.specRun`).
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
abbrev persistEntries.spec : Prop :=
  ∀ (γ : KdNames) (vs : List w64) (dir : GoString) (id : w64) (r : Loc) (n : NodeH) (st sts sq ms : Loc)
    (γs : MemStorNames) (ph : KdDmuNames) (q : Qp) (prevCommit : w64),
  {{ isReplica γ vs dir id r n st sts sq ms γs ph ∗ nodeRunning (GF := GF) n γ.r.cluster kdRaftN q }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.persistEntries)) (Val #r))
      (Val #prevCommit))
  {{ RET #(); nodeRunning n γ.r.cluster kdRaftN q }}

end spec

end kvraft
end EtcdGrove
end Perennial
