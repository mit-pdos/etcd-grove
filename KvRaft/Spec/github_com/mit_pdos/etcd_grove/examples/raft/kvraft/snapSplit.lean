/- Lean-first (no Rocq counterpart).

`snapSplit(m, snap)` (`examples/raft/kvraft/split.go`, #66): whether a `Ready`'s snapshot `sv` may be
written alone on the image `m` holding `M` (`SnapSplitP`: the log starts below its index and does not
hold its entry). Both are only read.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.SplitDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev snapSplit.spec : Prop :=
  ∀ (ip : Loc) (M : StorFile) (sp : Loc) (dq : DFrac) (sv : SnapshotM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗ ownImage ip M ∗ ownSnapM sp dq sv }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.snapSplit)) (Val #ip)) (Val #sp))
  {{ (b : Bool), RET #b; ⌜b = decide (SnapSplitP M sv)⌝ ∗ ownImage ip M ∗ ownSnapM sp dq sv }}

end spec

end kvraft
end EtcdGrove
end Perennial
