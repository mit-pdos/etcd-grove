/- Lean-first (no Rocq counterpart).

`entsSplit(m, ents)` (`examples/raft/kvraft/split.go`, #66): whether a `Ready`'s entries `es` may be
written in chunks on the image `m` holding `M` (`EntsSplitP`: there are some, the first past the log's
start and not held there). Both are only read.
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
abbrev entsSplit.spec : Prop :=
  ∀ (ip : Loc) (M : StorFile) (sl : GoSlice) (dq : DFrac) (es : List EntryM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗ ownImage ip M ∗ entsPts sl dq es }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.entsSplit)) (Val #ip)) (Val #sl))
  {{ (b : Bool), RET #b; ⌜b = decide (EntsSplitP M es)⌝ ∗ ownImage ip M ∗ entsPts sl dq es }}

end spec

end kvraft
end EtcdGrove
end Perennial
