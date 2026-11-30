/- Lean-first (no Rocq counterpart).

`holds(m, i, term)` (`examples/raft/kvraft/split.go`, #66): whether the image `m`, holding `M`, holds an
entry at index `i` past its log's start at term `term` (`imgHoldsAt`). The image is only read.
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
abbrev holds.spec : Prop :=
  ∀ (ip : Loc) (M : StorFile) (i t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗ ownImage ip M }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.holds)) (Val #ip)) (Val #i)) (Val #t))
  {{ (b : Bool), RET #b; ⌜b = decide (imgHoldsAt M i t)⌝ ∗ ownImage ip M }}

end spec

end kvraft
end EtcdGrove
end Perennial
