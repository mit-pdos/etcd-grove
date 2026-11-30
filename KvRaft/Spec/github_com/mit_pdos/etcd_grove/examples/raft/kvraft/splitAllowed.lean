/- Lean-first (no Rocq counterpart).

`splitAllowed(hs, prev)` (`examples/raft/kvraft/split.go`, #64): the condition for writing a `Ready`
as several writes: the hard state after it has the term and the vote of the one before it. (2026-11-29,
#66: a `Ready` with a snapshot is split too; until then also no snapshot.)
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
abbrev splitAllowed.spec : Prop :=
  ∀ (hsp prevp : Loc) (hs prev : HardStateM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗
      hsOpt hsp hs ∗ hsOpt prevp prev }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitAllowed)) (Val #hsp))
      (Val #prevp))
  {{ (b : Bool), RET #b; ⌜b = (decide (hs.Term' = prev.Term') && decide (hs.Vote' = prev.Vote'))⌝ }}

end spec

end kvraft
end EtcdGrove
end Perennial
