/- Lean-first (no Rocq counterpart).

`entriesHardState(m, prevCommit)` (`examples/raft/kvraft/nodecontract.go`, #64): a new, read-only hard
state (`hsRO`) holding `entriesHS M prevCommit` (`ContractLemmas.lean`), on the image `m` holding `M`:
`M`'s term and vote, and `prevCommit` raised to `M`'s snapshot index and log start, capped at `M`'s
commit. The image is only read.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ContractLemmas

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
abbrev entriesHardState.spec : Prop :=
  ∀ (ip : Loc) (M : StorFile) (prevCommit : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗
      ownImage ip M }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.entriesHardState)) (Val #ip))
      (Val #prevCommit))
  {{ (hsp : Loc), RET #hsp; hsRO hsp (entriesHS M prevCommit) ∗ ownImage ip M }}

end spec

end kvraft
end EtcdGrove
end Perennial
