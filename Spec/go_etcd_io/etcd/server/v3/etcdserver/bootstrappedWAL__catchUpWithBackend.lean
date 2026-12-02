/-
`bwal.catchUpWithBackend(cfg, be)` (`server/etcdserver/bootstrap.go` at the etcd fork's `d60ae0595`), with its body:
a restart's step between `openWALFromSnapshot` and the cluster, which brings the WAL up to a backend whose
consistent index is ahead of the WAL's commit. Lean-first; bootstrap restart S2 (2026-12-02, GitHub #34's restart
plan: "`catchUpWithBackend` (no-write case)"). Its vocabulary: the consistent index's meta reads (`isMetaBackend`,
`InvCindex.lean`) and the hard state's (`hsOpt`, `InvPbLog.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndex
public import Proof.go_etcd_io.raft.v3.InvPbLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bwal.catchUpWithBackend(cfg, be)` when the backend is not ahead of the WAL** (the only case a restart of a
stopped member's image reaches: `bootstrapRestartContract`'s `i ≤ σ.commit`, `InvRestart.lean`): on the WAL record
`w` (read at any fraction) whose hard state is `hs` (`hsOpt`: `nil` reads as zero), and a backend `be` whose
`ReadTx()` reads the meta keys of the view `View` for the reader's token `RT` (`isMetaBackend`), every state of
which, opened at the mask `E`, has a consistent index at most `hs`'s commit: it returns `nil` and writes nothing,
the hard state and the token back.

Why it is true of Go: `schema.ReadConsistentIndex(be.ReadTx())` (`schema.ReadConsistentIndex.spec`) reads the
index (and, if not `0`, the term) from the view, so `ci ≤ wal.st.GetCommit()` (`HardState.GetCommit`'s, `0` for
`nil`) and the function returns `nil` (`bootstrap.go:763-765`) before any write. Its other branches (an error, or
`Save`/`SaveSnapshot`/`Sync`/`Close` and a reopen) need `ci` above the commit, which the premise excludes. -/
abbrev bootstrappedWAL.catchUpWithBackend.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (dq : DFrac) (bw : bootstrappedWAL)
    (hs : HardStateM) (be : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      w ↦{dq} bw ∗ hsOpt bw.st' hs ∗ isMetaBackend be E View RT BL ∗ RT ∗
      □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat hs.Commit'⌝ ∗ (View m ={E,⊤}=∗ True)) }}
    (App (App (Val (w @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
      (Val #be))
  {{ RET #(GoInterface.nil); w ↦{dq} bw ∗ hsOpt bw.st' hs ∗ RT }}

end spec

end EtcdGrove
end Perennial
