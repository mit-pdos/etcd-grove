/-
`backend.run` (`backend.go`). `b.run()`, the periodic committer goroutine: until `stopc` closes, every `batchInterval` a commit if something is pending (unpaid: its half of `γ.used`, at most one such commit after each write-back); at the stop, `CommitAndStop` with the clients' half of the open token (from the stop invariant, for its `runTok`) and its quarter; then `donec` closed. Stated at `HasLC.hasLC` (the timer and the broadcast channels are).
Lean-first (no Rocq counterpart); see `InvBatch.lean` and `InvBackend.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `b.run()`, the periodic committer goroutine: until `stopc` closes, every `batchInterval` a commit if something is pending (unpaid: its half of `γ.used`, at most one such commit after each write-back); at the stop, `CommitAndStop` with the clients' half of the open token (from the stop invariant, for its `runTok`) and its quarter; then `donec` closed. Stated at `HasLC.hasLC` (the timer and the broadcast channels are). (G1 (β), 2026-11-28) At the backend's mode tag
`tg` (the stop channels carry it): the escrow `donec` announces is the tag's (`bDoneEscM`; plain: `bDoneEsc`). -/
abbrev backend.backend.run.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (sc dc : GoChan) (γsc γdc : ChanNames)
    (u : Nat) (d : _root_.Perennial.time.Duration) (tg : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
      isStopChansAtM γ P W Pk b sc dc γsc γdc tg Pr ∗ bF go!"batchInterval" b ↦□ d ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P W Pk tg) .Pending ∗ runTok γ ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half u }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"run")) (Val #()))
  -- (2026-11-06, `notes/begin-tok-plan.md`) it exits with a thread token: `CommitAndStop`'s, the
  -- last rollback goroutine's fork token (the goroutine is forked with `wp_fork_tok_self`)
  {{ RET #(); threadTok }}

end spec

end EtcdGrove
end Perennial
