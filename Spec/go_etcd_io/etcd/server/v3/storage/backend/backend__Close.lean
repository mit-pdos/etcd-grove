/-
`Close` (the backend). `b.Close()`, with all of the clients' open token: the `run` goroutine stopped (its
`CommitAndStop`), then bbolt's database closed. Stated at `HasLC.hasLC` (Perennial's broadcast
channels are), with the stop channels `isStopChans` (`InvStop.lean`, which `New` gives with
`isBackend`) (2026-10-13: the stop protocol; it was over `isBackend` alone, at any `hlc`).
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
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

/-- `b.Close()`, with all of the clients' open token: the `run` goroutine stopped (its
`CommitAndStop`), then bbolt's database closed: `nil`, or bbolt's error (`¬ dbCloseOk`). A read
begun before it needs no share of the token (the guard is at the acquisition, `readTx.RLock` and
`ConcurrentReadTx`: the backend-auth-split stage's decision 1) and finishes first: the stop's
commit takes `readTx.Lock()`, which waits for every `readTx.RLock` holder, and bbolt's `Close`
waits for the read transactions (a `ConcurrentReadTx`'s). (2026-11-04, R2b-3c) The stop's commit left
the data `D`: what the stopped batch lock held comes back at `D` (`bStopView`: its client resources
`W ∗ Pk` and its ghost shares, which the stopped lock no longer holds; part 2), and on success the
backend's file (`bFile`) holds `D` (bbolt's `DB.Close_kv`, the database taken from the stop's
escrow, `bDoneEsc`). (G1 (β), 2026-11-28) At the backend's mode tag `t` (`isStopChansM`; `isStopChans` is the
plain tag's): the file given back is `bClosedM γ t D`, the plain file at `none` and, in crash mode, the
durable file of bbolt's crash-mode `DB.Close.spec` at `inv` (the crash record, kept in the backend's commit invariant,
handed to bbolt at its commit point) with its commit witness `recClosed γ` (T1, B4-R R4 point 3, 2026-12-05: the
record's token discarded at `Close`'s commit, what `cmtKc_take` needs; until then over `γ.db`, without it). -/
abbrev backend.backend.Close.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b : Loc) (X Y : IProp GF) (t : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackendS γ P W Pk Pkh Sv b Pr Hk ∗
      isStopChansM γ P W Pk b t Pr ∗ bOpen γ 1 ∗
      -- (2026-11-04, the restart plan's R2b-3d stage 3) the caller's request `X ⇒ Y` of the stop's
      -- commit (`commitReq`; none: `commitReq_true`), its result `Y` given back
      -- (D11 (b) layer 2, the stop-path amendment) at the backend's held resources `Pkh Sv`
      X ∗ commitReq γ P Pk Pkh Sv b X Y Pr Hk }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err;
      -- (2026-11-04, R2b-3c) the data `D` the stop's commit left: the stopped lock's resources and
      -- ghost shares at it (part 2), and the backend's file holding it (S5, 2026-11-18: its inode,
      -- `bClosed`, which the claim `New` gave, `bPath`, joins into the file at its name,
      -- `bPath_join`; until then the file at its name, the claim kept by the open database)
      Y ∗ ∃ D : Data, bStopView γ P W Pk D ∗
        ((⌜err = GoInterface.nil⌝ ∗ bClosedM γ t D) ∨ ⌜¬ dbCloseOk⌝) }}

end spec

end EtcdGrove
end Perennial
