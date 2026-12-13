/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the WAL writes' relations on K1's states, and the vocabulary of the WAL
keep's crash law** (design §3; I-W, I-S).

The WAL's live representation is raft's durable invariant `rnDurInvK` with its WAL slot (`walSlotK`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvWalCrash.lean`, C11): the WAL's whole abstract state, the history's
reads committed (I-W) and their snapshot records certified (I-S) sit beside raft's durable state, and the writes are
its `rnDurK_*.law`s, opened inside the WAL contract's own update. The second invariant this file used to define
(`walLiveInv`, `walStepAU`, `walOp.spec`, `walLive_serves`, `walLive_crash.spec`) is retired (ledger 2026-12-11, C9):
it could not be realized without an overlay. What stays:
- the writes' relations on K1's abstract WAL states (`saveRel`, `syncRel`, `saveSyncRel`) and their I-W slices
  (`WriteOk`), pure facts of K1 (`Model/Slices.lean`'s `WOk_write`, `WOk_sync`);
- `Clb_cmp.law` (two committed-log lower bounds are comparable) and `rcpts` (a record set's receipts, the member
  invariant's `snapAvailR γa`).

Defs tier: definitions, hypotheses and lemmas over them; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Slices

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove.Robust
open Perennial.EtcdGrove.Skel.Model (Params WalAbsG RS walOk WOk WOk_write WOk_sync WOk_prefix WOk_sup)

/-! ## The writes' relations on K1's WAL states, and their I-W slices -/

section rels
variable {P : Params}

/-- **`Save`/`SaveSnapshot`/`SaveSnap`'s write** (I-W: `wal.go:1539-1588`; K1's `saveReady`, `saveSnapOwn`,
`saveSnapRecv`): the history grows by the read-back state `σ`, unsynced. -/
def saveRel (σ : RS P) (a b : WalAbsG P.Md (RS P)) : Prop :=
  ∃ md H m, a = .made md H m ∧ b = .made md (H ++ [σ]) m

/-- **`Sync`** (`wal.go:1521-1533`, `raft.go:284-297`; K1's `walSync`): the sync mark moves to the end. -/
def syncRel (a b : WalAbsG P.Md (RS P)) : Prop :=
  ∃ md H m, a = .made md H m ∧ b = .made md H H.length

/-- **The restart's synced write** (I-CU: `catchUpWithBackend`'s `SaveSnapshot(ci)` + `Save(st)` + `Sync`,
`bootstrap.go:751-842`, and `RecordSnapshotDrop`, `:880`; K1's `bootWalWrite`): the history grows by `σ`, synced. -/
def saveSyncRel (σ : RS P) (a b : WalAbsG P.Md (RS P)) : Prop :=
  ∃ md H m, a = .made md H m ∧ b = .made md (H ++ [σ]) (H.length + 1)

/-- **What the live representation needs of a write `R` adding the records `new`** (I-W): it keeps `WOk` when the
added read-back states are committed and their snapshot records are in the record set, and it stays a created WAL. -/
structure WriteOk (R : WalAbsG P.Md (RS P) → WalAbsG P.Md (RS P) → Prop) (new : List (RS P)) : Prop where
  wok : ∀ C a b A, WOk C a A → (∀ σ ∈ new, walOk P C σ ∧ ∀ j ∈ σ.recs, j ∈ A) → R a b → WOk C b A
  made : ∀ a b, R a b → b ≠ .none

/-- `Save`'s write is one (K1's `WOk_write`, `m' := m`). -/
theorem saveRel_ok (σ : RS P) : WriteOk (saveRel σ) [σ] where
  wok := by
    rintro C a b A hW hn ⟨md, H, m, rfl, rfl⟩
    have := hn σ (by simp)
    exact WOk_write hW this.1 this.2 (by have := hW.1 md H m rfl; omega)
  made := by rintro a b ⟨md, H, m, -, rfl⟩ h; cases h

/-- The catch-up's synced write is one (K1's `WOk_write`, `m' := |H| + 1`). -/
theorem saveSyncRel_ok (σ : RS P) : WriteOk (saveSyncRel σ) [σ] where
  wok := by
    rintro C a b A hW hn ⟨md, H, m, rfl, rfl⟩
    have := hn σ (by simp)
    exact WOk_write hW this.1 this.2 (Nat.le_refl _)
  made := by rintro a b ⟨md, H, m, -, rfl⟩ h; cases h

/-- `Sync` is one (K1's `WOk_sync`). -/
theorem syncRel_ok : WriteOk (P := P) syncRel [] where
  wok := by
    rintro C a b A hW - ⟨md, H, m, rfl, rfl⟩
    exact WOk_sync hW
  made := by rintro a b ⟨md, H, m, -, rfl⟩ h; cases h

end rels

section live
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (P : Params) (αw : WalAbs → WalAbsG P.Md (RS P)) (Clb : List P.Ent → IProp GF) (Rcpt : Nat → IProp GF)
variable [hClb : ∀ C, Persistent (Clb C)] [hRcpt : ∀ j, Persistent (Rcpt j)]
variable [hClbT : ∀ C, Timeless (Clb C)] [hRcptT : ∀ j, Timeless (Rcpt j)]

/-- (raft, K3: `isCommittedLogLb_agree`, `Proof/go_etcd_io/raft/v3/InvNode.lean:139`, through the entries'
abstraction; the pure side is K1's `committed_comparable`) **Two committed-log lower bounds are comparable** (I-R). -/
abbrev Clb_cmp.law : Prop :=
  ∀ C1 C2, ⊢ Clb C1 -∗ Clb C2 -∗ ⌜C1 <+: C2 ∨ C2 <+: C1⌝

/-- **A record set's receipts** (I-S): one persistent receipt per index (the member invariant's `snapAvailR γa`). -/
def rcpts (A : List Nat) : IProp GF := iprop(□ ∀ j, ⌜j ∈ A⌝ → Rcpt j)

instance rcpts_persistent (A : List Nat) : Persistent (rcpts Rcpt A) := by
  unfold rcpts; infer_instance

instance rcpts_timeless (A : List Nat) : Timeless (rcpts Rcpt A) := by
  unfold rcpts; infer_instance

end live

end Skel
end etcd_dist
end EtcdGrove
end Perennial
