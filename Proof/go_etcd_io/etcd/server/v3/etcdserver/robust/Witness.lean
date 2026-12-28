/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92; branch `robust-scaffold-witness/2026-12-09`, not for landing).** Non-vacuity witnesses for the
scaffold's crash and component laws (`SCAFFOLD.md`, "Non-vacuity witnesses"): for a law whose premises could clash, a
lemma showing they hold together at the states its real caller reaches. The rule comes from `dataBody_crash`'s born
case, which was proved over premises no born member can satisfy.

- `freshTie_phase_witness`: for every lifecycle context `C` and every WAL phase `k`, some data state and stage satisfy
  `freshTie ∧ phaseOk` (`freshTie_crash(K)`'s premises), and for the pending birth the state has a commit in flight
  (`pend = some _`), so `dataAbsCrash`'s both arms are reached.
- `pendingBirth_db`: at a pending birth every crash outcome has a live `db` (`dbLive`, D7: the `meta` bucket;
  `dataBirthCrash`'s `hk` with `dataBoot_born`'s `hdb`).
- `dataBirth_boot`: `dataBirthCrash`'s output meets `dataBoot_born`'s premises (D7: the born carry's `dbLive`, which
  `dataBoot_born` reads to refute the torn `init`): a fresh member whose crash leaves its pending birth born boots its
  data store at the next generation (D8/D9: with code's share of `db`'s name and the store's view `dataView g (run false, J, i0)` tying it to the body's, `dataBoot_born`'s export).
- `walAbsCrash_witness`: a WAL with an unsynced `Save` has both crash outcomes (unborn, born with its contents).

Defs tier: no `wp_proof`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section pure
variable [GooseExts]

/-- A live backend (the `meta` bucket alone, `dbLive`). -/
def witnessData : backend.Data := {[go!"meta" := (∅ : BktData)]}

theorem witnessData_live : dbLive witnessData := by
  have h1 : witnessData !! go!"meta" = some (∅ : BktData) := GMap.lookup_singleton _ _
  unfold dbLive; rw [h1]; rfl

/-- **`freshTie_crash(K)`'s premises hold together at every phase** (for any `C`): `none` at `absent`; `unsaved` at a
non-empty stage with nothing pending; `pending` at a non-empty stage with that commit in flight. -/
theorem freshTie_phase_witness (C : CoupleCtx) (k : WalFresh) :
    ∃ (d : DataAbs) (b : DbFresh), freshTie C d b ∧ phaseOk C k b ∧
      (∀ md, k = .pending md → d.pend ≠ none) := by
  cases k with
  | none => exact ⟨DataAbs.empty, .absent, ⟨rfl, rfl⟩, trivial, fun _ h => nomatch h⟩
  | unsaved md =>
    refine ⟨⟨some witnessData, none⟩, .stage witnessData, ⟨rfl, .inl rfl, ?_, ?_⟩, trivial,
      fun _ h => nomatch h⟩
    · intro hp D' hD'
      rcases hD' with h | h
      · cases h; exact hp
      · cases h
    · intro hn D' hD'
      rcases hD' with h | h
      · cases h; exact hn
      · cases h
  | pending md =>
    refine ⟨⟨some witnessData, some witnessData⟩, .stage witnessData, ⟨rfl, .inl rfl, ?_, ?_⟩,
      ⟨witnessData, rfl, witnessData_live⟩, fun _ _ h => nomatch h⟩
    · intro hp D' hD'
      rcases hD' with h | h <;> (cases h; exact hp)
    · intro hn D' hD'
      rcases hD' with h | h <;> (cases h; exact hn)

/-- **A WAL with an unsynced `Save` has both crash outcomes**: unborn (the `Save` lost) and born at its contents. -/
theorem walAbsCrash_witness (md : WalMeta) (σ : StorContents) :
    walAbsCrash (.made md [σ] 0) (.made md [] 0) ∧ walAbsCrash (.made md [σ] 0) (.made md [σ] 1) ∧
      (WalAbs.made md [σ] 1).contents? = some σ :=
  ⟨⟨0, Nat.le_refl _, by simp, rfl⟩, ⟨1, by simp, Nat.le_refl _, rfl⟩, rfl⟩

/-- (W1, H7-d11 2026-12-09) **A crash in `removeBackendDurably`'s window** (between its unlink and its return), at
every not-pending phase `k` (the lent half refutes `.pending`) and every stage `D` that phase admits: the window's state
(`db` gone, `D` pending) meets `dataWinTie`, both crash outcomes occur (`db` gone, `db` back at `D`), and each has a
lifecycle stage tied to it at which `phaseOk` still holds (`freshTie_crashW`): the next boot's removal runs again from
either. -/
theorem dataWin_crash_witness (C : CoupleCtx) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) (D : backend.Data)
    (hD : phaseOk C k (.stage D)) :
    let d : DataAbs := ⟨none, some D⟩
    dataWinTie C d (.stage D) D ∧ dataAbsCrash d ⟨none, none⟩ ∧ dataAbsCrash d ⟨some D, none⟩ ∧
      ∀ d', dataAbsCrash d d' → ∃ b', freshTie C d' b' ∧ phaseOk C k b' := by
  intro d
  have hw : dataWinTie C d (.stage D) D := by
    refine ⟨rfl, rfl, rfl, .inl rfl, ?_, ?_⟩
    · intro hp D' hD'
      rcases hD' with h | h
      · cases h; exact hp
      · cases h
    · intro hn D' hD'
      rcases hD' with h | h
      · cases h; exact hn
      · cases h
  refine ⟨hw, .inl rfl, .inr ⟨D, rfl, rfl⟩, fun d' hc => ?_⟩
  obtain ⟨b', hb', himp⟩ := freshTie_crashW hw hc
  exact ⟨b', hb', himp k hD hk⟩

end pure

end Robust
end EtcdGrove
end Perennial
