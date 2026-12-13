/- Lean-first (no Rocq counterpart).

**C12 (I-CU): the catch-up's write on the WAL's abstract states** (`catchUpWithBackend`, etcd fork `8b012706e4ed`
`bootstrap.go:782-846`, and the reopen's `RecordSnapshotDrop`, `:877`; coordinator's ruling 3, 2026-12-11).

The catch-up runs only when the backend's consistent index `ci` is past the WAL's commit, and appends to the WAL's
history, then syncs it:
- arm A (`ci`'s entry in the WAL's log): `Save(st)`, `Sync`. The history grows by `[σ']`;
- arm B (not in the log): `SaveSnapshot(ci, ciTerm, cs)`, `Save(st)`, `Sync`, `Close`, and the reopen at the new
  snapshot (`openWALFromSnapshot`: `Open`, `ReadAll`, `RecordSnapshotDrop`, which saves the state it read, unchanged).
  The history grows by `[σ0, σ']` (the snapshot record's read-back state `σ0`, then `σ'`), or by `[σ0, σ', σ']` when
  `RecordSnapshotDrop` writes.

Each is synced to its end (the `Sync`, and `RecordSnapshotDrop`'s own sync). `catchUpRel σ0 σ'` is the three
together, `catchUpRel_ok` its I-W slice (K1's `WOk_write`), `catchUpRel_last` the state a restart reads back
afterwards (`recover` reads the history's last: `σ'`), and `walOf_catchUpRel` the real WAL state's relation
(`Robust.WalAbs`, read-back states `StorContents`) mapped through `walOf` (`rsOf` per state).

Defs tier: definitions and pure lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalDurCommit

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Skel.Model (Params WalAbsG RS walOk WOk)
open Perennial.EtcdGrove.Robust (WalAbs WalMeta)

section rels
variable {P : Params}

/-- **The catch-up's appended read-back states** (I-CU): arm A's `[σ']`, arm B's `[σ0, σ']`, and arm B's with
`RecordSnapshotDrop`'s write, `[σ0, σ', σ']` (`bootstrap.go:782-846, 877`). -/
def CatchUpX {α : Type} (σ0 σ' : α) (X : List α) : Prop :=
  X = [σ'] ∨ X = [σ0, σ'] ∨ X = [σ0, σ', σ']

/-- **The catch-up's write** (I-CU; K1's `bootWalWrite`, once per appended state): the history grows by one of the
`CatchUpX` lists, synced to the end. -/
def catchUpRel (σ0 σ' : RS P) (a b : WalAbsG P.Md (RS P)) : Prop :=
  ∃ md H m X, CatchUpX σ0 σ' X ∧ a = .made md H m ∧ b = .made md (H ++ X) (H ++ X).length

/-- The catch-up's write is a `WriteOk` adding `σ0` and `σ'` (I-W: K1's `WOk`, as `WOk_write` per state). -/
theorem catchUpRel_ok (σ0 σ' : RS P) : WriteOk (catchUpRel σ0 σ') [σ0, σ'] where
  wok := by
    rintro C a b A hW hn ⟨md, H, m, X, hX, rfl, rfl⟩
    refine ⟨fun md' H' m' h => by cases h; exact Nat.le_refl _, fun τ hτ => ?_⟩
    change τ ∈ H ++ X at hτ
    rw [List.mem_append] at hτ
    rcases hτ with hτ | hτ
    · exact hW.2 τ hτ
    · apply hn
      rcases hX with rfl | rfl | rfl <;> simp_all
  made := by rintro a b ⟨md, H, m, X, -, -, rfl⟩ h; cases h

/-- After the catch-up, the history's last read-back state is `σ'` (what `recover` reads, `Model/Recover.lean`). -/
theorem catchUpRel_last {σ0 σ' : RS P} {a b : WalAbsG P.Md (RS P)} (h : catchUpRel σ0 σ' a b) :
    (Skel.Model.hist b).getLast? = some σ' := by
  obtain ⟨md, H, m, X, hX, -, rfl⟩ := h
  show (H ++ X).getLast? = some σ'
  rcases hX with rfl | rfl | rfl <;> simp [List.getLast?_append]

/-- **The restart after the catch-up reads `σ'` back** (`Model/Recover.lean`'s `recover`, with K1's all-blank rule,
ledger 2026-12-11): the catch-up runs only when the backend's index is past the WAL's commit, so `σ'`'s commit is
positive and the history is not all blank. -/
theorem catchUpRel_recover {σ0 σ' : RS P} {a b : WalAbsG P.Md (RS P)} (h : catchUpRel σ0 σ' a b)
    (hc : 0 < σ'.commit) (d : Skel.Model.DataAbs P) :
    Skel.Model.recover P b d = (Skel.Model.recoverD P σ' d).map (Skel.Model.MemberDur.image σ') := by
  have hl := catchUpRel_last h
  obtain ⟨md, H, m, X, hX, -, rfl⟩ := h
  have hnb : ¬ Skel.Model.allBlank P (H ++ X) := by
    intro hb
    have hmem : σ' ∈ H ++ X := List.mem_of_getLast? hl
    unfold Skel.Model.allBlank at hb
    rw [hb] at hmem
    cases hmem
  have hl' : (H ++ X).getLast? = some σ' := hl
  unfold Skel.Model.recover
  dsimp only
  rw [if_neg hnb, hl']

/-- The catch-up's write is synced to its end (K1's `WOk.1`, and nothing left unsynced for a crash to drop). -/
theorem catchUpRel_synced {σ0 σ' : RS P} {a b : WalAbsG P.Md (RS P)} (h : catchUpRel σ0 σ' a b) :
    ∃ md H, b = .made md H H.length := by
  obtain ⟨md, H, m, X, -, -, rfl⟩ := h
  exact ⟨md, _, rfl⟩

/-- **dsRt's third arm at the opened WAL** (I-S/I-CU; kveq's `WDOk`, raftcrash's `walDurCommitGe`): a backend renamed
from a received image at `j` (`WDOk`'s `r = some j`, `D.ci = j`) has `j` at most the durable commit, so the state the
restart reads back (the history's last, at or after the synced mark) has commit at least `j`: `catchUpWithBackend`
returns at `bootstrap.go:785-787` (`ci ≤ st.Commit`), writing nothing. -/
theorem walDurCommitGe_last {md : P.Md} {H : List (RS P)} {m j : Nat} {σ : RS P}
    (h : Skel.Model.walDurCommitGe (.made md H m) j) (hm : m ≤ H.length) (hl : H.getLast? = some σ) :
    j ≤ σ.commit := by
  have hne : H ≠ [] := by intro h0; rw [h0] at hl; cases hl
  have hlen : H.length - 1 < H.length := by
    have := List.length_pos_iff.mpr hne; omega
  have hσ : H[H.length - 1]'hlen = σ := by
    rw [List.getLast?_eq_getElem?] at hl
    rw [List.getElem?_eq_getElem hlen] at hl
    exact Option.some.inj hl
  have := h md H m rfl (H.length - 1) hlen (by omega)
  rw [hσ] at this; exact this

end rels

section real
variable [GooseExts]

/-- **The catch-up's write on the real WAL state** (I-CU; `Robust.WalAbs`, the read-back states `StorContents` the
WAL specs' histories hold): the history grows by one of the `CatchUpX` lists of `σ0`, `σ'`, synced. -/
def catchUpRelR (σ0 σ' : StorContents) (a b : WalAbs) : Prop :=
  ∃ md H m X, CatchUpX σ0 σ' X ∧ a = .made md H m ∧ b = .made md (H ++ X) (H ++ X).length

/-- `walOf` maps the real catch-up write to K1's (B7: `rsOf` per state). -/
theorem walOf_catchUpRel {σ0 σ' : StorContents} {a b : WalAbs} (h : catchUpRelR σ0 σ' a b) :
    catchUpRel (rsOf σ0) (rsOf σ') (walOf a) (walOf b) := by
  obtain ⟨md, H, m, X, hX, rfl, rfl⟩ := h
  refine ⟨md, H.map rsOf, m, X.map rsOf, ?_, rfl, ?_⟩
  · rcases hX with rfl | rfl | rfl <;> simp [CatchUpX]
  · simp [List.map_append]

/-- **C12's catch-up fact** (I-CU; restartwalk's `CU`, for `walR.rows.law`'s `i ≤ σ.commit`): the state the WAL
reads back (its history's last) is opened at or below `i`, the backend's consistent index, and has commit at least
`i`. The base: the restart's `recoverSnapshot` (the backend is at least the WAL's valid snapshot), kept by arm A
(`raftBootFix` keeps the base) and set to `i` by arm B. The commit: by the no-op's guard (`bootstrap.go:785-787`,
`ci ≤ st.Commit`; dsRt's arm 3 through `walDurCommitGe_last`) or by the appended `σ'`, whose commit is raised to `ci`
(`raftBootFix`). -/
def catchUpCommitGe (w : WalAbs) (i : Nat) : Prop :=
  ∀ md H m (σ : StorContents), w = .made md H m → H.getLast? = some σ → σ.b ≤ i ∧ i ≤ σ.commit

/-- The catch-up's write gives `catchUpCommitGe` from its last state's commit. -/
theorem catchUpRelR_commitGe {σ0 σ' : StorContents} {a b : WalAbs} {i : Nat} (h : catchUpRelR σ0 σ' a b)
    (hc : σ'.b ≤ i ∧ i ≤ σ'.commit) : catchUpCommitGe b i := by
  obtain ⟨md, H, m, X, hX, -, rfl⟩ := h
  intro md' H' m' σ he hl
  cases he
  have : (H ++ X).getLast? = some σ' := by rcases hX with rfl | rfl | rfl <;> simp [List.getLast?_append]
  rw [this] at hl; cases hl; exact hc

end real

end Skel
end etcd_dist
end EtcdGrove
end Perennial
