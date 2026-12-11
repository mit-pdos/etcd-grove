/- Lean-first (no Rocq counterpart).

# (1′) A WAL history's saved commit covers the bootstrap log once it holds a `Save` (d4 hSC, boot1p, 2026-12-11)

The history-level carrier of the restart's `bootLen ≤ σ.commit` (`SCAFFOLD.md`'s S0b, `notes/hsc-laws.md`'s Q3 row
"(1′) `bootLen ≤ c0`"): `walBootSaved b Hs`, every prefix of `Hs` holding a `Save` record has its last saved hard
state's commit at least `b`. Prefix-closed (`walBootSaved_take`: a crash keeps a prefix), kept by a `Save` whose
cumulative hard state (`phsNext`, `prevHardSt`) commits at least `b` (`walBootSaved_snoc_save`: the raft loop's
`Save`, `raft.go:276`, at a `Ready` whose after-state commits past the bootstrap log, raft's (T-b)
`readyEnterAt_bootCommit.law`) and by any other record (`walBootSaved_snoc_snap`/`_drop`, `walBootSaved_restartHist`).
Its payoff: a history with a `Save` reads with `b ≤ σ.commit` (`walBootSaved_read`). Catch-up's two `Save`s
(`bootstrap.go:816`, `:829` at etcd `ffcd2bf6e`) commit `ci` above the WAL's commit, so they keep it
(`walBootSaved_catchUpA`/`_catchUpB`).

Go (etcd fork `ffcd2bf6e`): every record with a hard state a member's WAL gets is the raft loop's `Save(rd.HardState,
rd.Entries)` (`server/etcdserver/raft.go:276`) or catch-up's `Save(st, nil)` with `st.Commit = ci > wal.st.Commit`
(`bootstrap.go:784`, `:801`, `:816`, `:829`); `Create`'s `SaveSnapshot` (index 0) and `AppendAndCommitEntries`'
`Save(&HardState{}, ents)` (`bootstrap.go:959`, `ForceNewCluster` only) write no state record. The first `Ready` of a
node `StartNode` bootstrapped commits the bootstrap log (raft `bootstrap.go`'s `committed = len(ents)`) and raft's
commit never decreases, so the `prevHardSt` after each `Ready` commits at least `bootLen`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **`H` holds a `Save` record** (of any hard state, any entries). -/
def walHasSave (H : WalHist) : Prop := ∃ (h : HardStateM) (es : List EntryM), WalOpG.save h es ∈ H

/-- **Every prefix of `H` holding a `Save` has its last saved hard state's commit at least `b`** (see the file
header). -/
def walBootSaved (b : Nat) (H : WalHist) : Prop :=
  ∀ j, j ≤ H.length → walHasSave (H.take j) → b ≤ uint.nat (walLastHS (H.take j)).Commit'

theorem walBootSaved_nil (b : Nat) : walBootSaved b [] := by
  intro j _ ⟨h, es, hm⟩
  simp at hm

/-- Prefix-closed: a crash's prefix keeps it. -/
theorem walBootSaved_take {b : Nat} {H : WalHist} (hb : walBootSaved b H) (k : Nat) :
    walBootSaved b (H.take k) := by
  intro j hj hs
  have hjk : j ≤ k := by simp [List.length_take] at hj; omega
  have e : (H.take k).take j = H.take j := by rw [List.take_take, Nat.min_eq_left hjk]
  rw [e] at hs ⊢
  exact hb j (by simp [List.length_take] at hj; omega) hs

/-- The prefixes of `H ++ [o]` up to `|H|` are `H`'s. -/
theorem walBootSaved_snoc_old {b : Nat} {H : WalHist} {o : WalOp} (hb : walBootSaved b H) :
    ∀ j, j ≤ H.length → walHasSave ((H ++ [o]).take j) →
      b ≤ uint.nat (walLastHS ((H ++ [o]).take j)).Commit' := by
  intro j hj hs
  rw [List.take_append_of_le_length hj] at hs ⊢
  exact hb j hj hs

/-- **A `Save` whose cumulative hard state commits at least `b` keeps it** (the raft loop's, at (T-b)). -/
theorem walBootSaved_snoc_save {b : Nat} {H : WalHist} {h : HardStateM} {es : List EntryM}
    (hb : walBootSaved b H) (hc : b ≤ uint.nat (phsNext (walLastHS H) h).Commit') :
    walBootSaved b (H ++ [WalOpG.save h es]) := by
  intro j hj hs
  by_cases hjH : j ≤ H.length
  · exact walBootSaved_snoc_old hb j hjH hs
  · have e : j = H.length + 1 := by simp at hj; omega
    subst e
    rw [List.take_of_length_le (by simp), walLastHS_snoc_saveP]
    exact hc

/-- A record that is not a `Save` adds no `Save`. -/
theorem walHasSave_snoc_nonSave {H : WalHist} {o : WalOp} (ho : ∀ h es, o ≠ WalOpG.save h es)
    (hs : walHasSave (H ++ [o])) : walHasSave H := by
  obtain ⟨h, es, hm⟩ := hs
  rcases List.mem_append.1 hm with hm | hm
  · exact ⟨h, es, hm⟩
  · simp only [List.mem_singleton] at hm
    exact absurd hm.symm (ho h es)

/-- **A record that is not a `Save` and keeps the last saved hard state keeps it.** -/
theorem walBootSaved_snoc_keep {b : Nat} {H : WalHist} {o : WalOp} (hb : walBootSaved b H)
    (ho : ∀ h es, o ≠ WalOpG.save h es) (hl : walLastHS (H ++ [o]) = walLastHS H) :
    walBootSaved b (H ++ [o]) := by
  intro j hj hs
  by_cases hjH : j ≤ H.length
  · exact walBootSaved_snoc_old hb j hjH hs
  · have e : j = H.length + 1 := by simp at hj; omega
    subst e
    rw [List.take_of_length_le (by simp)] at hs ⊢
    rw [hl]
    have := hb H.length (Nat.le_refl _) (by rw [List.take_length]; exact walHasSave_snoc_nonSave ho hs)
    rw [List.take_length] at this
    exact this

/-- A snapshot record keeps it. -/
theorem walBootSaved_snoc_snap {b : Nat} {H : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (hb : walBootSaved b H) : walBootSaved b (H ++ [WalOpG.snap m al]) :=
  walBootSaved_snoc_keep hb (fun _ _ h => by cases h) (walLastHS_snoc_snapP H m al)

/-- A drop record keeps it. -/
theorem walBootSaved_snoc_drop {b : Nat} {H : WalHist} {hd : HardStateM}
    (hb : walBootSaved b H) : walBootSaved b (H ++ [WalOpG.drop hd]) := by
  refine walBootSaved_snoc_keep hb (fun _ _ h => by cases h) ?_
  rw [walLastHS_eq, walLastHS_eq, List.foldl_append]; rfl

/-- The restart's drop record keeps it (`bootstrap.go`'s `RecordSnapshotDrop`). -/
theorem walBootSaved_restartHist {b : Nat} {H : WalHist} (hb : walBootSaved b H) :
    walBootSaved b (walRestartHist H) := by
  unfold walRestartHist
  split
  · exact walBootSaved_snoc_drop hb
  · exact hb

/-- **The payoff**: a history holding a `Save` reads with its commit at least `b` (the restart's
`bootLen ≤ σ.commit`). -/
theorem walBootSaved_read {b : Nat} {H : WalHist} {σ : StorContents} (hb : walBootSaved b H)
    (hs : walHasSave H) (hr : walRead H = some σ) : b ≤ σ.commit := by
  have := hb H.length (Nat.le_refl _) (by rw [List.take_length]; exact hs)
  rw [List.take_length] at this
  unfold StorContents.commit
  rw [walRead_hs hr]
  exact this

/-- A `Save` record makes a `Save`. -/
theorem walHasSave_snoc_save (H : WalHist) (h : HardStateM) (es : List EntryM) :
    walHasSave (H ++ [WalOpG.save h es]) :=
  ⟨h, es, List.mem_append_right _ (List.mem_singleton_self _)⟩

theorem walHasSave_append_left {H : WalHist} (H' : WalHist) (hs : walHasSave H) : walHasSave (H ++ H') := by
  obtain ⟨h, es, hm⟩ := hs
  exact ⟨h, es, List.mem_append_left _ hm⟩

/-- A `Save` of a hard state committing above `c ≥ b`, after a history read at commit `c` with a `Save`, keeps it:
its commit is non-zero, so it is the cumulative hard state. -/
theorem walBootSaved_snoc_saveAbove {b : Nat} {H : WalHist} {σ : StorContents} {st : HardStateM} {es : List EntryM}
    (hb : walBootSaved b H) (hs : walHasSave H) (hr : walRead H = some σ)
    (hc : σ.commit < uint.nat st.Commit') :
    walBootSaved b (H ++ [WalOpG.save st es]) := by
  have hσ := walBootSaved_read hb hs hr
  refine walBootSaved_snoc_save hb ?_
  have hne : ¬ (st.Term' = W64 0 ∧ st.Vote' = W64 0 ∧ st.Commit' = W64 0) := by
    rintro ⟨-, -, h0⟩
    rw [h0] at hc
    simp at hc
  rw [phsNext_ne _ _ hne]
  omega

/-- **Catch-up's case (A)** (`bootstrap.go:816`, the WAL's log holds the backend's index): `Save(st, nil)` at the
backend's index `ci`, above the WAL's commit, keeps it. -/
theorem walBootSaved_catchUpA {b : Nat} {H : WalHist} {σ : StorContents} {st : HardStateM}
    (hb : walBootSaved b H) (hs : walHasSave H) (hr : walRead H = some σ)
    (hc : σ.commit < uint.nat st.Commit') :
    walBootSaved b (H ++ [WalOpG.save st []]) :=
  walBootSaved_snoc_saveAbove hb hs hr hc

/-- **Catch-up's case (B)** (`bootstrap.go:826`, `:829`): its snapshot record, then `Save(st, nil)` at the backend's
index `ci`, above the WAL's commit, keep it. -/
theorem walBootSaved_catchUpB {b : Nat} {H : WalHist} {σ : StorContents} {m : SnapshotMetadataM} {al : Bool}
    {st : HardStateM} (hb : walBootSaved b H) (hs : walHasSave H) (hr : walRead H = some σ)
    (hc : σ.commit < uint.nat st.Commit') :
    walBootSaved b (H ++ [WalOpG.snap m al, WalOpG.save st []]) := by
  have hb1 := walBootSaved_snoc_snap (m := m) (al := al) hb
  have hσ := walBootSaved_read hb hs hr
  have e : H ++ [WalOpG.snap m al, WalOpG.save st []] = (H ++ [WalOpG.snap m al]) ++ [WalOpG.save st []] := by
    simp
  rw [e]
  refine walBootSaved_snoc_save hb1 ?_
  have hne : ¬ (st.Term' = W64 0 ∧ st.Vote' = W64 0 ∧ st.Commit' = W64 0) := by
    rintro ⟨-, -, h0⟩
    rw [h0] at hc
    simp at hc
  rw [phsNext_ne _ _ hne]
  omega

/-! ## From a synced mark on (the crash-aware durability's form, as `CrashReadsHold`) -/

/-- **`walBootSaved` for the prefixes a crash may keep** (from the synced mark `n` on): what `rnDurInvK`'s body keeps
(a restart allocates it at `n = |Hs|` from the read alone, `walBootSavedFrom_restart`). -/
def walBootSavedFrom (b n : Nat) (H : WalHist) : Prop :=
  ∀ j, n ≤ j → j ≤ H.length → walHasSave (H.take j) → b ≤ uint.nat (walLastHS (H.take j)).Commit'

theorem walBootSaved_from {b : Nat} {H : WalHist} (hb : walBootSaved b H) (n : Nat) : walBootSavedFrom b n H :=
  fun j _ hj hs => hb j hj hs

theorem walBootSavedFrom_nil (b n : Nat) : walBootSavedFrom b n [] :=
  walBootSaved_from (walBootSaved_nil b) n

/-- A raised synced mark keeps it (the *enter*). -/
theorem walBootSavedFrom_raise {b n n' : Nat} {H : WalHist} (hb : walBootSavedFrom b n H) (hn : n ≤ n') :
    walBootSavedFrom b n' H :=
  fun j hj hjl hs => hb j (Nat.le_trans hn hj) hjl hs

/-- **A restart allocates it at its whole history** (synced to its end), from the read's commit. -/
theorem walBootSavedFrom_restart {b : Nat} {H : WalHist} {σ : StorContents} (hr : walRead H = some σ)
    (hc : walHasSave H → b ≤ σ.commit) : walBootSavedFrom b H.length H := by
  intro j hj hjl hs
  have e : j = H.length := Nat.le_antisymm hjl hj
  subst e
  rw [List.take_length] at hs ⊢
  have := hc hs
  unfold StorContents.commit at this
  rw [walRead_hs hr] at this
  exact this

/-- **The crash keeps it at the prefix it keeps** (`rnDurK_crash.law`'s post): a prefix `j` from the mark on, holding a
`Save`, reads with its commit at least `b`. -/
theorem walBootSavedFrom_crash {b n j : Nat} {H : WalHist} {σ : StorContents} (hb : walBootSavedFrom b n H)
    (hj : n ≤ j) (hjl : j ≤ H.length) (hr : walRead (H.take j) = some σ) (hs : walHasSave (H.take j)) :
    b ≤ σ.commit := by
  have := hb j hj hjl hs
  unfold StorContents.commit
  rw [walRead_hs hr]
  exact this

/-- A `Save` at a cumulative commit at least `b` keeps it (the raft loop's `Save`, `rnDurK_save.law`). -/
theorem walBootSavedFrom_snoc_save {b n : Nat} {H : WalHist} {h : HardStateM} {es : List EntryM}
    (hb : walBootSavedFrom b n H) (hc : b ≤ uint.nat (phsNext (walLastHS H) h).Commit') :
    walBootSavedFrom b n (H ++ [WalOpG.save h es]) := by
  intro j hj hjl hs
  by_cases hjH : j ≤ H.length
  · rw [List.take_append_of_le_length hjH] at hs ⊢
    exact hb j hj hjH hs
  · have e : j = H.length + 1 := by simp at hjl; omega
    subst e
    rw [List.take_of_length_le (by simp), walLastHS_snoc_saveP]
    exact hc

/-- A record that is not a `Save` and keeps the last saved hard state keeps it (`SaveSnap`, the drop record). -/
theorem walBootSavedFrom_snoc_keep {b n : Nat} {H : WalHist} {o : WalOp} (hb : walBootSavedFrom b n H)
    (hn : n ≤ H.length) (ho : ∀ h es, o ≠ WalOpG.save h es) (hl : walLastHS (H ++ [o]) = walLastHS H) :
    walBootSavedFrom b n (H ++ [o]) := by
  intro j hj hjl hs
  by_cases hjH : j ≤ H.length
  · rw [List.take_append_of_le_length hjH] at hs ⊢
    exact hb j hj hjH hs
  · have e : j = H.length + 1 := by simp at hjl; omega
    subst e
    rw [List.take_of_length_le (by simp)] at hs ⊢
    rw [hl]
    have := hb H.length hn (Nat.le_refl _)
      (by rw [List.take_length]; exact walHasSave_snoc_nonSave ho hs)
    rw [List.take_length] at this
    exact this

theorem walBootSavedFrom_snoc_snap {b n : Nat} {H : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (hb : walBootSavedFrom b n H) (hn : n ≤ H.length) : walBootSavedFrom b n (H ++ [WalOpG.snap m al]) :=
  walBootSavedFrom_snoc_keep hb hn (fun _ _ h => by cases h) (walLastHS_snoc_snapP H m al)

end pure

end EtcdGrove
end Perennial

end
