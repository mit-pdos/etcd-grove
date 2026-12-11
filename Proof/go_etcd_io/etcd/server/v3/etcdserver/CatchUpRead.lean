/- Lean-first (no Rocq counterpart).

# The WAL after `catchUpWithBackend` (4(b), coordinator-E #84 7594968835; design `/shared/tmp/ps2/s0/4b-design.md` §3.1)

`catchUpWithBackend` (etcd fork `94728676f`, `server/etcdserver/bootstrap.go:759-819`) runs after the restart's read
`σ` of the history `Hs` and its `RecordSnapshotDrop` (`bootstrap.go:853-854`: the history is then `walRestartHist Hs`).
When the backend's consistent index `ci` is above the WAL's commit (`σ.commit < ci`), it writes, with the hard state
`st := catchUpHS σ.hs ci ciTerm rt`:

* case (A), Go's `inLog` (`bootstrap.go:773-776`; `catchUpInLogσ`): `Save(st, nil)` and `Sync` (`:791-799`), so the
  read is `σ` with the hard state `st`;
* case (B), otherwise: `SaveSnapshot{ci, ciTerm, cs}`, `Save(st, nil)`, `Sync`, `Close` and the reopen
  `openWALFromSnapshot(cfg, {ci, ciTerm, cs})` (`:800-818`), so the read is the snapshot `(ci, ciTerm)` with no entry.

`catchUpRes` is that read and history, `catchUpRel` the restart's continuation point (unchanged when the backend is not
ahead). The lemmas: the read (`catchUpRes_read`), the reopen's drop record is not pending (`catchUpRes_restartHist`, so
case (B)'s second `RecordSnapshotDrop` writes nothing), the read's facts (`catchUpRes_facts`), the history's facts
(`catchUpRes_hist`, `catchUp_filesFactsC`) and the not-ahead case (`catchUpRel_le`). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Proof.go_etcd_io.etcd.server.v3.storage.WalCatchupPrefix

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **Go's `inLog` over the WAL's read `σ`** (`bootstrap.go:773-776`: the entries are not empty, `snapi < ci ≤` the last
entry's index, and the entry at `ci` has the term `t`; `σ.b` is the snapshot's index `snapi` and `σ.last` the last
entry's, `walReadFacts`). -/
def catchUpInLogσ (σ : StorContents) (ci : Nat) (t : w64) : Prop :=
  σ.b < ci ∧ ci ≤ σ.last ∧ (σ.ents[ci - σ.b - 1]?).map (·.Term') = some t

/-- **Case (B)'s snapshot record's metadata** (`bootstrap.go:801`: `walpb.Snapshot{Index: ci, Term: ciTerm, ConfState:
&cs}`). -/
def catchUpMeta (cs : ConfStateM) (ci t : w64) : SnapshotMetadataM := SnapshotMetadataM.mk cs ci t

open Classical in
/-- **The WAL after catch-up**: the read the restart continues from and its history (the restart's drop record
applied). (A) one `Save(st, nil)`; (B) `SaveSnapshot` and `Save(st, nil)`, then the reopen's read (the snapshot record
`(ci, t)`, no entry: `walRead_snoc_snap_save`). `al`: whether the record's conf state's `AutoLeave` pointer is set. -/
def catchUpRes (σ : StorContents) (Hs : WalHist) (ci t rt : w64) (cs : ConfStateM) (al : Bool) :
    StorContents × WalHist :=
  if catchUpInLogσ σ (uint.nat ci) t then
    ({ σ with hs := catchUpHS σ.hs ci t rt },
      walRestartHist Hs ++ [WalOpG.save (catchUpHS σ.hs ci t rt) []])
  else
    (⟨catchUpHS σ.hs ci t rt, some (SnapshotM.mk [] (catchUpMeta cs ci t)), entryID.mk t ci, []⟩,
      walRestartHist Hs ++ [WalOpG.snap (catchUpMeta cs ci t) al, WalOpG.save (catchUpHS σ.hs ci t rt) []])

/-- **The restart's continuation point** (`σ'`, `Hs'`) after `catchUpWithBackend` at the backend's index `i`, term `t`
and data `D`: unchanged when the backend is not ahead (`bootstrap.go:761-763`), else `catchUpRes` at the raft term the
backend saved with `i` (`:768-771`; nonzero, R6-2 #84 7599775724: its certificate is the hook's) and a conf state `buildConfStateFromV3store` builds from `D` (`:800`). -/
def catchUpRel (σ : StorContents) (Hs : WalHist) (i t : w64) (D : backend.Data) (σ' : StorContents)
    (Hs' : WalHist) : Prop :=
  (uint.nat i ≤ σ.commit ∧ σ' = σ ∧ Hs' = Hs) ∨
  (σ.commit < uint.nat i ∧ ∃ (rt : w64) (cs : ConfStateM) (al : Bool), rt ≠ W64 0 ∧
    v3ConfStateIs D cs ∧ (σ', Hs') = catchUpRes σ Hs i t rt cs al)

/-- `catchUpHS`'s commit is `ci`. -/
theorem catchUpHS_commit (hs : HardStateM) (ci t rt : w64) : (catchUpHS hs ci t rt).Commit' = ci := by
  unfold catchUpHS
  dsimp only
  generalize (if uint.nat t < uint.nat rt then rt else t) = T
  split <;> rfl

/-- `catchUpHS` above a commit is not the empty hard state. -/
theorem catchUpHS_ne (hs : HardStateM) (ci t rt : w64) (h : 0 < uint.nat ci) :
    ¬ ((catchUpHS hs ci t rt).Term' = W64 0 ∧ (catchUpHS hs ci t rt).Vote' = W64 0 ∧
      (catchUpHS hs ci t rt).Commit' = W64 0) := by
  rintro ⟨-, -, h0⟩
  rw [catchUpHS_commit] at h0
  rw [h0] at h; simp at h

/-- **Not ahead: nothing changes** (every current caller's statement). -/
theorem catchUpRel_le {σ : StorContents} {Hs : WalHist} {i t : w64} {D : backend.Data} {σ' : StorContents}
    {Hs' : WalHist} (hle : uint.nat i ≤ σ.commit) (h : catchUpRel σ Hs i t D σ' Hs') : σ' = σ ∧ Hs' = Hs := by
  rcases h with ⟨-, h1, h2⟩ | ⟨hlt, -⟩
  · exact ⟨h1, h2⟩
  · omega

/-- The last saved hard state after the restart's drop record is the read's. -/
theorem catchUp_lastHS_restart {σ : StorContents} {Hs : WalHist} (hr : walRead Hs = some σ) :
    walLastHS (walRestartHist Hs) = σ.hs := by
  rw [walRead_hs hr]
  unfold walRestartHist; split
  · exact walLastHS_snoc_drop _ _
  · rfl

/-- **The read after catch-up** (both cases): `walRead_snoc_save_above` in case (A), `walRead_snoc_snap_save` in case
(B), past the restart's drop record (`walRead_restartHist`), which leaves no live snapshot record above the commit
(`walNoDangling_restartHist`). -/
theorem catchUpRes_read {σ : StorContents} {Hs : WalHist} {ci t rt : w64} {cs : ConfStateM} {al : Bool}
    (hr : walRead Hs = some σ) (hm : walCommitMono Hs) (hc : σ.commit < uint.nat ci) :
    walRead (catchUpRes σ Hs ci t rt cs al).2 = some (catchUpRes σ Hs ci t rt cs al).1 := by
  have hR : walRead (walRestartHist Hs) = some σ := by rw [walRead_restartHist]; exact hr
  have hL := catchUp_lastHS_restart hr
  have hlive := walNoDangling_restartHist hm
  have hc' : uint.nat (walLastHS (walRestartHist Hs)).Commit' < uint.nat ci := by
    rw [hL]; exact hc
  unfold catchUpRes
  split
  · exact walRead_snoc_save_above _ _ σ hR (by rw [catchUpHS_commit]; omega)
      (catchUpHS_ne _ _ _ _ (by omega)) hlive
  · exact walRead_snoc_snap_save _ (catchUpMeta cs ci t) al _ σ hR hc' (catchUpHS_commit _ _ _ _) hlive

/-- **The restart's drop record of a history and records after it that leave no snapshot record above the new commit
leave no drop pending.** -/
theorem walNeedsDrop_restart_append (Hs T : WalHist)
    (hT : walNoDrop T)
    (hTs : ∀ m al, WalOpG.snap m al ∈ T →
      uint.nat m.Index' ≤ uint.nat (walLastHS (walRestartHist Hs ++ T)).Commit')
    (hc : uint.nat (walLastHS Hs).Commit' ≤ uint.nat (walLastHS (walRestartHist Hs ++ T)).Commit') :
    walNeedsDrop (walRestartHist Hs ++ T) = false := by
  unfold walNeedsDrop walNeedsDropFrom
  generalize walLastHS (walRestartHist Hs ++ T) = C at hTs hc ⊢
  rw [List.drop_zero, List.reverse_append, List.takeWhile_append_of_pos, List.any_append, Bool.or_eq_false_iff]
  rotate_left
  · intro o ho
    cases o with
    | drop h => exact absurd (List.mem_reverse.1 ho) (hT h)
    | save _ _ => rfl
    | snap _ _ => rfl
  constructor
  · rw [List.any_eq_false]
    intro o ho
    cases o with
    | snap m al =>
      have := hTs m al (List.mem_reverse.1 ho)
      simp only [decide_eq_true_eq]; omega
    | save _ _ => simp
    | drop _ => simp
  · unfold walRestartHist
    split
    · next hn =>
      simp
    · next hn =>
      have h0 : walNeedsDropFrom Hs 0 = false := by simpa [walNeedsDrop] using hn
      unfold walNeedsDropFrom at h0
      rw [List.drop_zero, List.any_eq_false] at h0
      rw [List.any_eq_false]
      intro o ho
      have := h0 o ho
      cases o with
      | snap m al =>
        simp only [decide_eq_true_eq] at this ⊢; omega
      | save _ _ => simp
      | drop _ => simp

/-- **(Q6) The reopen's drop record is not pending after catch-up**: `walRestartHist Hs' = Hs'`, so case (B)'s second
`RecordSnapshotDrop` (`bootstrap.go:853-854`, in `openWALFromSnapshot`) writes nothing, and a graceful or crash read of
`Hs'` is the restart's. The reader agrees with Go that a snapshot record the first restart dropped stays dropped once
the commit passes it: Go's `SnapDropType` "must stay dropped when a later commit reaches its index" (fork `94728676f`,
`server/storage/wal/wal.go:44-50`; `bootstrap.go:853`, "The snapshot records above the commit the restart left out
stay out"), and `walLive` drops it by the drop record's own commit (`walDropsAfter`), which a later `Save` does not
change; catch-up's own snapshot record is at the new commit `ci`, and the records after the last drop record are at or
below the old commit (else the first restart would have written one). -/
theorem catchUpRes_restartHist {σ : StorContents} {Hs : WalHist} {ci t rt : w64} {cs : ConfStateM} {al : Bool}
    (hr : walRead Hs = some σ) (hc : σ.commit < uint.nat ci) :
    walRestartHist (catchUpRes σ Hs ci t rt cs al).2 = (catchUpRes σ Hs ci t rt cs al).2 := by
  have hne := catchUpHS_ne σ.hs ci t rt (by omega)
  have hσ := walRead_hs hr
  have hlast : ∀ T : WalHist, walLastHS (walRestartHist Hs ++ T ++ [WalOpG.save (catchUpHS σ.hs ci t rt) []]) =
      catchUpHS σ.hs ci t rt := by
    intro T
    rw [walLastHS_snoc_saveP]; unfold phsNext; exact if_neg hne
  have hcl : uint.nat (walLastHS Hs).Commit' ≤ uint.nat ci := by
    rw [← hσ]; exact Nat.le_of_lt hc
  unfold catchUpRes
  split
  · have hN : walNeedsDrop (walRestartHist Hs ++ [WalOpG.save (catchUpHS σ.hs ci t rt) []]) = false := by
      refine walNeedsDrop_restart_append Hs _ (by intro h hm; simp at hm) (by simp) ?_
      have := hlast []
      rw [List.append_nil] at this
      rw [this, catchUpHS_commit]; exact hcl
    unfold walRestartHist at hN ⊢
    simp only [hN, Bool.false_eq_true, ↓reduceIte]
  · have hN : walNeedsDrop (walRestartHist Hs ++
        [WalOpG.snap (catchUpMeta cs ci t) al, WalOpG.save (catchUpHS σ.hs ci t rt) []]) = false := by
      have e : walRestartHist Hs ++
          [WalOpG.snap (catchUpMeta cs ci t) al, WalOpG.save (catchUpHS σ.hs ci t rt) []] =
          walRestartHist Hs ++ [WalOpG.snap (catchUpMeta cs ci t) al] ++
            [WalOpG.save (catchUpHS σ.hs ci t rt) []] := by simp
      refine walNeedsDrop_restart_append Hs _ (by intro h hm; simp at hm) ?_ ?_
      · intro m al' hm
        simp only [List.mem_cons, WalOpG.snap.injEq, reduceCtorEq, List.mem_nil_iff, or_false] at hm
        rw [e, hlast, catchUpHS_commit, hm.1]; exact Nat.le_refl _
      · rw [e, hlast, catchUpHS_commit]; exact hcl
    unfold walRestartHist at hN ⊢
    simp only [hN, Bool.false_eq_true, ↓reduceIte]

/-- **The read after catch-up meets I1-I4 and is kept at `ci`**: its base at or below `ci`, its commit `ci`. Case (B)
needs `ci` within the index bound (`hci`: an applied index is a committed one, `isCommittedLogLb_small`); in case (A)
`ci` is within the log. -/
theorem catchUpRes_facts {σ : StorContents} {Hs : WalHist} {ci t rt : w64} {cs : ConfStateM} {al : Bool}
    (hf : walReadFacts σ) (hc : σ.commit < uint.nat ci) (hci : uint.nat ci ≤ 2 ^ 61 - 1) :
    walReadFacts (catchUpRes σ Hs ci t rt cs al).1 ∧ (catchUpRes σ Hs ci t rt cs al).1.b ≤ uint.nat ci ∧
      (catchUpRes σ Hs ci t rt cs al).1.commit = uint.nat ci := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hcm : uint.nat (catchUpHS σ.hs ci t rt).Commit' = uint.nat ci := by rw [catchUpHS_commit]
  unfold catchUpRes
  split
  · next hin =>
    obtain ⟨-, hle, -⟩ := hin
    refine ⟨⟨h1, h2, ?_, ?_, h5⟩, ?_, ?_⟩
    · simp only [StorContents.commit, StorContents.b] at h3 hc ⊢; rw [hcm]; omega
    · simp only [StorContents.commit, StorContents.last, StorContents.b] at hle ⊢; rw [hcm]; exact hle
    · simp only [StorContents.commit, StorContents.b] at h3 hc ⊢; omega
    · simp only [StorContents.commit]; exact hcm
  · refine ⟨⟨fun j e he => by simp at he, ?_, ?_, ?_, Or.inr ⟨catchUpMeta cs ci t, rfl, rfl⟩⟩, ?_, ?_⟩
    · simp only [StorContents.last, StorContents.b, List.length_nil, Nat.add_zero]; exact hci
    · simp only [StorContents.commit, StorContents.b]; rw [hcm]; omega
    · simp only [StorContents.commit, StorContents.last, StorContents.b, List.length_nil, Nat.add_zero]
      rw [hcm]; omega
    · simp only [StorContents.b]; exact Nat.le_refl _
    · simp only [StorContents.commit]; exact hcm

/-- **The kept records after records appended to a history with no dangling snapshot record**: the old ones (none
above the old commit, `walNoDangling`, so a raised commit keeps the same) then the new ones (no drop record, every
snapshot record at or below the new commit). -/
theorem catchUp_kept (A o : WalHist) (hd : walNoDangling A)
    (hcA : uint.nat (walLastHS A).Commit' ≤ uint.nat (walLastHS (A ++ o)).Commit')
    (hnd : walNoDrop o)
    (hos : ∀ m al, WalOpG.snap m al ∈ o → uint.nat m.Index' ≤ uint.nat (walLastHS (A ++ o)).Commit') :
    (walLive (A ++ o)).filter (walKeep (uint.nat (walLastHS (A ++ o)).Commit')) =
      (walLive A).filter (walKeep (uint.nat (walLastHS A).Commit')) ++ o := by
  generalize hC : uint.nat (walLastHS (A ++ o)).Commit' = c at hcA hos ⊢
  rw [walLive_append_noDrop A hnd, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro x hx
    cases x with
    | snap m al =>
      have := hd m al hx
      simp only [walKeep]
      rw [decide_eq_true (by omega), decide_eq_true this]
    | save _ _ => rfl
    | drop _ => rfl
  · rw [List.filter_eq_self]
    intro x hx
    cases x with
    | snap m al => simp only [walKeep, decide_eq_true_eq]; exact hos m al hx
    | save _ _ => rfl
    | drop h => exact absurd hx (hnd h)

/-- **`walCommitLe` across appended records the reader keeps as they are**, given every prefix of their fold from the
old read within its last index. -/
theorem catchUp_commitLe {A o : WalHist} {σ : StorContents} (hRA : walRead A = some σ) (hclA : walCommitLe A)
    (hk : (walLive (A ++ o)).filter (walKeep (uint.nat (walLastHS (A ++ o)).Commit')) =
      (walLive A).filter (walKeep (uint.nat (walLastHS A).Commit')) ++ o)
    (hpre : ∀ (n : Nat) (d : Bool) (τ : StorContents), walFoldChkFrom σ (o.take n) d = some τ →
      τ.commit ≤ τ.last) :
    walCommitLe (A ++ o) := by
  have hRA' := hRA
  unfold walRead at hRA'
  unfold walCommitLe at hclA ⊢
  rw [hk]
  generalize (walLive A).filter (walKeep (uint.nat (walLastHS A).Commit')) = L at hRA' hclA
  obtain ⟨d', hD⟩ := walFoldChkD_of_from hRA'
  intro n τ hn
  by_cases hnl : n ≤ L.length
  · rw [List.take_append_of_le_length hnl] at hn
    exact hclA n τ hn
  · rw [List.take_append, List.take_of_length_le (by omega), walFoldChkFrom_append, hD,
      Option.bind_some] at hn
    exact hpre _ _ _ hn

/-- `walIdxLe` of an append, from its parts'. -/
theorem catchUp_idxLe_append {B : Nat} {A o : WalHist} (hA : walIdxLe B A)
    (hs : ∀ hs es, WalOpG.save hs es ∈ o → es = []) (hm : ∀ m al, WalOpG.snap m al ∈ o → uint.nat m.Index' ≤ B) :
    walIdxLe B (A ++ o) := by
  refine ⟨fun h es e ho he => ?_, fun m al ho => ?_⟩
  · rcases List.mem_append.1 ho with ho | ho
    · exact hA.1 h es e ho he
    · rw [hs h es ho] at he; simp at he
  · rcases List.mem_append.1 ho with ho | ho
    · exact hA.2 m al ho
    · exact hm m al ho

/-- **The history after catch-up keeps the files' history conditions**: the read's commit within its last index
(`walCommitLe`), the commits monotone (`walCommitMono`) and the index bound (`walIdxLe`). -/
theorem catchUpRes_hist {σ : StorContents} {Hs : WalHist} {ci t rt : w64} {cs : ConfStateM} {al : Bool}
    (hr : walRead Hs = some σ) (hf : walReadFacts σ) (hcl : walCommitLe Hs) (hm : walCommitMono Hs)
    (hidx : walIdxLe (2 ^ 61 - 1) Hs) (hc : σ.commit < uint.nat ci) (hci : uint.nat ci ≤ 2 ^ 61 - 1) :
    walCommitLe (catchUpRes σ Hs ci t rt cs al).2 ∧ walCommitMono (catchUpRes σ Hs ci t rt cs al).2 ∧
      walIdxLe (2 ^ 61 - 1) (catchUpRes σ Hs ci t rt cs al).2 := by
  have hR : walRead (walRestartHist Hs) = some σ := by rw [walRead_restartHist]; exact hr
  have hL := catchUp_lastHS_restart hr
  have hmR := walCommitMono_restartHist hm
  have hclR := (walCommitLe_restartHist Hs).2 hcl
  have hidxR := (walIdxLe_restartHist (B := 2 ^ 61 - 1)).2 hidx
  have hne := catchUpHS_ne σ.hs ci t rt (by omega)
  have hlive := walNoDangling_restartHist hm
  have hcσ : uint.nat σ.hs.Commit' < uint.nat ci := hc
  have hsle : σ.commit ≤ σ.last := hf.2.2.2.1
  have hLs : ∀ A : WalHist, walLastHS (A ++ [WalOpG.save (catchUpHS σ.hs ci t rt) []]) = catchUpHS σ.hs ci t rt := by
    intro A; rw [walLastHS_snoc_saveP]; unfold phsNext; exact if_neg hne
  have hcm : uint.nat (catchUpHS σ.hs ci t rt).Commit' = uint.nat ci := by rw [catchUpHS_commit]
  unfold catchUpRes
  split
  · next hin =>
    obtain ⟨-, hle, -⟩ := hin
    refine ⟨?_, ?_, ?_⟩
    · refine catchUp_commitLe hR hclR (catchUp_kept _ _ hlive (by rw [hL, hLs, hcm]; omega)
        (by intro h hm'; simp at hm') (by intro m al' hm'; simp at hm')) ?_
      intro n d τ h
      cases n with
      | zero =>
        simp only [List.take_zero, walFoldChkFrom, Option.some.injEq] at h
        subst h; exact hsle
      | succ n =>
        simp only [List.take_succ_cons, List.take_nil, walFoldChkFrom, List.foldlM_nil, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [StorContents.commit, StorContents.last, StorContents.b] at hle ⊢
        unfold phsNext; rw [if_neg hne, hcm]; exact hle
    · refine walCommitMono_snoc_save hmR ?_
      rw [hL]; unfold phsNext; rw [if_neg hne, hcm]; omega
    · exact catchUp_idxLe_append hidxR (by intro h es ho; simp at ho; exact ho.2)
        (by intro m al' ho; simp at ho)
  · have e : walRestartHist Hs ++
        [WalOpG.snap (catchUpMeta cs ci t) al, WalOpG.save (catchUpHS σ.hs ci t rt) []] =
        walRestartHist Hs ++ [WalOpG.snap (catchUpMeta cs ci t) al] ++
          [WalOpG.save (catchUpHS σ.hs ci t rt) []] := by simp
    have hb : σ.b ≤ σ.commit := hf.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · refine catchUp_commitLe hR hclR (catchUp_kept _ _ hlive (by rw [e, hL, hLs, hcm]; omega)
        (by intro h hm'; simp at hm') ?_) ?_
      · intro m al' hm'
        simp only [List.mem_cons, WalOpG.snap.injEq, reduceCtorEq, List.mem_nil_iff, or_false] at hm'
        rw [e, hLs, hcm, hm'.1]; exact Nat.le_refl _
      intro n d τ h
      have hss : walSaveSnap σ (catchUpMeta cs ci t) =
          { σ with base := entryID.mk t ci, snap := some (SnapshotM.mk [] (catchUpMeta cs ci t)), ents := [] } := by
        unfold walSaveSnap
        rw [if_neg (by simp only [catchUpMeta]; omega), if_neg (by simp only [catchUpMeta]; omega)]
        rfl
      match n with
      | 0 =>
        simp only [List.take_zero, walFoldChkFrom, Option.some.injEq] at h
        subst h; exact hsle
      | 1 =>
        simp only [List.take_succ_cons, List.take_zero, walFoldChkFrom, Option.some.injEq] at h
        subst h; rw [hss]
        simp only [StorContents.commit, StorContents.last, StorContents.b, List.length_nil, Nat.add_zero]
        omega
      | n + 2 =>
        simp only [List.take_succ_cons, List.take_nil, walFoldChkFrom, List.foldlM_nil, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h; rw [hss]
        simp only [StorContents.commit, StorContents.last, StorContents.b, List.length_nil, Nat.add_zero]
        unfold phsNext; rw [if_neg hne, hcm]; exact Nat.le_refl _
    · rw [e]
      refine walCommitMono_snoc_save (walCommitMono_snoc_snap _ _ hmR) ?_
      rw [walLastHS_snoc_snapP, hL]; unfold phsNext; rw [if_neg hne, hcm]; omega
    · exact catchUp_idxLe_append hidxR (by intro h es ho; simp at ho; exact ho.2)
        (by intro m al' ho; simp only [List.mem_cons, WalOpG.snap.injEq, reduceCtorEq, List.mem_nil_iff,
          or_false] at ho; rw [ho.1]; exact hci)

/-- The server's view of records with no entries appended. -/
theorem walSrvHist_append_noEnts (H : List (WalOpG WalEnt)) (T : WalHist)
    (hT : ∀ h es, WalOpG.save h es ∈ T → es = []) :
    walSrvHist (H ++ T.map WalOpG.toRaw) = walSrvHist H ++ T := by
  unfold walSrvHist
  simp only [List.map_append, List.map_map]
  congr 1
  refine (List.map_congr_left ?_).trans (List.map_id T)
  intro o ho
  cases o with
  | save h es => rw [hT h es ho]; rfl
  | snap _ _ => rfl
  | drop _ => rfl

/-- Records with no entries keep the entries sized. -/
theorem walEntsSized_append_noEnts {H : List (WalOpG WalEnt)} (h : walEntsSized H) (T : WalHist)
    (hT : ∀ h es, WalOpG.save h es ∈ T → es = []) :
    walEntsSized (H ++ T.map WalOpG.toRaw) := by
  intro hs es hm e he
  rw [List.map_append, List.map_map, List.mem_append] at hm
  rcases hm with hm | hm
  · exact h hs es hm e he
  · have e1 : T.map (WalOpG.toM ∘ WalOpG.toRaw) = T := by
      refine (List.map_congr_left fun o _ => ?_).trans (List.map_id T)
      exact WalOpG.toM_toRaw o
    rw [e1] at hm
    rw [hT hs es hm] at he; simp at he

/-- **The files' facts after catch-up** (`walFilesFactsC` at `(σ', Hs')`, the bootfix-m5 to-do, design Round 5): the
history conditions (`catchUpRes_hist`), the read (`catchUpRes_read`), and the disk `d'`'s server view, metadata, flag
and sized entries, which the caller's writes give (`walSrvHist_append_noEnts`, `walEntsSized_append_noEnts` for
catch-up's records). -/
theorem catchUp_filesFactsC {id cid : w64} {σ : StorContents} {Hs : WalHist} {d d' : WalDur} {ci t rt : w64}
    {cs : ConfStateM} {al : Bool}
    (hf : walFilesFactsC id cid σ Hs d) (hrf : walReadFacts σ) (hc : σ.commit < uint.nat ci)
    (hci : uint.nat ci ≤ 2 ^ 61 - 1)
    (hH : walSrvHist d'.H = (catchUpRes σ Hs ci t rt cs al).2) (hmd : d'.metadata = d.metadata)
    (hsz : d'.sized = d.sized) (hes : walEntsSized d'.H) :
    walFilesFactsC id cid (catchUpRes σ Hs ci t rt cs al).1 (catchUpRes σ Hs ci t rt cs al).2 d' := by
  obtain ⟨-, hr, hcl, hm, hidx, hmeta, hsized, -⟩ := hf
  obtain ⟨h1, h2, h3⟩ := catchUpRes_hist (cs := cs) (al := al) (rt := rt) (t := t) hr hrf hcl hm hidx hc hci
  exact ⟨hH, catchUpRes_read hr hm hc, h1, h2, h3, hmd.trans hmeta, hsz.trans hsized, hes⟩

end pure

end EtcdGrove
end Perennial
