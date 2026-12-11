/- Lean-first (no Rocq counterpart).

# What a crash prefix of catch-up's writes reads (S0 lazy tie, coordinator-E #84 7581368028, 7587415329)

`catchUpWithBackend` (etcd fork `94728676f`, `bootstrap.go:759-819`, case (B): the backend's consistent index `ci`
above the WAL's commit `c0`, its entry not in the log) runs after the restart's read and its `RecordSnapshotDrop`
(`bootstrap.go:683`, `:854`), at a history `H0` with `walRead H0 = some σ`. It writes `SaveSnapshot{ci, ...}` (which
syncs on its own, `wal.go:1586-1588`), then `Save(st, nil)` with `st.Commit = ci`, then `Sync`. The prefixes made of
whole records a crash can keep past `H0` are `H0 ++ [snap ci]` and `H0 ++ [snap ci, save st []]`:

* `walRead_snoc_snap_above`: the first reads `σ` (Go: `validSnapshotEntries` keeps only the snapshot records at or
  below the last state's commit `c0`, `wal.go:1122-1130`, so the restart opens at the old snapshot);
* `walRead_snoc_snap_save`: the second reads the state catch-up returns, `⟨st, snap ci, base (ciTerm, ci), []⟩` (Go:
  the record is valid and newest, the read at it is undecided, `wal.go:740-753`, until `st`, whose commit reaches it,
  decides it, `wal.go:667-671`; the same as catch-up's own reread, `bootstrap.go:817`). Its premise `hlive` is
  `walNoDangling H` (`etcdserver/InvWalCrash.lean`), which `walNoDangling_restartHist` gives at `H0`;
* `walRead_snoc_save_above`: case (A) (`inLog`, `bootstrap.go:792-799`: only `Save(st, nil)` and `Sync`), the prefix
  `H0 ++ [save st []]` reads `σ` with the hard state `st` (M5's code step, `robust/BootFixCatchup.lean`).

The check: `/shared/tmp/ps2/s0/catchup-prefix-check.md` (proving-2, 2026-12-10).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalCrashRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section
variable [GooseExts]

/-- **Prefix P1: catch-up's snapshot record alone reads the old state** (etcd fork `94728676f`: a snapshot record
above the last state's commit is not a valid start, `validSnapshotEntries`, `wal.go:1122-1130`; `walKeep` filters it
out before the fold). -/
theorem walRead_snoc_snap_above (H : WalHist) (m : SnapshotMetadataM) (al : Bool)
    (hm : uint.nat (walLastHS H).Commit' < uint.nat m.Index') :
    walRead (H ++ [.snap m al]) = walRead H := by
  have hl : walLastHS (H ++ [WalOpG.snap m al]) = walLastHS H := by
    rw [walLastHS_eq, walLastHS_eq, List.foldl_append]; rfl
  unfold walRead
  rw [hl, walLive_snoc_snap, List.filter_append]
  simp [walKeep, Nat.not_le.mpr hm]

/-- **Prefix P2: the snapshot record and the hard state with commit `m`'s index read the post-catch-up state**
(etcd fork `94728676f`: the record at `m`'s index is valid and the newest, so the read starts there, undecided,
`wal.go:740-753`, until the state record `st` decides it, `wal.go:667-671`), given no live snapshot record above the
old commit (`hlive`, `walNoDangling H`). -/
theorem walRead_snoc_snap_save (H : WalHist) (m : SnapshotMetadataM) (al : Bool) (st : HardStateM)
    (σ : StorContents) (hr : walRead H = some σ)
    (hm : uint.nat (walLastHS H).Commit' < uint.nat m.Index')
    (hst : st.Commit' = m.Index')
    (hlive : ∀ m' al', WalOpG.snap m' al' ∈ walLive H → uint.nat m'.Index' ≤ uint.nat (walLastHS H).Commit') :
    walRead (H ++ [.snap m al, .save st []]) =
      some ⟨st, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩ := by
  have hne : ¬ (st.Term' = W64 0 ∧ st.Vote' = W64 0 ∧ st.Commit' = W64 0) := by
    rintro ⟨-, -, h0⟩
    rw [hst] at h0; rw [h0] at hm; simp at hm
  have hlast : walLastHS (H ++ [.snap m al, .save st []]) = st := by
    rw [walLastHS_eq, List.foldl_append, ← walLastHS_eq]
    simp only [List.foldl_cons, List.foldl_nil, walHsStep, phsNext, if_neg hne]
  have hσhs : σ.hs = walLastHS H := walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact hr)
  have hb := walRead_b_le_commit hr
  have hlive2 : walLive (H ++ [.snap m al, .save st []]) = walLive H ++ [.snap m al, .save st []] :=
    walLive_append_noDrop H (by intro h' hm'; simp at hm')
  have hfilt : (walLive H).filter (walKeep (uint.nat m.Index')) =
      (walLive H).filter (walKeep (uint.nat (walLastHS H).Commit')) := by
    apply List.filter_congr
    intro o ho
    cases o with
    | snap m' al' =>
      have := hlive m' al' ho
      simp only [walKeep]
      rw [decide_eq_true (by omega), decide_eq_true this]
    | save _ _ => rfl
    | drop _ => rfl
  unfold walRead at hr ⊢
  rw [hlast, hst, hlive2, List.filter_append, hfilt]
  obtain ⟨d', hD⟩ := walFoldChkD_of_from hr
  rw [walFoldChkFrom_append, hD, Option.bind_some]
  have hkeep : [WalOpG.snap m al, WalOpG.save st ([] : List EntryM)].filter (walKeep (uint.nat m.Index')) =
      [.snap m al, .save st []] := by simp [walKeep]
  rw [hkeep]
  simp only [walFoldChkFrom, List.foldlM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  have hc : σ.commit = uint.nat (walLastHS H).Commit' := by
    simp only [StorContents.commit, hσhs]
  unfold walSaveSnap
  rw [if_neg (by omega)]
  simp only [StorContents.mk.injEq, Option.some.injEq]
  refine ⟨?_, trivial, trivial, ?_⟩
  · simp only [phsNext, if_neg hne]
  · rw [if_neg (by omega)]

/-- **Case (A)'s prefix: the hard state with the raised commit reads the old records with that hard state**
(etcd fork `94728676f`, `bootstrap.go:792-799`: the WAL's log holds the backend's entry `(ci, ciTerm)`, so catch-up
writes only `Save(st, nil)` with `st.Commit = ci` and syncs; the read's records and entries are the old ones, the
state record `st` the last one, `wal.go:667-671`), given no live snapshot record above the old commit (`hlive`,
`walNoDangling H`), so that raising the commit revives none (`validSnapshotEntries`, `wal.go:1122-1130`). -/
theorem walRead_snoc_save_above (H : WalHist) (st : HardStateM) (σ : StorContents) (hr : walRead H = some σ)
    (hm : uint.nat (walLastHS H).Commit' ≤ uint.nat st.Commit')
    (hne : ¬ (st.Term' = W64 0 ∧ st.Vote' = W64 0 ∧ st.Commit' = W64 0))
    (hlive : ∀ m' al', WalOpG.snap m' al' ∈ walLive H → uint.nat m'.Index' ≤ uint.nat (walLastHS H).Commit') :
    walRead (H ++ [.save st []]) = some { σ with hs := st } := by
  have hlast : walLastHS (H ++ [.save st []]) = st := by
    rw [walLastHS_eq, List.foldl_append, ← walLastHS_eq]
    simp only [List.foldl_cons, List.foldl_nil, walHsStep, phsNext, if_neg hne]
  have hfilt : (walLive H).filter (walKeep (uint.nat st.Commit')) =
      (walLive H).filter (walKeep (uint.nat (walLastHS H).Commit')) := by
    apply List.filter_congr
    intro o ho
    cases o with
    | snap m' al' =>
      have := hlive m' al' ho
      simp only [walKeep]
      rw [decide_eq_true (by omega), decide_eq_true this]
    | save _ _ => rfl
    | drop _ => rfl
  unfold walRead at hr ⊢
  rw [hlast, walLive_snoc_save, List.filter_append, hfilt]
  obtain ⟨d', hD⟩ := walFoldChkD_of_from hr
  rw [walFoldChkFrom_append, hD, Option.bind_some]
  have hkeep : [WalOpG.save st ([] : List EntryM)].filter (walKeep (uint.nat st.Commit')) =
      [.save st []] := by simp [walKeep]
  rw [hkeep]
  simp only [walFoldChkFrom, List.foldlM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  simp only [phsNext, if_neg hne]

end

end EtcdGrove
end Perennial
