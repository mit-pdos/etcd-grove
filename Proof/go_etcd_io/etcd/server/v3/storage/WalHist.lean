/-
**What a restart reads from a WAL's history** (WAL W4a, 2026-11-11; the approved W4 Draft's §1.3,
`notes/decisions.md`, "WAL W4"). Lean-first. Trusted meaning: `walRead`, `walReadFrom` and `readEnt`
are bootstrap's restart read (`ValidSnapshotEntries`, `newestSnapshotEntry`, `Open`, `ReadAll`,
`Repair` once) as a pure function of the decoded records, at the etcd pin `94728676f`
(`server/storage/wal/wal.go`, `server/etcdserver/bootstrap.go`). Its agreement with the code is proved, not
assumed: `WAL.ReadAll.wp_proof` (`Proof/go_etcd_io/etcd/server/v3/storage/wal/WAL__ReadAll.lean`, its post
`walReadAllOk`, the `walReadAt` fold) with `walReadAllOk_walRead` (`WalReadAllPost.lean`). (The text began as the
WAL tester's Go reference, `ref.go`, checked by W0's differential runs at the earlier pin `b18c2d500`.)

A history holds only complete `Save`s: the WAL's crash leaves a prefix of whole operations (`walImgS`,
`WalNorm.lean`; the crash view `walCrashWal`), and a `Save` a crash interrupted between its entry records and its
state record is no operation of it (`ReadAll` drops entry records no record follows, wal.go:557-621). So `readEnt`
keeps the entries of every `Save` it folds, a `.save h es` with `h` empty included: a complete `Save` of entries with
the empty hard state wrote the last state after them, and `ReadAll` returns them
(`notes/axiom-review/wal-torn-save-read.md`, Go `examples/axiomcx/walreadtorn/`).

The history is over `EntryM` (`WalOp`); the extension (`GooseLang/Ext/AbsDisk/Impl.lean`) stores it
over raw entries (`WalEnt`), which `WalEnt.toM`/`EntryM.toRaw` translate (a bijection).
-/
module

public import GooseLang.Ext.AbsDisk.Impl
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section reader
variable [GooseExts]

/-- One WAL operation, over the model's entries. -/
abbrev WalOp := WalOpG EntryM

/-- **The WAL's history**: every `Save`/`SaveSnapshot` since `Create`, and (R3-38) every
`RecordSnapshotDrop` record, across restarts, in record order. A cut, `Close`, `Release` and `ReadAll` add
nothing. -/
abbrev WalHist := List WalOp

/-- A raw entry as the model's entry. -/
def _root_.Perennial.WalEnt.toM (e : WalEnt) : EntryM := EntryM.mk e.term e.index e.typ e.data

/-- The model's entry as a raw entry. -/
def EntryM.toRaw (e : EntryM) : WalEnt := ⟨e.Term', e.Index', e.Type', e.Data'⟩

theorem _root_.Perennial.WalEnt.toM_toRaw (e : EntryM) : e.toRaw.toM = e := rfl

theorem EntryM.toRaw_toM (e : WalEnt) : e.toM.toRaw = e := rfl

/-- An operation over raw entries as one over the model's. -/
def _root_.Perennial.WalOpG.toM : WalOpG WalEnt → WalOp
  | .save h es => .save h (es.map WalEnt.toM)
  | .snap m al => .snap m al
  | .drop h => .drop h

/-- An operation over the model's entries as one over raw entries. -/
def _root_.Perennial.WalOpG.toRaw : WalOp → WalOpG WalEnt
  | .save h es => .save h (es.map EntryM.toRaw)
  | .snap m al => .snap m al
  | .drop h => .drop h

theorem _root_.Perennial.WalOpG.toM_toRaw (o : WalOp) : o.toRaw.toM = o := by
  cases o <;> simp [WalOpG.toRaw, WalOpG.toM, Function.comp_def, WalEnt.toM_toRaw]

theorem _root_.Perennial.WalOpG.toRaw_toM (o : WalOpG WalEnt) : o.toM.toRaw = o := by
  cases o <;> simp [WalOpG.toRaw, WalOpG.toM, Function.comp_def, EntryM.toRaw_toM]

/-- A hard state is empty (`raft.IsEmptyHardState`; `saveState` writes no record for it). -/
def hsEmptyP (h : HardStateM) : Prop := h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0

/-- The last saved hard state (`w.state`: `MustSync`'s `prevst`; `ReadAll`'s returned state). -/
def walLastHS (H : WalHist) : HardStateM :=
  H.foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) hsZero

/-- Whether `Save(h, es)` syncs before returning, after `H` (`wal.go:1047`, `raft.MustSync`; a
cut, `:1073`, syncs too: the margin). -/
def walMustSync (H : WalHist) (h : HardStateM) (es : List EntryM) : Prop :=
  es ≠ [] ∨ (¬ hsEmptyP h ∧ (h.Vote' ≠ (walLastHS H).Vote' ∨ h.Term' ≠ (walLastHS H).Term'))

/-- `ReadAll`'s step on an entry `e` against the start index `b`, with the entries so far and the flag
`discarded` (wal.go:498-517, with the fork's fix `fff4e9f06`): at or below the start, empty, and
`discarded` off; above, at `index - b - 1`; past the end, dropped while `discarded`, else `none`
(`ErrSliceOutOfRange`). [trusted meaning] -/
def readEnt (b : Nat) (st : List EntryM × Bool) (e : EntryM) : Option (List EntryM × Bool) :=
  if uint.nat e.Index' ≤ b then some ([], false)
  else if uint.nat e.Index' - b - 1 ≤ st.1.length then
    some (st.1.take (uint.nat e.Index' - b - 1) ++ [e], st.2)
  else if st.2 then some st
  else none

/-- **`discarded` after the snapshot record `m`** (`ReadAll`'s `discarded = true` where it clears the
entries at the start record, `snap.Index > state.Commit`): set where `walSaveSnap` clears the entries;
kept by a record at the base (`ReadAll`'s other records of the start's index); off where the base moves
up without clearing (the entries above the new base are the old ones'); kept by a record below the
base (which changes nothing). [trusted meaning] -/
def walSnapDisc (σ : StorContents) (d : Bool) (m : SnapshotMetadataM) : Bool :=
  if uint.nat m.Index' < σ.b then d
  else decide (σ.commit < uint.nat m.Index') || (decide (uint.nat m.Index' = σ.b) && d)

/-- The fold from `σ` with `discarded` = `d`, checked (`walSaveSnap` as today's, WalRecs.lean).
[trusted meaning] -/
def walFoldChkFrom (σ : StorContents) (H : WalHist) (d : Bool := false) : Option StorContents :=
  match H with
  | [] => some σ
  | .snap m _ :: H => walFoldChkFrom (walSaveSnap σ m) H (walSnapDisc σ d m)
  | .save h es :: H => do
      let st ← es.foldlM (readEnt σ.b) (σ.ents, d)
      walFoldChkFrom { σ with hs := phsNext σ.hs h, ents := st.1 } H st.2
  -- (R3-38) a drop record carries no entries and no hard state for the reader (the readers fold
  -- `walLive`, without drop records; this case only makes the fold total)
  | .drop _ :: H => walFoldChkFrom σ H d

/-- Whether a restart keeps the operation: a snapshot record only at or below the commit `c`. -/
def walKeep (c : Nat) : WalOp → Bool
  | .snap m _ => uint.nat m.Index' ≤ c | .save _ _ => true | .drop _ => false

/-- (R3-38) **A later drop record drops the snapshot record `m`**: one of `R` (the records after it) whose
commit is below `m`'s index (wal.go:680, :1097 at the fork's `fc5c79be4`: kept only at `index ≤ drop.Commit`). -/
def walDropsAfter (m : SnapshotMetadataM) (R : WalHist) : Bool :=
  R.any fun o => match o with
    | .drop h => decide (uint.nat h.Commit' < uint.nat m.Index')
    | _ => false

/-- (R3-38) **The live history**: the drop records removed, and every snapshot record a later drop record
drops (`ValidSnapshotEntries`, wal.go:1092-1105; `ReadAll`'s undo of a dropped start record, :680-687, under
`walCommitMono`). [trusted meaning] -/
def walLive : WalHist → WalHist
  | [] => []
  | .drop _ :: H => walLive H
  | .snap m al :: H => if walDropsAfter m H then walLive H else .snap m al :: walLive H
  | .save h es :: H => .save h es :: walLive H

/-- **What a restart reads from a WAL whose history is `I`, nothing purged** (Scope §2.1): the
snapshot records above the last saved commit dropped, the rest folded; `none` when the read fails
(bootstrap then `Fatal`s, or returns an error). [trusted meaning] -/
def walRead (I : WalHist) : Option StorContents :=
  walFoldChkFrom walFresh ((walLive I).filter (walKeep (uint.nat (walLastHS I).Commit')))

/-- The newest snapshot record (highest index, the last of equal ones: bootstrap's
`newestSnapshotEntry` and the tester's loop). -/
def walNewest (H : WalHist) : Option SnapshotMetadataM :=
  H.foldl (fun best o => match o with
    | .snap m _ => match best with
      | none => some m
      | some b => if uint.nat b.Index' ≤ uint.nat m.Index' then some m else best
    | .save _ _ => best
    | .drop _ => best) none

/-- **… with the records before position `k ≥ 1` deleted by a purge** (W1.5's `walReadFrom`): the
newest snapshot record of the rest at or below the last commit is the start; the fold runs over the
rest from it. Correction to W1.5's Go: the fold starts from the purged prefix's hard state
(`walLastHS (I.take k)`), which the first kept file's header repeats (`cut`, S/wal.go:844-862), and
the commit is the whole history's (the same header). [trusted meaning] -/
def walReadFrom (I : WalHist) (k : Nat) : Option StorContents :=
  let c := uint.nat (walLastHS I).Commit'
  let rest := (walLive (I.drop k)).filter (walKeep c)
  match walNewest rest with
  | none => none
  | some m => walFoldChkFrom ⟨walLastHS (I.take k), some (SnapshotM.mk [] m),
      entryID.mk m.Term' m.Index', []⟩ rest

/-- The read from position `k` on (`walRead` at `k = 0`). -/
def walReadCut (I : WalHist) (k : Nat) : Option StorContents :=
  if k = 0 then walRead I else walReadFrom I k

/-- **The relaxed reader** (decided): what a restart may read from a WAL whose history is `I` and
whose records before `p` may be purged. -/
def walReadR (I : WalHist) (p : Nat) (σ : StorContents) : Prop :=
  ∃ k ≤ p, walReadCut I k = some σ

/-- (R3-38, review F1) **The saved commits never decrease, and a drop record's commit is the last saved one**
(raft's `HardState` commit never decreases; `RecordSnapshotDrop` writes the hard state `ReadAll` read).
[trusted meaning] -/
def walCommitMono (I : WalHist) : Prop :=
  ∀ j (hj : j < I.length), match I[j] with
    | .save h _ => hsEmptyP h ∨ uint.nat (walLastHS (I.take j)).Commit' ≤ uint.nat h.Commit'
    | .drop h => h.Commit' = (walLastHS (I.take j)).Commit'
    | .snap _ _ => True

/-- (R3-38) **A read from position `k` leaves a drop pending** (`ReadAll`'s `w.drop`, wal.go:850-854): after
the last drop record of `I.drop k`, a snapshot record above the last commit. -/
def walNeedsDropFrom (I : WalHist) (k : Nat) : Bool :=
  ((I.drop k).reverse.takeWhile (fun o => match o with | .drop _ => false | _ => true)).any
    fun o => match o with
      | .snap m _ => decide (uint.nat (walLastHS I).Commit' < uint.nat m.Index')
      | _ => false

/-- (R3-38, review F3) **A restart's read leaves a drop pending**. [trusted meaning] -/
def walNeedsDrop (I : WalHist) : Bool := walNeedsDropFrom I 0

/-- (R3-38) **The history after a restart's read**: bootstrap's `RecordSnapshotDrop` appends the drop record
of the hard state read when the read left one pending (bootstrap.go:856-858). [trusted meaning] -/
def walRestartHist (I : WalHist) : WalHist :=
  if walNeedsDrop I then I ++ [.drop (walLastHS I)] else I

/-- (#92 D22, local form, E 7609771475) **A lone snapshot record**: a snapshot record of `H` is its last op, at an index above
0, and every op before it is a `Save` of no entries committing below that index. What a history at synced mark 0 can
hold (`SaveSnapshot` syncs before returning, wal.go:1588; a `Save` of entries syncs, wal.go:1513/1540), and what keeps
`ValidSnapshotEntries`' torn result at the base pair (`walValidSnaps_lone`). -/
def snapLone {E : Type} (H : List (WalOpG E)) : Prop :=
  ∀ k m al, H[k]? = some (WalOpG.snap m al) → k + 1 = H.length ∧ 0 < uint.nat m.Index' ∧
    ∀ o ∈ H.take k, ∃ h, o = WalOpG.save h [] ∧ uint.nat h.Commit' < uint.nat m.Index'

theorem snapLone_nil {E : Type} : snapLone ([] : List (WalOpG E)) := by
  intro k m al hk; simp at hk

/-- (#92 D22, local form) **The last saved hard state is the zero one or a `Save`'s.** -/
theorem walLastHS_mem (I : WalHist) :
    walLastHS I = hsZero ∨ ∃ h es, WalOpG.save h es ∈ I ∧ walLastHS I = h := by
  unfold walLastHS
  suffices H : ∀ (I : WalHist) (p : HardStateM),
      I.foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) p = p ∨
      ∃ h es, WalOpG.save h es ∈ I ∧
        I.foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) p = h from
    H I hsZero
  intro I
  induction I with
  | nil => intro p; left; rfl
  | cons o I ih =>
    intro p
    simp only [List.foldl_cons]
    cases o with
    | save h es =>
      rcases ih (phsNext p h) with e | ⟨h', es', hm, e⟩
      · by_cases hc : h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0
        · have e1 : phsNext p h = p := phsNext_empty p h hc
          left; exact e.trans e1
        · have e1 : phsNext p h = h := by unfold phsNext; rw [if_neg hc]
          right; exact ⟨h, es, List.mem_cons_self, e.trans e1⟩
      · right; exact ⟨h', es', List.mem_cons_of_mem _ hm, e⟩
    | snap m al =>
      rcases ih p with e | ⟨h', es', hm, e⟩
      · left; exact e
      · right; exact ⟨h', es', List.mem_cons_of_mem _ hm, e⟩
    | drop h =>
      rcases ih p with e | ⟨h', es', hm, e⟩
      · left; exact e
      · right; exact ⟨h', es', List.mem_cons_of_mem _ hm, e⟩

theorem walLive_sub : ∀ (I : WalHist), ∀ o ∈ walLive I, o ∈ I
  | [], o, ho => by simp [walLive] at ho
  | .drop h :: I, o, ho => by
    simp only [walLive] at ho
    exact List.mem_cons_of_mem _ (walLive_sub I o ho)
  | .snap m al :: I, o, ho => by
    simp only [walLive] at ho
    split at ho
    · exact List.mem_cons_of_mem _ (walLive_sub I o ho)
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (walLive_sub I o ho)
  | .save h es :: I, o, ho => by
    simp only [walLive] at ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (walLive_sub I o ho)

end reader

end EtcdGrove
end Perennial
