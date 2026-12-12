/- Lean-first (no Rocq counterpart).

# The server's crash-aware durability invariant (etcd-dist D6, task T2, 2026-11-24)

`notes/etcd-dist-d6.md` §3 and §10 (this task). The graceful invariant `rnDurInv` (`InvWal.lean`) ties
the raft loop's view of the WAL to the records; raft's durable state `raftState` is the loop's own
(`rnDrv`), so a crash, which destroys the loop's resources, loses it. This module states the
per-generation replacement, `rnDurInvK`, as kvnet's `kdFileInvK` does for its one file
(`KvNet/.../kvnet/Defs.lean`), and what the raft loop and the apply thread do to it (statements, as
`abbrev <name>.law : Prop`, `notes/decisions.md`, "Import tiers: a proof takes a linked lemma as a law").

**What a crash can leave.** By the WAL fork fix (the WAL's crash view leaves a whole-operation prefix, `walImgS`: `walHistH_crash`, `storage/WalRecsH.lean`), the
restart reads a *complete* prefix `Hs.take j` of the WAL's history, at or past the synced mark. Every
`Save` that must sync (`walMustSync`: entries, or a new term or vote) syncs before it returns; a
commit-only `Save` does not, and a `SaveSnap` always syncs. So at any instant the prefixes `j` with
`n ≤ j ≤ |Hs|` (`n` a synced lower bound, `walSyncedLb`) are what a crash can leave, and the invariant
says what each reads as (`CrashReadsHold`): records holding raft's durable state, or, while a batch is
saved and not yet entered, the state the batch enters (`crashOk`). A commit-only batch moves only the
commit (`RaftState.next`: `wcommit` kept), so the older prefixes still hold the entered state; a batch
that must sync is entered after its sync, when only its own prefix is left.

**The invariant** (`rnDurInvK`): the graceful invariant's rows (the loop's view, half here; the handed
log's authority; the records as the view says, with their snapshot certificate), the WAL's history
(`walHistH`) and what it reads as at every commit from its own on (`HistReadsK`: the records, and the
pending received snapshot's once the commit covers it), a synced lower bound, every snapshot record of
the history certified from a base (`walHistCertsK`: the records read at the start or restart, and the
snapshot records saved after it), the handed logs committed, the pure crash facts; and, unless a
crash took them
(`crashed ∗ token νk.tk`, kvnet's pattern), raft's durable state `raftState (durOf vk)` and the
pending batch's *enter* (`rnPendK`). The WAL rows stay outside the crashed side: the WAL contract's
atomic updates fire inside the WAL's steps without `notCrashed`, so they must work on either side
(on the crashed side, a `Save`'s deposit of its batch is dropped). The stop's taken state is
`rnDurInv`'s.

**The steps** (laws below): allocation at a start or restart (`rnDurK_alloc.law`); the loop's `Save`,
which deposits the batch's *enter* (`rnDurK_save.law`); the received snapshot's `SaveSnap`
(`rnDurK_saveSnap.law`); the loop's *enter* after the `Save` returned, with the sync's lower bound or
the batch commit-only (`rnDurK_enter.law`); the apply thread's own `SaveSnap` (`rnDurK_ownSnap.law`);
the stop's take (`rnDurK_take.law`); and the crash (`rnDurK_crash.law`): from the generation's
`crashed`, its token and raft's crash token, whatever prefix the WAL's crash reads, raft's state that
the prefix holds and the id's vacancy (raft's `nodeCrash` or `readyCrashEnter`). The WAL side of the
`Save`/`SaveSnap` steps needs the server's WAL contract to name the history and the sync's lower bound
(`walSaveH.law`, `walSaveSnapH.law`: `storage.Save.spec`'s post already has the latter).

(P5 (b), 2026-11-26; ledger "`rnDurBodyK` and its step laws") The body holds the history alone
(`walHistH`), not the records with it (`walRecsH`, the history's *eager* fold, gone), and says what the
history reads as at each commit `c` at or above its last saved one (`walReadAt`, the reader's fold at `c`;
`walRead` is its case `c` = the last saved commit). The steps' updates are the contract's, over the
history (no `WalSaveOk` or base-term premise: the invariant gives the step's facts). **Scope**: at every
such `c` the read is the records, or the pending received snapshot applied to them once `c` covers it
(`recsAt`): no other snapshot record is above the last saved commit. A restarted WAL whose history holds
a snapshot record the read dropped (a crash between a received snapshot's `SaveSnap` and its `Save`)
does not meet it; the restart slot (`wal.restartOk`, over the eager fold) does not give one, and the
restart's handover (`rnRestartWal`) is stated over the reads (`HistReads`) so that only its producer moves
when the slot does.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Perennial.Ghost.SavedProp
public import Perennial.Ghost.MonoNat
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
-- (C11) the one `Pos.Countable WalAbs` instance, so that the slot's `ghostVar γw` is the dist skeleton's `walAbsU γw`
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalAbsCountable

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The pure crash facts -/

section pure
variable [GooseExts]

/-- **The crash-aware view**: the loop's view (`WalView`, as `rnDurInv`'s), and the batch saved and
not yet entered, if any: the view before it (its durable state is raft's, `durOf`, its handed log the
one the older prefixes are within), the name of its *enter*'s saved record, and the position of its
`Save`'s record in the history (the prefixes up to it hold the state before the batch, those past it
the view's). -/
abbrev WalViewK : Type := WalView × Option (WalView × GName × Nat)

/-- **Raft's durable state** (`raftState`'s) at the crash-aware view: the view's, or the pending
batch's starting one. -/
def durOf (vk : WalViewK) : RaftState :=
  match vk.2 with
  | none => vk.1.S
  | some (v0, _, _) => v0.S

/-- **Records `σ` a restart may start node of durable state `S` from**: they hold `S` (`StorageHoldsHF`).
(R3-36, 2026-11-29: until then also "their base within the handed log `l`", false once a restart's dangling
snapshot record is revived above the handed log (R3-34); the crash law takes the committed log
`wal.crashImage` needs from raft's durable log, `raftState_commitLog`. The handed log `l` stays an
argument, for the laws' statements, and constrains nothing.) -/
def ImgOk (S : RaftState) (_l : List LogEntry) (σ : StorContents) : Prop :=
  StorageHoldsHF S σ

/-- **What the crash image of prefix `j` holds at the view `vk`**: the view's durable state within its
handed log; while a batch whose `Save` is record `pos` is pending, the state before it for the
prefixes up to `pos`. -/
def crashOk (vk : WalViewK) (j : Nat) (σ : StorContents) : Prop :=
  match vk.2 with
  | none => ImgOk vk.1.S vk.1.l σ
  | some (v0, _, pos) => if j ≤ pos then ImgOk v0.S v0.l σ else ImgOk vk.1.S vk.1.l σ

/-- **Every complete prefix a crash can leave reads as records `P` accepts**: the prefixes `j` of
the history `Hs` from the synced lower bound `n` on (`walImgS`, `walHistH_crash`), each read (`walRead`) some
records, accepted by `P`. (A restart reads from a purge position `k`, `walReadCut`; that it reads the
same records is the WAL's: `walReadCut_eq`, task T5.) -/
def CrashReadsHold (Hs : WalHist) (n : Nat) (P : Nat → StorContents → Prop) : Prop :=
  ∀ j, n ≤ j → j ≤ Hs.length → ∃ σ, walRead (Hs.take j) = some σ ∧ P j σ

/-- **The history's read conditions** (P8, 2026-11-25; T5's proposal (3), `notes/wal-p8-handoff.md`):
every index within raft's room (`walIdxLe (2^61 - 1)`), and every complete prefix a crash can leave
reads with raft's `committed ≤ lastIndex` along its fold (`walCommitLe`). With them a crash's read meets
the WAL interface's I1-I4 (`walReadFacts_of_read`, `SrvCrash.lean`). Stated per prefix rather than as
a consequence of the eager fold: a received snapshot's `SaveSnap` precedes the `Save` of the commit that
covers it, so the eager fold's base is above its commit between the two (`b ≤ commit` fails there, not the
eager `walCommitLeFrom`, which every `SaveSnap` keeps: `walSaveSnap_commitLe`), and `walCommitLe_of_fold`,
whose premise that is, does not give the reader's form; the reader drops that record (`walKeep`), and
`walCommitLe` is over the reader's fold. -/
def HistReadOk (Hs : WalHist) (n : Nat) : Prop :=
  walIdxLe (2 ^ 61 - 1) Hs ∧ ∀ j, n ≤ j → j ≤ Hs.length → walCommitLe (Hs.take j)

/-- **The pending batch's facts**: the durable log before it agreeing with its handed log (as
`ViewOk`'s). (P5, 2026-11-25: no longer "at no pending received snapshot": the `Save` after a received
snapshot's `SaveSnap` starts from the view with that snapshot pending.) -/
def PendOkK (vk : WalViewK) : Prop :=
  ∀ v0 γb pos, vk.2 = some (v0, γb, pos) → DurAgrees v0.S v0.l

/-- **The pending batch's `Save` record is in the history.** -/
def PosOkK (vk : WalViewK) (Hs : WalHist) : Prop :=
  ∀ v0 γb pos, vk.2 = some (v0, γb, pos) → pos < Hs.length

/-- (P5, 2026-11-25) **The saved commits of the crash prefixes are at most the last saved one**: every
complete prefix from the synced mark `n` on has its last saved hard state's commit at or below the
history's (raft's hard state's commit never decreases: each `Save`'s is at least the one before,
`ReadyRestFacts`). What a commit-only batch's *enter* needs: the crash images it leaves unsynced have
their commit at or below the entered state's (`rnDurK_enter.law`'s second case). A restart may enter a
durable commit index above the stored one (`StorageHoldsHF`), so the durable state's commit does not
bound them. -/
def HistCommitMono (Hs : WalHist) (n : Nat) : Prop :=
  ∀ j, n ≤ j → j ≤ Hs.length →
    uint.nat (walLastHS (Hs.take j)).Commit' ≤ uint.nat (walLastHS Hs).Commit'

/-- **The history's crash facts** (the body's pure row besides the view's): the synced mark within the
history, the pending `Save` record in it, every crash prefix reading as the view says, the read
conditions, (P5) the crash prefixes' saved commits at most the last (`HistCommitMono`), and (R3-38, review
F1) the whole history's saved commits monotone (`walCommitMono`, what the restart contracts' `walFilesC` takes). (P5 (b),
2026-11-26: no longer the eager fold's `committed ≤ lastIndex`, `walCommitLeFrom walFresh Hs`; the reads
above the last commit, `HistReadsK`, give what the next `Save` needs.) -/
def HistOkK0 (vk : WalViewK) (Hs : WalHist) (n : Nat) : Prop :=
  n ≤ Hs.length ∧ PosOkK vk Hs ∧ CrashReadsHold Hs n (crashOk vk) ∧ HistReadOk Hs n ∧
    HistCommitMono Hs n ∧ walCommitMono Hs

/-- (#92 D22, local form, E 7609771475) **At synced mark 0, the history's records are `Save`s of no entries,
the pending batch's `Save` last, or the view's pending received snapshot last, above every saved commit**: what
a history nothing of which is synced can hold (`SaveSnapshot` syncs before returning, wal.go:1588; a `Save` of
entries syncs, wal.go:1513/1540; a pending received snapshot's next `Save`, and the apply thread's own snapshot,
come after a sync, `rnDurK_save.law`/`rnDurK_ownSnap.law`), so that a crash at mark 0 leaves a lone snapshot
record at most (`snapLone`, `snapLone_of_histOk`: what `ValidSnapshotEntries`' torn read needs). -/
def SnapLoneK (vk : WalViewK) (Hs : WalHist) (n : Nat) : Prop :=
  n = 0 → ∀ k o, Hs[k]? = some o →
    (∃ h, o = WalOpG.save h []) ∨
    (k + 1 = Hs.length ∧ (∃ v0 γb, vk.2 = some (v0, γb, k)) ∧ ∃ h es, o = WalOpG.save h es) ∨
    (∃ m al, o = WalOpG.snap m al ∧ vk.1.pend = some m ∧ k + 1 = Hs.length ∧ 0 < uint.nat m.Index' ∧
      ∀ o' ∈ Hs.take k, ∀ h es, o' = WalOpG.save h es → uint.nat h.Commit' < uint.nat m.Index')

/-- **The history's crash facts** with (#92 D22) `SnapLoneK`, and (2026-12-12, ledger "SnapPos in the raft
durability invariant's history row") every snapshot record above index 0 (`SnapPos`, I-W). -/
def HistOkK (vk : WalViewK) (Hs : WalHist) (n : Nat) : Prop :=
  HistOkK0 vk Hs n ∧ SnapLoneK vk Hs n ∧ SnapPos Hs

/-- (P5 (b)) **What a restart reads from the history `I` were the last saved commit `c`**: the snapshot
records above `c` dropped, the rest of the live history (`walLive`, R3-38) folded (`walRead I` is `walReadAt I` at `I`'s last saved commit). -/
def walReadAt (I : WalHist) (c : Nat) : Option StorContents :=
  walFoldChkFrom walFresh ((walLive I).filter (walKeep c))

/-- (P5 (b)) **`walCommitLe` at the commit `c`**: every prefix of the read's fold at `c` has its commit
within its last index (`walCommitLe I` at `I`'s last saved commit). -/
def walCommitLeAt (I : WalHist) (c : Nat) : Prop :=
  walCommitLeFrom walFresh ((walLive I).filter (walKeep c))

/-- (P5 (b)) **The records the view `v` describes at a commit `c`**, from the records `σ` before its
pending received snapshot: `σ`, or the snapshot applied once `c` covers its index. -/
def recsAt (v : WalView) (σ : StorContents) (c : Nat) : StorContents :=
  match v.pend with
  | none => σ
  | some m => if uint.nat m.Index' ≤ c then walSaveSnap σ m else σ

/-- (P5 (b)) **The history's reads above its last saved commit** (the body's, beside `HistOkK`): at
every commit `c` at or above the last saved one, the history reads as the records the view describes
there (`recsAt`), along a fold with its commit within its last index (`walCommitLeAt`). At the last
saved commit itself this is `walRead Hs = some σ` (`histReadsK_read`); at the next `Save`'s commit it is
what that `Save`'s prefix reads before the `Save` (a commit-raising `Save` keeps the pending received
snapshot again). -/
def HistReadsK (v : WalView) (σ : StorContents) (Hs : WalHist) : Prop :=
  ∀ c, uint.nat (walLastHS Hs).Commit' ≤ c → walReadAt Hs c = some (recsAt v σ c) ∧ walCommitLeAt Hs c

/-- (P5 (b)) **`HistReadsK` with nothing pending** (the restart's handover, `rnRestartWal`): at every commit
at or above the last saved one the history reads as `σ`. -/
def HistReads (σ : StorContents) (Hs : WalHist) : Prop :=
  ∀ c, uint.nat (walLastHS Hs).Commit' ≤ c → walReadAt Hs c = some σ ∧ walCommitLeAt Hs c

/-- (Row 3, 2026-11-29) **The history has no dangling snapshot record**: none above its last saved commit
(the records a restart's read drops and a later commit's read revives, `walDanglingValid`). (R3-38,
2026-11-30) Among the live records (`walLive`, what every read folds): a restart's history, after its drop
record, has none (`walNoDangling_restartHist`). -/
def walNoDangling (Hs : WalHist) : Prop :=
  ∀ (m : SnapshotMetadataM) (al : Bool), WalOpG.snap m al ∈ walLive Hs →
    uint.nat m.Index' ≤ uint.nat (walLastHS Hs).Commit'

/-- (P5-RESTART, option (B), 2026-11-26) **A read's snapshot comes from the base `σ0` or from `X`**: the
read `τ` has `σ0`'s base and snapshot, or its snapshot is (the metadata of) a snapshot record of `X` at its
base (`SnapSrc`'s second case). -/
def SnapFrom (σ0 : StorContents) (X : WalHist) (τ : StorContents) : Prop :=
  (τ.b = σ0.b ∧ τ.snap = σ0.snap) ∨
    ∃ m al, WalOpG.snap m al ∈ X ∧ τ.snap = some (SnapshotM.mk [] m) ∧ uint.nat m.Index' = τ.b

/-- (P5-RESTART, option (B), 2026-11-26) **The history's certificates start at position `k`, read as
`σ0`**: the prefix `Hs.take k` (the restart's history; empty at a first start) reads as `σ0` at every
commit from its last saved one on (`HistReads`), and every later prefix's last saved commit is at least
that one (a `Save` never lowers the commit: `rnDurK_save.law`'s premise). Then every read of a prefix
past `k` has its snapshot from `σ0` or from a record after `k` (`certBaseK_read`), so the body needs the
certificate of `σ0` and those of the records after `k` only, not those of the restart's history. (R3-38,
2026-11-30) No drop record after `k` (only a restart writes one, at the end of its history), so the records
after `k` drop none of the base's. -/
def CertBaseK (σ0 : StorContents) (k : Nat) (Hs : WalHist) : Prop :=
  k ≤ Hs.length ∧ HistReads σ0 (Hs.take k) ∧
    (∀ j, k ≤ j → j ≤ Hs.length →
      uint.nat (walLastHS (Hs.take k)).Commit' ≤ uint.nat (walLastHS (Hs.take j)).Commit') ∧
    walNoDrop (Hs.drop k)


/-- (I-W; G5, ledger 5a7264a25f) **`c` bounds the durable commit at the synced mark `n`**: `c = 0`, or the prefix
`n` of the history reads a commit at least `c`. With the history's monotone commits and its reads defined from `n` on
(`HistOkK0`), every read a crash can leave has commit at least `c`, i.e. K1's `walDurCommitGe` of the abstract state
`walAbsOfHist md Hs n` (`walDurCommitGe_of_read`). -/
def CommitBndK (Hs : WalHist) (n c : Nat) : Prop :=
  c = 0 ∨ ∃ σ, walRead (Hs.take n) = some σ ∧ c ≤ σ.commit

/-! (moved from `InvWalCrashPure`, for `CommitBndK`) -/

theorem walLastHS_snoc_snapP (I : WalHist) (m : SnapshotMetadataM) (al : Bool) :
    walLastHS (I ++ [WalOpG.snap m al]) = walLastHS I := by
  rw [walLastHS_eq, walLastHS_eq, List.foldl_append]; rfl

theorem walLastHS_snoc_saveP (I : WalHist) (h : HardStateM) (es : List EntryM) :
    walLastHS (I ++ [WalOpG.save h es]) = phsNext (walLastHS I) h := by
  rw [walLastHS_eq, walLastHS_eq, List.foldl_append]; rfl

/-- `walCommitMono` is prefix-closed (a crash image's history). -/
theorem walCommitMono_take {I : WalHist} (h : walCommitMono I) (k : Nat) : walCommitMono (I.take k) := by
  intro j hj
  have hjk : j < k := by simp at hj; omega
  have hjI : j < I.length := by simp at hj; omega
  have e2 : (I.take k).take j = I.take j := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjk)]
  rw [List.getElem_take, e2]
  exact h j hjI

/-- (R3-38) **A record keeps or raises the last saved commit** (`walCommitMono`). -/
theorem walCommitMono_take_succ {I : WalHist} (h : walCommitMono I) {k : Nat} (hk : k < I.length) :
    uint.nat (walLastHS (I.take k)).Commit' ≤ uint.nat (walLastHS (I.take (k + 1))).Commit' := by
  have hm := h k hk
  rw [List.take_succ_eq_append_getElem hk]
  generalize I[k] = o at hm ⊢
  cases o with
  | save hs es =>
    rw [walLastHS_snoc_saveP]
    by_cases he : hsEmptyP hs
    · exact Nat.le_of_eq (by rw [phsNext_empty _ _ he])
    · have hp : phsNext (walLastHS (I.take k)) hs = hs := by unfold phsNext; exact if_neg he
      rw [hp]
      rcases hm with he' | hle
      · exact absurd he' he
      · exact hle
  | snap m al => exact Nat.le_of_eq (by rw [walLastHS_snoc_snapP])
  | drop hd => exact Nat.le_of_eq (by rw [walLastHS_snoc_drop])

/-- (R3-38) **Every prefix's last saved commit is at most the history's** (`walCommitMono`). -/
theorem walCommitMono_take_le {I : WalHist} (h : walCommitMono I) {j : Nat} (hj : j ≤ I.length) :
    uint.nat (walLastHS (I.take j)).Commit' ≤ uint.nat (walLastHS I).Commit' := by
  suffices hs : ∀ d, j + d ≤ I.length →
      uint.nat (walLastHS (I.take j)).Commit' ≤ uint.nat (walLastHS (I.take (j + d))).Commit' by
    have := hs (I.length - j) (by omega)
    rwa [show j + (I.length - j) = I.length by omega, List.take_of_length_le (Nat.le_refl _)] at this
  intro d
  induction d with
  | zero => intro _; exact Nat.le_refl _
  | succ d ih =>
    intro hd
    exact Nat.le_trans (ih (by omega)) (by
      have := walCommitMono_take_succ h (k := j + d) (by omega)
      rwa [show j + d + 1 = j + (d + 1) by omega] at this)

/-- `CommitBndK` is kept by a longer history and a higher mark, the new mark's read defined. (The prefix reads'
commits are monotone, as `Skel.walRead_commit_mono`'s, whose module imports this one.) -/
theorem commitBndK_mono {Hs Hs' : WalHist} {n n' c : Nat} (h : CommitBndK Hs n c) (hpre : Hs <+: Hs')
    (hn : n ≤ Hs.length) (hnn : n ≤ n') (hn' : n' ≤ Hs'.length) (hm : walCommitMono Hs')
    (hr : ∃ σ', walRead (Hs'.take n') = some σ') : CommitBndK Hs' n' c := by
  rcases h with h | ⟨σ, hσ, hc⟩
  · exact Or.inl h
  obtain ⟨σ', hσ'⟩ := hr
  refine Or.inr ⟨σ', hσ', Nat.le_trans hc ?_⟩
  have e : Hs'.take n = Hs.take n := by
    obtain ⟨t, rfl⟩ := hpre; exact List.take_append_of_le_length hn
  have e1 : σ.hs = walLastHS (Hs'.take n) := by
    rw [e]; exact walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact hσ)
  have e2 : σ'.hs = walLastHS (Hs'.take n') := walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact hσ')
  unfold StorContents.commit; rw [e1, e2]
  have := walCommitMono_take_le (walCommitMono_take hm n') (j := n) (by simp only [List.length_take]; omega)
  rwa [List.take_take, Nat.min_eq_left hnn] at this

/-- `CommitBndK` at a mark whose read is defined, at that read's commit. -/
theorem commitBndK_read {Hs : WalHist} {n : Nat} {σ : StorContents} (h : walRead (Hs.take n) = some σ) :
    CommitBndK Hs n σ.commit := Or.inr ⟨σ, h, Nat.le_refl _⟩

/-- **Raising the synced mark** within the history: every crash fact holds from the mark on, and the lone-snapshot
row only at mark 0, which a raise from a positive mark never reaches. -/
theorem histOk_raise {vk : WalViewK} {Hs : WalHist} {n n' : Nat} (h : HistOkK vk Hs n) (hnn : n ≤ n')
    (hn' : n' ≤ Hs.length) : HistOkK vk Hs n' := by
  obtain ⟨⟨_, hpos, hcr, ⟨hidx, hle⟩, hcm, hmono⟩, hsl, hsp⟩ := h
  refine ⟨⟨hn', hpos, fun j h1 h2 => hcr j (Nat.le_trans hnn h1) h2,
    ⟨hidx, fun j h1 h2 => hle j (Nat.le_trans hnn h1) h2⟩,
    fun j h1 h2 => hcm j (Nat.le_trans hnn h1) h2, hmono⟩, fun hz => hsl (by omega), hsp⟩

/-- `CommitBndK` across a step of the body: the history grown, the mark raised, both histories' crash facts. -/
theorem commitBndK_step {vk vk' : WalViewK} {Hs Hs' : WalHist} {n n' : Nat} (hok : HistOkK vk Hs n)
    (hok' : HistOkK vk' Hs' n') (hpre : Hs <+: Hs') (hnn : n ≤ n') :
    ∀ c, CommitBndK Hs n c → CommitBndK Hs' n' c := fun c hc =>
  commitBndK_mono hc hpre hok.1.1 hnn hok'.1.1 hok'.1.2.2.2.2.2
    (let ⟨σ, h, _⟩ := hok'.1.2.2.1 n' (Nat.le_refl _) hok'.1.1; ⟨σ, h⟩)

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The ghost names of the crash-aware durability**: `rnDurInv`'s (`ν`; its `view` here at
`WalViewK`), the crash token `tk` (the crash obligation's: it takes raft's side with it), and the arm
`x` raft's node of the generation was started from (`nodeVacant_arm`'s; the crash obligation keeps
its `nodeCrashTok`). -/
structure WalNamesK (GF : BundledGFunctors) where
  ν : WalNames GF
  tk : GName
  x : CrashNames
  /-- the stop's mark: whole (`own 1`) in the live body, discarded once the stop took the records -/
  tkn : GName
  /-- (T6's input, `notes/etcd-dist-d6.md` §T6) **the snapshot directory's durable indices**: `sd i`
  says the `.snap.db` of index `i` and its directory entry are synced (T6's `snapDurable γd i`,
  abstract here: the WAL names a snapshot index only after `SaveDBFrom` returned, so after a crash
  the snapshot the WAL points at is present) -/
  sd : w64 → IProp GF
  /-- (C11, 2026-12-11; ledger "the WAL's live representation is `rnDurInvK` with a WAL slot"; design §3) **the WAL
  slot's handover mark**: own (`none`) in the unhanded slot; discarded at the abstract state's name and the WAL's
  metadata once handed (`walHandedK`) -/
  γu : GName
  /-- (I-W; G5, ledger 5a7264a25f/d772f26b3d) **the keep's commit bound**: a monotone nat whose authority the live
  body holds (`walCommitK`), frozen at the crash; its lower bounds (`rnCommitLb`) are the WAL's durable-commit lower
  bounds the data store receives (`rnSnapSent1`, `WLb`'s instance) -/
  γc : GName

/-- **Every snapshot record of the history `Hs` is certified** (persistent): valid in the cluster
`cl` (`snapshotValid` of the snapshot of no data, as `walSnapCert`) and its index durable in the
snapshot directory (`sd`, `WalNamesK.sd`), so that the snapshot of every prefix's read is
(`walSnapCert` and `walSnapDur` of the crash image). -/
def walOpCert (cl : Cluster) (sd : w64 → IProp GF) : WalOp → IProp GF
  | .snap m _ => iprop(snapshotValid cl (SnapshotM.mk [] m) ∗ □ sd m.Index')
  | .save _ _ => iprop(True)
  | .drop _ => iprop(True)

instance walOpCert_persistent (cl : Cluster) (sd : w64 → IProp GF) (o : WalOp) :
    Persistent (walOpCert (GF := GF) cl sd o) := by
  cases o <;> unfold walOpCert <;> infer_instance

def walHistCerts (cl : Cluster) (sd : w64 → IProp GF) (Hs : WalHist) : IProp GF :=
  iprop([∗list] o ∈ Hs, walOpCert cl sd o)

instance walHistCerts_persistent (cl : Cluster) (sd : w64 → IProp GF) (Hs : WalHist) :
    Persistent (walHistCerts (GF := GF) cl sd Hs) := by
  unfold walHistCerts; infer_instance

-- (Item 3, 2026-11-28, approved by coordinator-E on #50 22:57:17Z; on the list for the final low-level crash
-- review) The records above the last saved commit are those a restart's read drops now (`walRead`'s
-- `walKeep`) and a later commit's read revives; `snapshotValid` of the snapshot of no data is `walOpCert`'s.
-- The graceful and the crash images carry it at their files' history (`srvDiskImageAt`, `srvCrashImageAt`).
-- (R3-34, 2026-11-29, approved by coordinator-E on #50 7258317491) and its `.snap.db` saved in the member's
-- snapshot directory `sl` (`γ.snapLoc id`): a restart that revives the record opens it (`snapRowB2`).
/-- every snapshot record above the last saved commit is a valid snapshot of the cluster -/
def walDanglingValid (cl : Cluster) (sl : Option GName) (Hs : WalHist) : IProp GF :=
  iprop(□ ∀ (m : SnapshotMetadataM) (al : Bool),
    ⌜WalOpG.snap m al ∈ Hs ∧ uint.nat (walLastHS Hs).Commit' < uint.nat m.Index'⌝ -∗
      snapshotValid cl (SnapshotM.mk [] m) ∗ (∀ γd, ⌜sl = some γd⌝ -∗ snapSaved γd m.Index'))

instance walDanglingValid_persistent (cl : Cluster) (sl : Option GName) (Hs : WalHist) :
    Persistent (walDanglingValid (GF := GF) cl sl Hs) := by
  unfold walDanglingValid; infer_instance

/-- **The pending batch's *enter*, as the loop received it** (kvnet's `kdBatchRec`): node `n` of the
server's cluster `γn`, started from arm `x`, its *enter* from the driver's state `st` (durable state
`S`) to `st'` (durable state `S2`) with the messages `ms`, and the share `q` of its liveness that waits
with it (`readyCrashEnter` takes it). -/
def rnPendRec (γn : SrvRaft) (id : w64) (x : CrashNames) (S S2 : RaftState) (n : NodeH)
    (st st' : NodeDriverState) (ms : List QMsg) (q : Qp) : IProp GF :=
  letI := srvStor (GF := GF) γn
  iprop(nodeArm n γn.cl x ∗ readyEnter n γn.cl srvClusterN id st st' ms ∗
    nodeRunning n γn.cl srvClusterN q ∗ ⌜st.durable = S ∧ st'.durable = S2⌝)

/-- **The pending batch at the view `vk`**: none, or a record of its *enter* from the state before
it to the view's, saved at `γb` (the loop holds the same saved proposition and recognizes its own
record by it: `rnDurK_enter.law`). -/
def rnPendK (γn : SrvRaft) (id : w64) (x : CrashNames) (vk : WalViewK) : IProp GF :=
  match vk.2 with
  | none => iprop(True)
  | some (v0, γb, _) => iprop(∃ (n : NodeH) (st st' : NodeDriverState) (ms : List QMsg) (q : Qp),
      savedPropOwn γb DFrac.discard (rnPendRec γn id x v0.S vk.1.S n st st' ms q) ∗
      rnPendRec γn id x v0.S vk.1.S n st st' ms q)

/-- **The records' snapshot is durable in the snapshot directory** (persistent): none, or its index
`sd`-durable (`WalNamesK.sd`). -/
def walSnapDur (sd : w64 → IProp GF) (σ : StorContents) : IProp GF :=
  iprop(⌜σ.snap = none⌝ ∨ ∃ m : SnapshotMetadataM, ⌜σ.snap = some (SnapshotM.mk [] m)⌝ ∗ □ sd m.Index')

instance walSnapDur_persistent (sd : w64 → IProp GF) (σ : StorContents) :
    Persistent (walSnapDur (GF := GF) sd σ) := by
  unfold walSnapDur; infer_instance

/-- (R3-35, S1) **The generation's received snapshot records have their `.snap.db` saved**: a snapshot
record at a position `p` at or after the base `k`, above the last saved commit of some later prefix (so above
the commit when it was saved: a received snapshot, not the apply thread's own), has its `.snap.db` saved in the
member's directory `sl` (`snapSaved`, the transport's), for `walDanglingValid` of every crash prefix. -/
def walRecvSaved (sl : Option GName) (Hs : WalHist) (k : Nat) : IProp GF :=
  iprop(□ ∀ (p : Nat) (m : SnapshotMetadataM) (al : Bool) (j : Nat),
    ⌜k ≤ p ∧ Hs[p]? = some (WalOpG.snap m al) ∧ p < j ∧ j ≤ Hs.length ∧
      uint.nat (walLastHS (Hs.take j)).Commit' < uint.nat m.Index'⌝ -∗
    ∀ γd, ⌜sl = some γd⌝ -∗ snapSaved γd m.Index')

instance walRecvSaved_persistent (sl : Option GName) (Hs : WalHist) (k : Nat) :
    Persistent (walRecvSaved (GF := GF) sl Hs k) := by
  unfold walRecvSaved; infer_instance

/-- (R3-35, S1) **What a record appended after `Hs` owes `walRecvSaved`**: a snapshot record above the last
saved commit, its `.snap.db` saved. -/
def walRecvSavedOp (sl : Option GName) (Hs : WalHist) : WalOp → IProp GF
  | .snap m _ => iprop(□ (⌜uint.nat (walLastHS Hs).Commit' < uint.nat m.Index'⌝ -∗
      ∀ γd, ⌜sl = some γd⌝ -∗ snapSaved γd m.Index'))
  | .save _ _ => iprop(True)
  | .drop _ => iprop(True)

instance walRecvSavedOp_persistent (sl : Option GName) (Hs : WalHist) (o : WalOp) :
    Persistent (walRecvSavedOp (GF := GF) sl Hs o) := by
  cases o <;> unfold walRecvSavedOp <;> infer_instance

/-- (P5-RESTART, option (B), 2026-11-26) **The history's certificates, from a base** (the body's; until
then `walHistCerts` of the whole history): some records `σ0` read at a position `k` at or below the synced
lower bound `n` (`CertBaseK`), certified (`walSnapCert`, `walSnapDur`), and every snapshot record after
`k` certified (`walHistCerts`). At a first start `k = 0` and `σ0` the fresh records; at a restart `k` is
the restarted history's length and `σ0` what it reads as (`rnRestartAllocK.law`'s certificate), so a
restart needs no certificate of the records it restarted from. (Item 3, 2026-11-28) And the dangling
snapshot records of the base's history `Hs.take k` valid (`walDanglingValid`: a restart's, from its image),
so that every prefix's dangling records are (`walHistCertsK_dangling`). -/
def walHistCertsK (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist) (n : Nat) :
    IProp GF :=
  iprop(∃ (σ0 : StorContents) (k : Nat), ⌜k ≤ n ∧ CertBaseK σ0 k Hs⌝ ∗ walSnapCert cl σ0 ∗
    walSnapDur sd σ0 ∗ walHistCerts cl sd (Hs.drop k) ∗ walDanglingValid cl sl (Hs.take k) ∗
    walRecvSaved sl Hs k)

instance walHistCertsK_persistent (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist)
    (n : Nat) : Persistent (walHistCertsK (GF := GF) cl sl sd Hs n) := by
  unfold walHistCertsK; infer_instance

/-- (R3-38, 2026-11-29; R3-33 (a)) **Raft's durable log `S` is committed through its commit index**
(persistent): its full log (`fp`, the compacted prefix below its base) up to `S.commit`, committed. Raft's
`readyRest_durCommitted` of a batch's durable state, before *enter*, as `raftState_logView` gives it of a
`raftState`; what the loop's `Save` takes of the state it moves to (`rnDurK_save.law`), so that a commit
covering a revived dangling snapshot record finds the record's term in raft's log. -/
def durCommitted (cl : Cluster) (S : RaftState) : IProp GF :=
  iprop(∃ fp : List EntryM, ⌜FullOk S.base fp ∧ uint.nat S.commit ≤ (fp ++ S.ents).length⌝ ∗
    isCommittedLogLb cl (strip ((fp ++ S.ents).take (uint.nat S.commit))))

instance durCommitted_persistent (cl : Cluster) (S : RaftState) :
    Persistent (durCommitted (GF := GF) cl S) := by
  unfold durCommitted; infer_instance

/-- The handed logs a crash image may be within, committed: the view's, and the pending batch's
starting one. -/
def rnLogLbsK (cl : Cluster) (vk : WalViewK) : IProp GF :=
  iprop(isCommittedLogLb cl vk.1.l ∗
    match vk.2 with
    | none => iprop(True)
    | some (v0, _, _) => isCommittedLogLb cl v0.l)

instance rnLogLbsK_persistent (cl : Cluster) (vk : WalViewK) :
    Persistent (rnLogLbsK (GF := GF) cl vk) := by
  unfold rnLogLbsK; rcases vk with ⟨v, _ | ⟨v0, γb, pos⟩⟩ <;> infer_instance

/-- The namespace of the crash-aware durability invariant. -/
def rnDurKN : Namespace := nroot.@"rnDurK"

/-- The crash-aware durability invariant is in the WAL's client update mask (`WalFs.walAuMask`): the WAL
contract's atomic updates open it (`rnDurN_sub_walAuMask`'s). -/
theorem rnDurKN_sub_walAuMask : (↑rnDurKN : CoPset) ⊆ WalFs.walAuMask := by
  have h1 : (↑rnDurKN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑rnDurKN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑rnDurKN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩

/-- (R3-37, 2026-11-29) **The snapshot at index `i` has its `.snap.db` saved in the member's directory
`sl`** (persistent; `snapSaved`, the transport's), when the member has one. -/
def snapSavedAt (sl : Option GName) (i : w64) : IProp GF :=
  iprop(□ ∀ γd, ⌜sl = some γd⌝ -∗ snapSaved γd i)

instance snapSavedAt_persistent (sl : Option GName) (i : w64) :
    Persistent (snapSavedAt (GF := GF) sl i) := by
  unfold snapSavedAt; infer_instance

/-- (R3-37, 2026-11-29) **The records' base lies within `k`, or its `.snap.db` is saved** (persistent):
what the stop's image needs of the base (`snapRowB2`'s two cases), in place of the base within the handed
log, which a revived dangling snapshot record can be above (R3-34, R3-36). -/
def walBaseIn (sl : Option GName) (σ : StorContents) (k : Nat) : IProp GF :=
  iprop(□ (⌜σ.b ≤ k⌝ ∨ snapSavedAt sl σ.base.index'))

instance walBaseIn_persistent (sl : Option GName) (σ : StorContents) (k : Nat) :
    Persistent (walBaseIn (GF := GF) sl σ k) := by
  unfold walBaseIn; infer_instance

/-- (R3-37, 2026-11-29) **The body's base row** (persistent): the records' base within the view's handed
log or its `.snap.db` saved (`walBaseIn`), and the pending received snapshot's `.snap.db` saved. -/
def rnBaseRowK (sl : Option GName) (v : WalView) (σ : StorContents) : IProp GF :=
  iprop(walBaseIn sl σ v.l.length ∗ □ (∀ m, ⌜v.pend = some m⌝ -∗ snapSavedAt sl m.Index'))

instance rnBaseRowK_persistent (sl : Option GName) (v : WalView) (σ : StorContents) :
    Persistent (rnBaseRowK (GF := GF) sl v σ) := by
  unfold rnBaseRowK; infer_instance

theorem walBaseIn_le (sl : Option GName) (σ : StorContents) (k : Nat) (h : σ.b ≤ k) :
    ⊢ walBaseIn (GF := GF) sl σ k := by
  iunfold walBaseIn; imodintro; ileft; ipureintro; exact h

theorem walBaseIn_mono (sl : Option GName) (σ : StorContents) (k k' : Nat) (h : k ≤ k') :
    walBaseIn (GF := GF) sl σ k ⊢ walBaseIn sl σ k' := by
  iunfold walBaseIn
  iintro #Hb
  imodintro
  icases Hb with (%hb | #Hs)
  · ileft; ipureintro; omega
  · iright; iexact Hs

/-- At a view with nothing pending and the base within its handed log. -/
theorem rnBaseRowK_none (sl : Option GName) (v : WalView) (σ : StorContents) (hb : σ.b ≤ v.l.length)
    (hp : v.pend = none) : ⊢ rnBaseRowK (GF := GF) sl v σ := by
  iunfold rnBaseRowK
  isplitl
  · iapply walBaseIn_le sl σ _ hb
  · imodintro; iintro %m %hm; rw [hp] at hm; cases hm

/-- The loop's `Save` (nothing pending after it): the new records' base is the old records' or the
pending snapshot's, the handed log grows. -/
theorem rnBaseRowK_save (sl : Option GName) (v v' : WalView) (σ : StorContents) (hs : HardStateM)
    (es : List EntryM) (hpfx : v.l <+: v'.l) (hp' : v'.pend = none) :
    rnBaseRowK (GF := GF) sl v σ ⊢ rnBaseRowK sl v' (walSave (recsOf v σ) hs es) := by
  iintro #Hrow
  iunfold rnBaseRowK at Hrow
  icases Hrow with ⟨#Hb, #Hm⟩
  iunfold rnBaseRowK
  have hlen := hpfx.length_le
  isplitl
  · have hb : (walSave (recsOf v σ) hs es).base = (recsOf v σ).base := rfl
    unfold walBaseIn StorContents.b; rw [hb]
    unfold recsOf
    cases hpm : v.pend with
    | none =>
      simp only
      imodintro
      icases Hb with (%hb | #Hs)
      · ileft; ipureintro; omega
      · iright; iexact Hs
    | some m =>
      simp only
      unfold walSaveSnap
      split
      · imodintro
        icases Hb with (%hb | #Hs)
        · ileft; ipureintro; omega
        · iright; iexact Hs
      · imodintro; iright; iapply Hm $$ %m %rfl
  · imodintro; iintro %m %hm; rw [hp'] at hm; cases hm

/-- The received snapshot's `SaveSnap`: the view's snapshot pending, its `.snap.db` saved. -/
theorem rnBaseRowK_saveSnap (sl : Option GName) (v : WalView) (σ : StorContents) (m : SnapshotMetadataM) :
    rnBaseRowK (GF := GF) sl v σ ⊢ snapSavedAt sl m.Index' -∗ rnBaseRowK sl { v with pend := some m } σ := by
  iintro #Hrow #Hs
  iunfold rnBaseRowK at Hrow
  icases Hrow with ⟨#Hb, -⟩
  iunfold rnBaseRowK
  isplitl
  · iexact Hb
  · imodintro; iintro %m' %hm
    simp only [Option.some.injEq] at hm
    subst hm; iexact Hs

/-- The apply thread's own `SaveSnap`, at an index within the handed log. -/
theorem rnBaseRowK_ownSnap (sl : Option GName) (v : WalView) (σ : StorContents) (md : SnapshotMetadataM)
    (h : uint.nat md.Index' ≤ v.l.length) :
    rnBaseRowK (GF := GF) sl v σ ⊢ rnBaseRowK sl v (walSaveSnap σ md) := by
  iintro #Hrow
  iunfold rnBaseRowK at Hrow
  icases Hrow with ⟨#Hb, #Hm⟩
  iunfold rnBaseRowK
  isplitl
  · unfold walSaveSnap
    split
    · iexact Hb
    · iunfold walBaseIn; imodintro; ileft; ipureintro; simp only [StorContents.b]; exact h
  · iexact Hm

/-- (C11) **A read `σ` is committed in `l`** (`walReadsCommitted`'s pure part): its commit within `l` and at or above
its base, and its entries from the base to the commit `l`'s. -/
def ReadCmt (σ : StorContents) (l : List LogEntry) : Prop :=
  σ.b ≤ σ.commit ∧ σ.commit ≤ l.length ∧
    ∀ i, σ.b < i → i ≤ σ.commit → (σ.ents[i - σ.b - 1]?).map LogEntry.ofEntryM = l[i - 1]?

/-- (C11) **A read `σ` is committed, and its snapshot record certified** (persistent): a committed log `l` it is
committed in (`ReadCmt`, I-W: the dist skeleton's `walOk` of `rsOf σ`), and its snapshot record's certificate
`walSnapDur sd σ` (I-S's WAL half, C10 ruling (B): the data side turns it into the record's availability). -/
def walReadOk (cl : Cluster) (sd : w64 → IProp GF) (σ : StorContents) : IProp GF :=
  iprop((∃ l : List LogEntry, isCommittedLogLb cl l ∗ ⌜ReadCmt σ l⌝) ∗ walSnapDur sd σ)

instance walReadOk_persistent (cl : Cluster) (sd : w64 → IProp GF) (σ : StorContents) :
    Persistent (walReadOk (GF := GF) cl sd σ) := by
  unfold walReadOk; infer_instance

/-- (C11, 2026-12-11; I-W at raft's level; C10, 2026-12-11: and each read's snapshot record certified, `walReadOk`)
**Every successful read of a prefix `j ≥ k` of the history is committed up to its commit index** (persistent): a
committed log `l` with the read's base at most its commit, its commit within `l`, and the entries between them `l`'s
(the dist skeleton's `walOk` of `rsOf σ`). A `Save` adds one read, of a state raft has committed through its commit
(`durCommitted`); a snapshot record's prefix reads as the one before or at a base within the handed log. The new
read's certificate is the history's (`walHistCertsK_snapCert`); a restart's older prefixes bring theirs (C9). -/
def walReadsCommitted (cl : Cluster) (sd : w64 → IProp GF) (k : Nat) (Hs : WalHist) : IProp GF :=
  iprop(□ ∀ (j : Nat) (σ : StorContents), ⌜k ≤ j ∧ j ≤ Hs.length ∧ walRead (Hs.take j) = some σ⌝ -∗
    walReadOk cl sd σ)

instance walReadsCommitted_persistent (cl : Cluster) (sd : w64 → IProp GF) (k : Nat) (Hs : WalHist) :
    Persistent (walReadsCommitted (GF := GF) cl sd k Hs) := by
  unfold walReadsCommitted; infer_instance

/-- (C11) **The WAL was handed to the live representation** (persistent), at the abstract state's name `γw` (the dist
skeleton's `walAbsU γw`) and the WAL's metadata `md` (`wal.Create`'s bytes): the handover mark discarded there. -/
def walHandedK (νk : WalNamesK GF) (γw : GName) (md : Robust.WalMeta) : IProp GF :=
  dghostVar νk.γu DFrac.discard (some (γw, md))

instance walHandedK_persistent (νk : WalNamesK GF) (γw : GName) (md : Robust.WalMeta) :
    Persistent (walHandedK (GF := GF) νk γw md) := by
  unfold walHandedK; infer_instance

instance walHandedK_timeless (νk : WalNamesK GF) (γw : GName) (md : Robust.WalMeta) :
    Timeless (walHandedK (GF := GF) νk γw md) := by
  unfold walHandedK; infer_instance

/-- (C11, 2026-12-11; ledger "the WAL's live representation is `rnDurInvK` with a WAL slot"; design §3) **The WAL
slot** of the body at the history `Hs` and synced lower bound `n`: unhanded (a first start before `Start`, and every
user that never hands over), never to be handed (the mark discarded unhanded, at a history past the fresh one: the
crash's, so that the slot's facts are persistent, `walSlotK_facts`; a handover needs the fresh flag, hence `Hs = []`),
or handed at `γw`, `md`: the WAL's whole abstract state, recomputed from the history
(`walAbsOfHist`: no second copy), and I-W of every read of the history (`walReadsCommitted`). -/
def walSlotK (cl : Cluster) (νk : WalNamesK GF) (Hs : WalHist) (n : Nat) : IProp GF :=
  iprop(dghostVar νk.γu (DFrac.own 1) (none : Option (GName × Robust.WalMeta)) ∨
    (⌜Hs ≠ []⌝ ∗ dghostVar νk.γu DFrac.discard (none : Option (GName × Robust.WalMeta))) ∨
    (∃ (γw : GName) (md : Robust.WalMeta), walHandedK νk γw md ∗
      ghostVar γw 1 (Robust.walAbsOfHist md Hs n) ∗ walReadsCommitted cl νk.sd 0 Hs))

/-- (C11) **A `SaveSnap` at or below the commit keeps a read committed** in the same log. -/
theorem ReadCmt.saveSnap {τ : StorContents} {l : List LogEntry} (m : SnapshotMetadataM)
    (hm : uint.nat m.Index' ≤ τ.commit) (h : ReadCmt τ l) : ReadCmt (walSaveSnap τ m) l := by
  unfold ReadCmt at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  unfold walSaveSnap
  split
  · exact ⟨h1, h2, h3⟩
  · next hlt =>
    simp only [StorContents.b, StorContents.commit] at hlt hm h1 h2 h3 ⊢
    refine ⟨by omega, h2, fun i hi hic => ?_⟩
    try rw [if_pos hm]
    rw [List.getElem?_drop, ← h3 i (by omega) hic]
    congr 2; omega

/-- (C11) **The durable state's records are committed** where raft's durable state is (`durCommitted`'s pure part,
the records within it by `StorageHoldsHF`). -/
theorem ReadCmt.of_holds {S : RaftState} {σ : StorContents} {fp : List EntryM} (h : StorageHoldsHF S σ)
    (hf : FullOk S.base fp) (hc : uint.nat S.commit ≤ (fp ++ S.ents).length) :
    ReadCmt σ (strip ((fp ++ S.ents).take (uint.nat S.commit))) := by
  unfold ReadCmt
  obtain ⟨h1, -, h3, -, -, h6, h7, -, -⟩ := h
  have hfl := hf.1
  have hlen : σ.commit ≤ (strip ((fp ++ S.ents).take (uint.nat S.commit))).length := by
    simp only [strip, List.length_map, List.length_take, List.length_append] at hc ⊢; omega
  refine ⟨h6, hlen, fun i hi hic => ?_⟩
  have hb : uint.nat S.base.index' ≤ σ.b := by simp only [StorContents.b]; word
  have e2 : fp.length = uint.nat S.base.index' := by word
  have e1 : (uint.Z σ.base.index' - uint.Z S.base.index').toNat = σ.b - uint.nat S.base.index' := by
    simp only [StorContents.b]; word
  rw [h3]
  simp only [strip, List.getElem?_map, List.getElem?_take, RaftState.entsFrom, List.getElem?_drop, e1]
  rw [if_pos (by omega), List.getElem?_append_right (by omega), e2]
  congr 2
  omega

open Iris.ProofMode in
/-- (C11) **The last read of `Hs` is committed** (`walReadsCommitted` at `j = |Hs|`). -/
theorem walReadsCommitted_last (cl : Cluster) (sd : w64 → IProp GF) (k : Nat) (Hs : WalHist) (hk : k ≤ Hs.length)
    (σ : StorContents) (hr : walRead Hs = some σ) :
    walReadsCommitted (GF := GF) cl sd k Hs ⊢ walReadOk cl sd σ := by
  iintro #H
  iunfold walReadsCommitted at H
  iapply H
  ipureintro
  exact ⟨hk, Nat.le_refl _, by rw [List.take_length]; exact hr⟩

open Iris.ProofMode in
/-- (C11) **A record appended: the reads stay committed**, given the new read's. -/
theorem walReadsCommitted_snoc (cl : Cluster) (sd : w64 → IProp GF) (k : Nat) (Hs : WalHist) (o : WalOp) :
    ⊢ walReadsCommitted (GF := GF) cl sd k Hs -∗
      (□ ∀ σ, ⌜walRead (Hs ++ [o]) = some σ⌝ -∗ walReadOk cl sd σ) -∗
      walReadsCommitted cl sd k (Hs ++ [o]) := by
  iintro #H #Hn
  iunfold walReadsCommitted at H
  iunfold walReadsCommitted
  imodintro
  iintro %j %σ %hj
  obtain ⟨hkj, hjl, hr⟩ := hj
  by_cases hle : j ≤ Hs.length
  · rw [List.take_append_of_le_length hle] at hr
    iapply H; ipureintro; exact ⟨hkj, hle, hr⟩
  · rw [List.take_of_length_le (by simp at hjl ⊢; omega)] at hr
    iapply Hn; ipureintro; exact hr

open Iris.ProofMode in
/-- (C11) **A record appended that reads as `f` of the last read** (`f` keeping committed reads committed). -/
theorem walReadsCommitted_snoc_map (cl : Cluster) (sd : w64 → IProp GF) (k : Nat) (Hs : WalHist) (o : WalOp)
    (hk : k ≤ Hs.length)
    (f : StorContents → StorContents) (hf : ∀ σ, walRead (Hs ++ [o]) = some σ → ∃ τ, walRead Hs = some τ ∧ σ = f τ)
    (hc : ∀ τ l, walRead Hs = some τ → ReadCmt τ l → ReadCmt (f τ) l) :
    ⊢ walReadsCommitted (GF := GF) cl sd k Hs -∗ (□ ∀ σ, ⌜walRead (Hs ++ [o]) = some σ⌝ -∗ walSnapDur sd σ) -∗
      walReadsCommitted cl sd k (Hs ++ [o]) := by
  iintro #H #Hd
  iapply walReadsCommitted_snoc $$ H
  imodintro
  iintro %σ %hr
  ihave #Hdσ := Hd $$ %σ %hr
  obtain ⟨τ, hτ, rfl⟩ := hf σ hr
  ihave Hl := walReadsCommitted_last cl sd k Hs hk τ hτ $$ H
  iunfold walReadOk at Hl
  icases Hl with ⟨⟨%l, Hl, %hl⟩, -⟩
  iunfold walReadOk
  iframe Hdσ
  iexists l; iframe Hl; ipureintro; exact hc τ l hτ hl

open Iris.ProofMode in
/-- (C11) **The slot moved to a new history and synced bound**, the reads' facts carried by `Hw`; under the
invariant's later (the certificates `sd` need not be timeless), the abstract state's ghost variable updated. -/
theorem walSlotK_update (E : CoPset) (cl : Cluster) (νk : WalNamesK GF) (Hs Hs' : WalHist) (n n' : Nat)
    (hne : Hs ≠ [] → Hs' ≠ []) :
    ⊢ ▷ walSlotK cl νk Hs n -∗ ▷ (walReadsCommitted cl νk.sd 0 Hs -∗ walReadsCommitted cl νk.sd 0 Hs') ={E}=∗
      ▷ walSlotK cl νk Hs' n' := by
  iintro Hs Hw
  iunfold walSlotK at Hs
  icases Hs with (>Hu | ⟨>%hne0, >#Hd⟩ | Hh)
  · imodintro; inext; iunfold walSlotK; ileft; iexact Hu
  · imodintro; inext; iunfold walSlotK; iright; ileft; iframe Hd; ipureintro; exact hne hne0
  · imod (later_exists_except0 (PROP := IProp GF)) $$ Hh with ⟨%γw, Hh⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hh with ⟨%md, Hh⟩
    icases Hh with ⟨>#Hh, >Hg, Hr⟩
    imod (ghostVar_update (Robust.walAbsOfHist md Hs' n') γw _) $$ Hg with Hg
    imodintro; inext
    iunfold walSlotK; iright; iright; iexists γw, md; iframe Hh Hg
    iapply Hw; iexact Hr

/-! ### The keep's commit bound (I-W; G5, ledger 5a7264a25f, amendment d772f26b3d) -/

/-- **A lower bound on the keep's commit bound** (persistent): the data store's view of the WAL's durable commit. -/
def rnCommitLb (γ : GName) (j : Nat) : IProp GF := monoNatLbOwn γ j

/-- **The keep's commit bound, frozen at the crash** (persistent): the authority discarded, so a lower bound
`rnCommitLb γ j` still checks `j ≤ c` once the generation crashed (`rnCommitFrozen_lb`). -/
def rnCommitFrozen (γ : GName) (c : Nat) : IProp GF := own γ (MonoNat.auth DFrac.discard (MaxNat.ofNat c))

instance rnCommitLb_persistent (γ : GName) (j : Nat) : Persistent (rnCommitLb (GF := GF) γ j) := by
  unfold rnCommitLb; infer_instance

instance rnCommitFrozen_persistent (γ : GName) (c : Nat) : Persistent (rnCommitFrozen (GF := GF) γ c) := by
  unfold rnCommitFrozen; infer_instance

open Iris.ProofMode in
/-- **LOCAL WORKAROUND (Perennial change pending, `notes/perennial-changes.md`, "MonoNat: discard the
authority")**: Perennial's `monoNatAuthOwn` has no discard; this is Iris's `MonoNat.auth_persist` at
Perennial's definition. To move to `Perennial/Ghost/MonoNat.lean` once G5 is green. -/
theorem rnCommit_freeze (γ : GName) (c : Nat) : ⊢ monoNatAuthOwn (GF := GF) γ 1 c ==∗ rnCommitFrozen γ c := by
  unfold monoNatAuthOwn rnCommitFrozen
  iintro H
  iapply own_update γ _ _ (MonoNat.auth_persist (MaxNat.ofNat c) (DFrac.own 1)) $$ H

open Iris.ProofMode in
/-- A lower bound gives every lower one. -/
theorem rnCommitLb_le (γ : GName) {j j' : Nat} (h : j' ≤ j) : ⊢ rnCommitLb (GF := GF) γ j -∗ rnCommitLb γ j' := by
  unfold rnCommitLb
  iintro H
  iapply monoNatLbOwn_le j' h $$ H

open Iris.ProofMode in
/-- **A lower bound is at most the frozen bound** (`MonoNat.both_dfrac_valid`). -/
theorem rnCommitFrozen_lb (γ : GName) (c j : Nat) :
    ⊢ rnCommitFrozen (GF := GF) γ c -∗ rnCommitLb γ j -∗ ⌜j ≤ c⌝ := by
  unfold rnCommitFrozen rnCommitLb monoNatLbOwn
  iintro H1 H2
  icombine H1 H2 gives %Hvalid
  ipureintro
  exact ((MonoNat.both_dfrac_valid _ _ _).mp Hvalid).2

/-- (I-W; G5) **The keep's commit bound in the live body**: some `c` bounding the durable commit at the body's
history and synced mark (`CommitBndK`), its authority whole, or frozen once the generation crashed. -/
def walCommitK (νk : WalNamesK GF) (Hs : WalHist) (n : Nat) : IProp GF :=
  iprop(∃ c : Nat, ⌜CommitBndK Hs n c⌝ ∗ (monoNatAuthOwn νk.γc 1 c ∨ (rnCommitFrozen νk.γc c ∗ crashed)))

open Iris.ProofMode in
/-- **The bound moved to a new history and mark** (pure: `commitBndK_mono` at the caller). -/
theorem walCommitK_mono (νk : WalNamesK GF) (Hs Hs' : WalHist) (n n' : Nat)
    (hc : ∀ c, CommitBndK Hs n c → CommitBndK Hs' n' c) :
    ⊢ ▷ walCommitK νk Hs n -∗ ▷ walCommitK νk Hs' n' := by
  iintro H
  inext
  iunfold walCommitK at H
  icases H with ⟨%c, %hb, H⟩
  iunfold walCommitK
  iexists c
  iframe H
  ipureintro; exact hc c hb

open Iris.ProofMode in
/-- **Raising the bound** (the live side: `notCrashed` refutes the frozen arm): at a `c'` the body's history and
mark bound, the bound raised to it if lower, and a lower bound at `c'` (the history and mark moved first, `hmv`). -/
theorem walCommitK_raise (νk : WalNamesK GF) (Hs0 Hs : WalHist) (n0 n c' : Nat)
    (hmv : ∀ c, CommitBndK Hs0 n0 c → CommitBndK Hs n c) (hc' : CommitBndK Hs n c') :
    ⊢ walCommitK νk Hs0 n0 ∗ notCrashed ==∗ walCommitK νk Hs n ∗ notCrashed ∗ rnCommitLb νk.γc c' := by
  iintro ⟨H, Hnc⟩
  iunfold walCommitK at H
  icases H with ⟨%c, %hb0, (Ha | ⟨-, Hcr⟩)⟩
  have hb := hmv c hb0
  · rcases Nat.le_total c' c with hle | hle
    · ihave #Hl := monoNatLbOwn_get νk.γc 1 c $$ Ha
      ihave #Hl' := monoNatLbOwn_le c' hle $$ Hl
      imodintro
      iframe Hnc
      isplitl [Ha]
      · iunfold walCommitK; iexists c; iframe Ha; ipureintro; exact hb
      · iunfold rnCommitLb; iexact Hl'
    · imod (mono_nat_own_update c' hle) $$ Ha with ⟨Ha, #Hl⟩
      imodintro
      iframe Hnc
      isplitl [Ha]
      · iunfold walCommitK; iexists c'; iframe Ha; ipureintro; exact hc'
      · iunfold rnCommitLb; iexact Hl
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

open Iris.ProofMode in
/-- **Freezing the bound at the crash**: with `crashed`, the authority discarded; the frozen bound and its facts. -/
theorem walCommitK_freeze (νk : WalNamesK GF) (Hs : WalHist) (n : Nat) :
    ⊢ walCommitK νk Hs n ∗ crashed ==∗ walCommitK νk Hs n ∗
      ∃ c, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c⌝ := by
  iintro ⟨H, #Hcr⟩
  iunfold walCommitK at H
  icases H with ⟨%c, %hb, (Ha | ⟨#Hf, -⟩)⟩
  · imod (rnCommit_freeze νk.γc c) $$ Ha with #Hf
    imodintro
    isplitl
    · iunfold walCommitK; iexists c; isplitr; · ipureintro; exact hb
      iright; iframe Hf Hcr
    · iexists c; iframe Hf; ipureintro; exact hb
  · imodintro
    isplitl
    · iunfold walCommitK; iexists c; isplitr; · ipureintro; exact hb
      iright; iframe Hf Hcr
    · iexists c; iframe Hf; ipureintro; exact hb

/-- **The live body** (see the file header) at the WAL `h`: the crash-aware view `vk` (half; the
other the loop's), the handed log's authority, the history `Hs` (`walHistH`) and the records `σ` it reads
as (`HistReadsK`, the view's `ViewOk` and the certificate of `recsOf`), a synced lower bound `n`, the
history's certificates, the handed logs committed, (R3-37) the records' base within the handed log or
its `.snap.db` saved (`rnBaseRowK`), the pure crash facts; and raft's side, or the crash's; (C11, 2026-12-11) and
the WAL slot (`walSlotK`). (hF0e S3b, #84
7471796484, (i) with a Bool flag) The view carries a fresh flag `f` beside it (`rnWalViewKF`, the loop's half): while
it is `true`, nothing was saved and the view is the first start's (`rnViewK0`), so a first start's slot holding the
loop's half at `true` finds the empty history here; a `Save`/`SaveSnap` sets it `false`. -/
def rnDurBodyK (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) : IProp GF :=
  iprop(∃ (vk : WalViewK) (σ : StorContents) (Hs : WalHist) (n : Nat) (f : Bool),
    ghostVar νk.ν.view (1 : Qp).half (vk, f) ∗ monoListAuthOwn νk.ν.cm 1 vk.1.l ∗
    dghostVar νk.tkn (DFrac.own 1) () ∗ walHistH h Hs true ∗ ⌜f = true → Hs = [] ∧ vk = (walView0, none)⌝ ∗
    walSnapCert γn.cl (recsOf vk.1 σ) ∗
    (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ∗ walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n ∗ rnLogLbsK γn.cl vk ∗
    rnBaseRowK (γn.snapLoc id) vk.1 σ ∗
    ⌜ViewOk vk.1 σ ∧ PendOkK vk ∧ HistOkK vk Hs n ∧ HistReadsK vk.1 σ Hs⌝ ∗
    ((raftState γn.cl id (durOf vk) ∗ rnPendK γn id νk.x vk) ∨ (crashed ∗ token νk.tk)) ∗
    walSlotK γn.cl νk Hs n ∗
    -- (I-W; G5, ledger 5a7264a25f) the keep's commit bound at the history and the synced mark
    walCommitK νk Hs n)

/-- **The crash-aware durability invariant** of the raft wrapper's WAL `h` for member `id` of the
server's cluster `γn` (see the file header): the live body, or the stop's taken state
(`rnDurInv`'s: the stop's claim, the apply thread's and the loop's tokens; and the stop's mark,
persistent: `rnTakenK`). -/
def rnDurInvK (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) : IProp GF :=
  iprop(⌜νk.ν.h = h⌝ ∗ inv rnDurKN iprop(rnDurBodyK γn id νk h ∨
    (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))

/-- **The stop took the records** (persistent): the stop's mark discarded (`rnDurK_take.law`). It
contradicts the live body. -/
def rnTakenK (νk : WalNamesK GF) : IProp GF := dghostVar νk.tkn DFrac.discard ()

instance rnDurInvK_persistent (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) :
    Persistent (rnDurInvK (GF := GF) γn id νk h) := by
  unfold rnDurInvK; infer_instance

/-- (hF0e S3b, #84 7471796484) The loop's half of the crash-aware view at the fresh flag `f` (`true` from a first
start's allocation until its first `Save`/`SaveSnap`), with its "not stopped" token. -/
def rnWalViewKF (νk : WalNamesK GF) (vk : WalViewK) (f : Bool) : IProp GF :=
  iprop(ghostVar νk.ν.view (1 : Qp).half (vk, f) ∗ token νk.ν.ok)

/-- The loop's half of the crash-aware view, with its "not stopped" token (`rnWalView`'s). (hF0e S3b, #84
7471796484) At some fresh flag (`rnWalViewKF`). -/
def rnWalViewK (νk : WalNamesK GF) (vk : WalViewK) : IProp GF :=
  iprop(∃ f : Bool, rnWalViewKF νk vk f)

/-- (hF0e, #84 7468444054) **The view a first start's `newRaftNode` allocates `rnDurInvK` at**
(`rnDurK_alloc_fresh`): the fresh WAL's view `walView0`, no snapshot in progress. The first start's slot row
`.first true …` holds the loop's half at it until the first image is committed (no `Save` yet). -/
abbrev rnViewK0 : WalViewK := (walView0, none)

/-! ## The WAL contract with the history (statements) -/

/-- **The contract's `Save`, with the history** (to be proved in the contract, from
`storage.Save.spec`, whose post has the sync's lower bound, and `walRecs_saveAU`, which appends the
record): `walSaveHist_spec`, the atomic update over the history (`walHistH`, P5 (b): no fold, no
premise; the history grows by the `Save`), committing at the history `Hs`, and on success the sync's lower bound when the batch must
sync (`walMustSync`). -/
abbrev walSaveH.law : Prop :=
  ∀ (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk), st = GoInterface.ok si →
    ∀ (sized : Bool) (q : Qp) (hp : Loc) (hs : HardStateM) (sl : GoSlice) (esL : List Loc)
      (cs : List EntryC) (Q : WalHist → IProp GF),
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗ hsOptC hp hs ∗ sl ↦*□ esL ∗
          ([∗list] l; c ∈ esL; cs, entRoC l c) ∗ ⌜∀ c ∈ cs, walSaveEntOk sized c⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (App (Val #(methods si.ty go!"Save" si.v)) (Val #hp)) (Val #sl))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗ ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc (Hs.length + 1)) ∗
            (⌜walMustSync Hs hs (cs.map EntryC.model)⌝ -∗
              (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)))) ∨
          (⌜err ≠ GoInterface.nil ∧ maxSaveBatch < (cs.map (fun c => entrySize c + 64)).sum⌝ ∗
            storage.walOpen h q ∗ walStorRd st h ∗
            (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
              @ WalFs.walAuMask, ∅
              <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
                COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>)) }}

/-- **The contract's `SaveSnap`, with the history** (to be proved in the contract, as
`walSaveH.law`): `walSaveSnapHist_spec`, the atomic update over the history (`walHistH`; the
snapshot record appended), committing at the history `Hs`, and the record synced (`SaveSnapshot` always syncs). -/
abbrev walSaveSnapH.law : Prop :=
  ∀ (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk), st = GoInterface.ok si →
    ∀ (sized : Bool) (q : Qp) (sn mp : Loc) (dq : DFrac) (m : SnapMetaC) (al : Bool)
      (Q : WalHist → IProp GF),
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ metaRoC mp m ∗
          ⌜m.index.isSome ∧ m.term.isSome ∧ storage.metaWalC m = walSnapCanon m.model al⌝ ∗
          ⌜m.model.Index' = W64 0 ∨ m.confState.isSome = true⌝ ∗
          ⌜uint.nat m.model.Index' < 2 ^ 64 - 1 ∧ (walSrvMr.encSnap m.model al).length < 2 ^ 40⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.snap m.model al]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (Val #(methods si.ty go!"SaveSnap" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗
          ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)) ∗
            walSnapRec h Hs.length m.model }}

/-! ## The invariant's steps (statements) -/

/-- **Allocation** (a first start: `walFresh`, the empty history, `walView0`, raft's state
`RaftState.init`; a restart: the records the new generation's WAL holds, all synced, at a view
`ViewOk` describes): from the history (read as `σ` at every commit from its last on, `HistReads`), every
complete prefix from the synced lower bound `n` reading records that hold the view's state, the history's
certificates, the handed
log committed and raft's durable state at the view's, the invariant, the loop's half of the view
(nothing pending) with its token, the stop's claim, the apply thread's token, the handed log's lower
bound, and the crash token. -/
abbrev rnDurK_alloc.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF) (σ : StorContents)
    (Hs : WalHist) (n : Nat) (v : WalView),
    ViewOk v σ → σ.b ≤ v.l.length → v.pend = none → DurAgrees v.S v.l →
    HistOkK (v, none) Hs n → HistReads σ Hs →
    ⊢ walHistH h Hs true -∗ walSnapCert γn.cl σ -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) -∗
      walHistCertsK γn.cl (γn.snapLoc id) sd Hs n -∗ isCommittedLogLb γn.cl v.l -∗ raftState γn.cl id v.S ={⊤}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd⌝ ∗ rnDurInvK γn id νk h ∗ rnWalViewK νk (v, none) ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν v.l ∗ token νk.tk

/-- (C9, 2026-12-11; ledger "skeleton restart side of ruling (B)") **The allocation at a restart, the WAL slot
handed** (design §3; `bootstrap.go:847-890`: `wal.Open`, `ReadAll`, the handover to `raftNode`): `rnDurK_alloc.law`'s
inputs, and the WAL's whole abstract state at the history `Open` read back, `ghostVar γw 1 (walAbsOfHist md Hs n)`,
with every read of the history committed and its snapshot record certified by `sd` (`walReadsCommitted`, all prefixes:
the image's `WOk`, `Clb` and record certificates give it, `walReadsCommitted_of_WOk`). The slot is allocated handed:
the caller keeps `walHandedK νk γw md`, which the next crash's law (`rnDurK_crashW.law`'s `walSlotFacts`) needs. -/
abbrev rnDurK_allocH.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF) (σ : StorContents)
    (Hs : WalHist) (n : Nat) (v : WalView) (γw : GName) (md : Robust.WalMeta) (c0 : Nat),
    ViewOk v σ → σ.b ≤ v.l.length → v.pend = none → DurAgrees v.S v.l →
    HistOkK (v, none) Hs n → HistReads σ Hs → CommitBndK Hs n c0 →
    ⊢ walHistH h Hs true -∗ walSnapCert γn.cl σ -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) -∗
      walHistCertsK γn.cl (γn.snapLoc id) sd Hs n -∗ isCommittedLogLb γn.cl v.l -∗ raftState γn.cl id v.S -∗
      walReadsCommitted γn.cl sd 0 Hs -∗ ghostVar γw 1 (Robust.walAbsOfHist md Hs n) ={⊤}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd⌝ ∗ rnDurInvK γn id νk h ∗ rnWalViewK νk (v, none) ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν v.l ∗ token νk.tk ∗ walHandedK νk γw md ∗
        -- (I-W; G5, ledger d772f26b3d) the keep's commit bound allocated at `c0` (piece 4's `walOpen`: the at-rest
        -- WAL's durable commit, from the boot pin)
        rnCommitLb νk.γc c0

/-- **The loop's `Save` of a batch without a snapshot** (`rnDur_save_au` with the crash side): from
the loop's half at the idle view `(v, none)`, a `Save` step to `v'` (`WalSaveStep`), the new prefix
reading the saved records (`walRead_of_fold`: their base at or below their commit) and the batch's
*enter* record saved at `γb` (`rnPendRec`, the loop keeping the saved proposition): at the commit,
the batch pending at its record's position `|Hs|` (`(v', some (v, γb, |Hs|))`), its record deposited (dropped on the crashed side), the
handed log committed (`isCommittedLogLb`), and the history `Hs` the `Save` committed at given to the
loop (`walSaveH.law`'s `Q`), with the handed log's lower bound; (P5) the last saved hard state before
the `Save` the view's (`walLastHS Hs = v.hs`: what `raft.MustSync` compared, for a commit-only batch's
*enter*). (P5 (b)) The update is the contract's, over the history: the invariant's reads give the
new prefix's (`HistReadsK` at the `Save`'s commit). -/
abbrev rnDurK_save.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (v v' : WalView) (hs : HardStateM)
    (es : List EntryM) (γb : GName) (n : NodeH) (st st' : NodeDriverState) (ms : List QMsg) (q : Qp),
    WalSaveStep v v' hs es → DurAgrees v.S v.l →
    (∀ e ∈ es, uint.nat e.Index' ≤ 2 ^ 61 - 1) → uint.nat v'.S.commit ≤ v'.S.last →
    uint.nat v.hs.Commit' ≤ uint.nat (phsNext v.hs hs).Commit' →
    ⊢ rnDurInvK γn id νk h -∗ rnWalViewK νk (v, none) -∗ isCommittedLogLb γn.cl v'.l -∗
      -- (R3-38) the batch's durable log committed through its commit (raft's `readyRest_durCommitted`)
      durCommitted γn.cl v'.S -∗
      savedPropOwn γb DFrac.discard (rnPendRec γn id νk.x v.S v'.S n st st' ms q) -∗
      rnPendRec γn id νk.x v.S v'.S n st st' ms q -∗
      -- (#92 D22, local form, E 7609771475) a pending received snapshot's record synced (its `SaveSnap`
      -- synced before returning, wal.go:1588)
      (∀ m, ⌜v.pend = some m⌝ -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc 1)) -∗
      AU <{ ∃∃ Hs : WalHist, walHistH h Hs true }>
        @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [WalOpG.save hs es]) true,
          COMM rnWalViewK νk (v', some (v, γb, Hs.length)) ∗ walCommitLb νk.ν v'.l ∗
            -- (#92 D22, E 7609929119) the `Save`'s record at its position, for the *enter*'s unsynced case
            walOpAt h Hs.length (WalOpG.save hs es) ∗
            -- (D14, ledger 2026-12-12) the history through the `Save`'s record, for the snapshot batch's `Sync`'s
            -- commit lower bound (`Skel.walCommitLb_of_lb`)
            walHistLb h (Hs ++ [WalOpG.save hs es]) ∗
            ⌜(∃ σ', walRead (Hs ++ [WalOpG.save hs es]) = some σ') ∧ walLastHS Hs = v.hs⌝ }>

/-- **The received snapshot's `SaveSnap`** (`rnDur_saveSnap_au` with the crash side): the view's
snapshot pending; the new prefix reads as the one before (its snapshot record is above the last
saved commit, `walKeep`), so the crash facts are kept; the record synced. (P5 (b)) Over the history, as the
contract's update; no base lower bound (`walBaseLb`) in the post (no caller used it). -/
abbrev rnDurK_saveSnap.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (v : WalView) (m : SnapshotMetadataM)
    (al : Bool),
    WalSnapStep v m → uint.nat m.Index' ≤ 2 ^ 61 - 1 →
    ⊢ rnDurInvK γn id νk h -∗ rnWalViewK νk (v, none) -∗ snapshotValid γn.cl (SnapshotM.mk [] m) -∗
      □ νk.sd m.Index' -∗
      -- (R3-35, S1) its `.snap.db` saved in the member's directory (the transport's, `nodeSnapLocal`)
      □ (∀ γd, ⌜γn.snapLoc id = some γd⌝ -∗ snapSaved γd m.Index') -∗
      AU <{ ∃∃ Hs : WalHist, walHistH h Hs true }> @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [WalOpG.snap m al]) true,
          COMM rnWalViewK νk ({ v with pend := some m }, none) }>

/-- **The loop's *enter*, after its `Save` returned** (`rn_enter` with the crash side): with
`notCrashed` (which refutes the crashed side), the loop's half at the pending view `(v', some (v,
γb, pos))`, its saved proposition at `γb`, two later credits (the body's later and the record's
agreement), and either the sync's
lower bound past the `Save`'s record `pos` (`walSaveH.law`'s post) or a
commit-only batch (every record that held `v.S` within `v.l`, at a commit at or below the entered hard
state's, holds `v'.S` within `v'.l`: `RaftState.next` keeps `wcommit`; the bound from `HistCommitMono`): raft enters the batch (`readyEnterLive`), the durable state moves
to `v'.S`, nothing pending; the loop gets the busy driver's state, the messages' sends and the share
`q` of the liveness it deposited back. -/
abbrev rnDurK_enter.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (v v' : WalView) (γb : GName)
    (pos : Nat) (n : NodeH) (st st' : NodeDriverState) (ms : List QMsg) (q : Qp),
    letI := srvStor (GF := GF) γn;
    (⊢ rnDurInvK γn id νk h -∗ notCrashed -∗ £ 1 -∗ £ 1 -∗ rnWalViewK νk (v', some (v, γb, pos)) -∗
      savedPropOwn γb DFrac.discard (rnPendRec γn id νk.x v.S v'.S n st st' ms q) -∗
      ((letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (pos + 1)) ∨
        -- (#92 D22, E 7609929119) unsynced: the batch's record a `Save` of no entries (`¬ walMustSync`)
        ((∃ hs0, walOpAt h pos (WalOpG.save hs0 [])) ∗
          ⌜∀ σ, ImgOk v.S v.l σ → σ.commit ≤ uint.nat v'.hs.Commit' → ImgOk v'.S v'.l σ⌝)) ={⊤}=∗
      notCrashed ∗ rnWalViewK νk (v', none) ∗ nodeDriver n γn.cl srvClusterN st' ∗
        readyMsgs γn.cl srvClusterN id ms ∗ nodeRunning n γn.cl srvClusterN q ∗
        -- (#92 D22, local form) a non-empty handed log has the first record synced (`histOk_idle_nil`): the
        -- notifyc payload (`rnWalHanded`)
        (⌜v'.l = []⌝ ∨ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc 1)))

/-- **The apply thread's own `SaveSnap`** (`rnDur_ownSnap_au` with the crash side): at an index of a
handed log `l` it learned, at the term `l` has there; every complete prefix keeps holding the state
it held (`walOwnSnap_holds`, for the pending batch's states too). (P5 (b)) Over the history, as the
contract's update; no base lower bound (`walBaseLb`) in the post (no caller used it). -/
abbrev rnDurK_ownSnap.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (md : SnapshotMetadataM)
    (l : List LogEntry) (e : LogEntry) (al : Bool),
    0 < uint.nat md.Index' → l[uint.nat md.Index' - 1]? = some e → e.term = md.Term' →
    uint.nat md.Index' ≤ 2 ^ 61 - 1 →
    ⊢ rnDurInvK γn id νk h -∗ token νk.ν.app -∗ walCommitLb νk.ν l -∗
      snapshotValid γn.cl (SnapshotM.mk [] md) -∗ □ νk.sd md.Index' -∗
      -- (#92 D22, local form, E 7609771475) the history synced past its first record (the loop's `Save` of the
      -- batch that handed `l` synced, the notifyc payload)
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc 1) -∗
      AU <{ ∃∃ Hs : WalHist, walHistH h Hs true }> @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [WalOpG.snap md al]) true,
          COMM token νk.ν.app }>

/-- **The stop takes the records and raft's state out** (`rnDur_take` with raft's state: the stop's
image holds it), the loop idle at the view `(v, none)`, with `notCrashed` and a later credit (raft's
state is under the invariant's later). (Item 2, 2026-11-28) The records with their history named and its
indices within raft's room (`HistReadOk`'s), for `Close`'s files at that history (`walFilesAt`). (Item 3,
2026-11-28) Its dangling snapshot records valid (`walDanglingValid`, for the stop image). (R3-31,
2026-11-29) And the reader's fold's commit-le of the whole history (`walCommitLe Hs`, `HistReadOk`'s at
`j = |Hs|`), what the stop image's `walFilesC` takes; the eager one stays for `Close`'s precondition.
(R3-37, 2026-11-29) The records' base within the handed log or its `.snap.db` saved (`walBaseIn`, the
body's `rnBaseRowK`), in place of the base within the handed log. (R3-38, 2026-11-30) The eager fold over the
live history (`walLive`, as `Close`'s), and the history's saved commits monotone (`walCommitMono`, `HistOkK`'s),
what the stop image's `walFilesC` takes. -/
abbrev rnDurK_take.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (v : WalView),
    v.pend = none →
    ⊢ rnDurInvK γn id νk h -∗ notCrashed -∗ £ 1 -∗ token νk.ν.stop -∗ token νk.ν.app -∗
      rnWalViewK νk (v, none) ={⊤}=∗
      notCrashed ∗ rnTakenK νk ∗ raftState γn.cl id v.S ∗ ∃ (σ : StorContents) (Hs : WalHist),
        walHistH h Hs true ∗
        ⌜walFoldChkFrom walFresh (walLive Hs) = some σ ∧ walCommitLeFrom walFresh (walLive Hs) ∧
          walIdxLe (2 ^ 61 - 1) Hs ∧ walCommitLe Hs ∧ walCommitMono Hs ∧ SnapPos Hs⌝ ∗
        ⌜StorageHoldsHF v.S σ ∧ v.l.length ≤ σ.commit ∧ σ.hs = v.hs ∧
          DurAgrees v.S v.l⌝ ∗ walBaseIn (γn.snapLoc id) σ v.l.length ∗ walSnapCert γn.cl σ ∗
        walDanglingValid γn.cl (γn.snapLoc id) Hs

/-- (P5) **The restart's handover of the WAL** (`wal.restartOk_startK`'s, for the crash-aware
durability's allocation at a restart): the open WAL's history `Hs`, the whole history synced, its indices
within raft's room, and (P5 (b), 2026-11-26: until then the records with their history, `walRecsH`, and
the eager fold's facts) what it reads as: the records `σ` (`walRead`), along a fold with its commit within
its last index (`walCommitLe`). (Row 3, 2026-11-29: until then at every commit from its last saved one on,
`HistReads`, which is false with a dangling snapshot record; the allocation derives it when there is none,
`histReads_of_noDangling`.) (Item 3, 2026-11-28) Its dangling snapshot records valid in the cluster `cl`
(`walDanglingValid`, the image's). (R3-38, 2026-11-30) Its saved commits monotone (`walCommitMono`, the files'
`walFilesC`'s, kept by the restart's drop record: `walCommitMono_restartHist`), for the invariant's `HistOkK`,
and (R3-38, item 3 closed) no dangling live snapshot record (`walNoDangling`: the drop record drops every
one, `walNoDangling_restartHist`), so the reads above the last saved commit are the read (`HistReads`).
(2026-12-12, ledger "SnapPos in the raft durability invariant's history row") Every snapshot record above index 0
(`SnapPos`, the files' `walFilesFactsC`'s, kept by the drop record: `SnapPos_restartHist`), for `HistOkK`. -/
def rnRestartWal (cl : Cluster) (sl : Option GName) (h : WalH GF) (σ : StorContents) : IProp GF :=
  iprop(∃ Hs : WalHist, walHistH h Hs true ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hs.length) ∗
    ⌜walIdxLe (2 ^ 61 - 1) Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧
      walNoDangling Hs ∧ SnapPos Hs⌝ ∗
    walDanglingValid cl sl Hs)

/-- (P5) **The crash-aware durability's allocation at a restart** (the isolated restart step, pending
the restart slot's decision on #50: `wal.restartOk` over the reader's fold): from the restart's handover
(`rnRestartWal`), the records' certificate (valid, and durable in the snapshot directory `sd`), a
committed log `l₀` the restored view `⟨S, σ.hs, none, l₀⟩` is within (`ViewOk`) and raft's durable state
`S`, the invariant at the view (nothing pending), its tokens and the handed log's lower bound, as
`rnDurK_alloc.law` at a first start. (P5-RESTART, option (B), 2026-11-26) Only the restart read's own
certificate: the invariant's certificates start from it (`walHistCertsK` at the restarted history's
length), not from the restarted history's snapshot records. (hF0e S3e, #84 7472439108: until then `rnWalViewK`,
the flag hidden) The loop's half of the view at the fresh flag `false` (`rnDurK_allocF`'s), for `newRaftNode`'s
post at `RNBoot.isFresh`. -/
abbrev rnRestartAllocK.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF) (σ : StorContents)
    (S : RaftState) (l₀ : List LogEntry),
    ViewOkB ⟨S, σ.hs, none, l₀⟩ σ →
    ⊢ rnRestartWal γn.cl (γn.snapLoc id) h σ -∗ walSnapCert γn.cl σ -∗ walSnapDur sd σ -∗ isCommittedLogLb γn.cl l₀ -∗
      raftState γn.cl id S ={⊤}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ ∗ rnDurInvK γn id νk h ∗
        rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν l₀

/-- (#92 D22) A crash callback that takes no `SnapLoneK` fact takes it (`rnDurK_crash.law`'s callback premise). -/
theorem rnDurK_cb_lift (φ : WalHist → Nat → Prop) (A : WalHist → Nat → IProp GF) :
    (∀ Hs n, A Hs n) ⊢ ∀ Hs n, ⌜φ Hs n⌝ -∗ A Hs n := by
  iintro H %Hs %n %_
  iapply H

/-- **The crash** (the deliverable for T7, `notes/etcd-dist-d6.md` §10): after the crash of the
generation (`crashed`), with the invariant's crash token and raft's crash token of the arm `νk.x`,
the WAL's crash `Φ` runs with the history borrowed (`walHistH` at the history `Hs`, the synced lower
bound `n`: T5's lemma `walHistH_crash`, whose crash view gives a complete prefix `j`, `n ≤
j ≤ |Hs|`, read as `σ`); then raft's durable state is one that `σ` holds (the pending batch entered
by `readyCrashEnter` or dropped by `nodeCrash`), with the id's vacancy, the image's snapshot
certificate and a committed log the state agrees with, within which the image's base lies
(`wal.crashImage`'s rows but the read facts and the backend's index). Or the stop had taken the
records (`rnTakenK`: the graceful stop's image, `rnDurK_take.law`, is the stopped server's, not the
crash's; a member that never stops its server excludes it).

(P8, 2026-11-25; T5's proposal (3), `notes/wal-p8-handoff.md`) The WAL's crash gives the prefix `j` and
`Φ` of whatever it reads (`walHistH_crash`, `WalRecsH.lean`: whether the read succeeds is not the WAL's
but this invariant's, `CrashReadsHold`), and the image's read facts `walReadFacts σ` come from the
invariant's `HistReadOk` (`walReadFacts_of_read`).

(P5 (a), 2026-11-26) `Φ` sees the crashed prefix's history `Hs.take j` too, and the post gives that
history `Hc` (`walRead Hc = some σ`). (P5-RESTART, option (B), 2026-11-26: until then the post had the
certificates of every snapshot record of `Hc`, `walHistCerts`, for the image route, which no caller used;
the body no longer holds those of a restarted history's records.) (Item 3, 2026-11-28) The crashed
prefix's dangling snapshot records valid (`walDanglingValid`, for the crash image). (T7 port, 2026-12-01) The
callback also sees the prefix's indices within raft's room (`walIdxLe`, the invariant's `HistOkK`, prefix-closed),
which `walHistH_crash`'s continuation asks since row 3's item 2. -/
abbrev rnDurK_crash.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (E : CoPset)
    (Φ : WalHist → StorContents → IProp GF),
    ↑rnDurKN ⊆ E → ↑srvClusterN ⊆ E \ ↑rnDurKN →
    letI := srvStor (GF := GF) γn;
    (⊢ rnDurInvK γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗ token νk.tk -∗
      nodeCrashTok γn.cl id νk.x -∗
      (∀ (Hs : WalHist) (n : Nat),
        -- (#92 D22, local form, E 7609771475) at synced mark 0, a lone snapshot record at most (`SnapLoneK`)
        ⌜n = 0 → snapLone Hs⌝ -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ={E \ ↑rnDurKN}=∗
          walHistH h Hs true ∗
          ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
            ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
                walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
              Φ (Hs.take j) σ) ={E}=∗
      (∃ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist), Φ Hc σ ∗
        raftState γn.cl id S ∗ nodeVacant γn.cl id ∗
        ⌜StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ ∧ walRead Hc = some σ⌝ ∗
        walSnapCert γn.cl σ ∗ walSnapDur νk.sd σ ∗ walDanglingValid γn.cl (γn.snapLoc id) Hc ∗
        isCommittedLogLb γn.cl l) ∨
      rnTakenK νk)


/-- (C11, 2026-12-11) **The WAL slot's persistent facts at the history `Hs`**: if the WAL was handed (at `γw`, `md`),
every read of `Hs` is committed (`walReadsCommitted`). -/
def walSlotFacts (cl : Cluster) (νk : WalNamesK GF) (Hs : WalHist) : IProp GF :=
  iprop(□ ∀ (γw : GName) (md : Robust.WalMeta), walHandedK νk γw md -∗ walReadsCommitted cl νk.sd 0 Hs)

instance walSlotFacts_persistent (cl : Cluster) (νk : WalNamesK GF) (Hs : WalHist) :
    Persistent (walSlotFacts (GF := GF) cl νk Hs) := by
  unfold walSlotFacts; infer_instance

theorem walRead_nil' : walRead [] = some walFresh := by
  first | rfl | simp [walRead, walLive, walFoldChkFrom]

open Iris.ProofMode in
/-- (C11) **The fresh history's reads are committed** (in the empty log). -/
theorem walReadsCommitted_nil (cl : Cluster) (sd : w64 → IProp GF) (k : Nat) :
    ⊢ walReadsCommitted (GF := GF) cl sd k [] := by
  iunfold walReadsCommitted
  imodintro
  iintro %j %σ %hj
  obtain ⟨-, hj0, hr⟩ := hj
  simp only [List.take_nil, walRead_nil', Option.some.injEq] at hr
  subst hr
  iunfold walReadOk
  isplitl
  · iexists []
    isplitl
    · iapply isCommittedLogLb_nil
    · ipureintro
      refine ⟨Nat.le_refl _, Nat.le_refl _, fun i hi hic => ?_⟩
      simp [walFresh, StorContents.b, StorContents.commit] at hi hic; omega
  · iunfold walSnapDur; ileft; ipureintro; rfl

open Iris.ProofMode in
/-- (C11) **The slot's facts** (`walSlotFacts`), the slot kept: an unhanded slot past the fresh history is marked
never to be handed (its mark discarded), so that no handover contradicts the facts. -/
theorem walSlotK_facts (cl : Cluster) (νk : WalNamesK GF) (Hs : WalHist) (n : Nat) :
    ⊢ walSlotK cl νk Hs n ==∗ walSlotK cl νk Hs n ∗ walSlotFacts cl νk Hs := by
  iintro Hs
  iunfold walSlotK at Hs
  icases Hs with (Hu | ⟨%hne, #Hd⟩ | ⟨%γw, %md, #Hh, Hg, #Hr⟩)
  · by_cases hne : Hs = []
    · subst hne
      imodintro
      isplitl [Hu]
      · iunfold walSlotK; ileft; iexact Hu
      · iunfold walSlotFacts; imodintro; iintro %_ %_ _
        iapply walReadsCommitted_nil
    · imod (dghostVar_persist νk.γu 1 _) $$ Hu with #Hd
      imodintro
      isplitl
      · iunfold walSlotK; iright; ileft; iframe Hd; ipureintro; exact hne
      · iunfold walSlotFacts; imodintro; iintro %γw %md #Hh
        iunfold walHandedK at Hh
        icombine Hd Hh gives %H
        cases H.2
  · imodintro
    isplitl
    · iunfold walSlotK; iright; ileft; iframe Hd; ipureintro; exact hne
    · iunfold walSlotFacts; imodintro; iintro %γw' %md' #Hh'
      iunfold walHandedK at Hh'
      icombine Hd Hh' gives %H
      cases H.2
  · imodintro
    isplitl [Hg]
    · iunfold walSlotK; iright; iright; iexists γw, md; iframe Hh Hg Hr
    · iunfold walSlotFacts; imodintro; iintro %_ %_ _; iexact Hr

/-- (C11, 2026-12-11; ledger "the WAL's live representation is `rnDurInvK` with a WAL slot", item 5, option (a))
**The crash, with the WAL slot's facts** (`rnDurK_crash.law`, whose callback also gets `walSlotFacts` at the history
it is given: the dist's live WAL crash needs I-W of the crashed history, `walLive_crash`). `rnDurK_crash.law` is its
case of a callback that drops them. -/
abbrev rnDurK_crashW.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (E : CoPset)
    (Φ : WalHist → StorContents → IProp GF),
    ↑rnDurKN ⊆ E → ↑srvClusterN ⊆ E \ ↑rnDurKN →
    letI := srvStor (GF := GF) γn;
    (⊢ rnDurInvK γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗ token νk.tk -∗
      nodeCrashTok γn.cl id νk.x -∗
      (∀ (Hs : WalHist) (n : Nat),
        -- (#92 D22, local form, E 7609771475) at synced mark 0, a lone snapshot record at most (`SnapLoneK`)
        ⌜n = 0 → snapLone Hs⌝ -∗
        -- (C11) the WAL slot's facts at `Hs`: once handed, every read of `Hs` committed
        walSlotFacts γn.cl νk Hs -∗
        -- (I-W; G5, ledger d772f26b3d) the keep's commit bound, frozen, with the facts that make it K1's
        -- `walDurCommitGe` of `walAbsOfHist md Hs n` (`HistOkK0`'s monotone commits, reads defined from `n` on)
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ={E \ ↑rnDurKN}=∗
          walHistH h Hs true ∗
          ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
            ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
                walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
              Φ (Hs.take j) σ) ={E}=∗
      (∃ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist), Φ Hc σ ∗
        raftState γn.cl id S ∗ nodeVacant γn.cl id ∗
        ⌜StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ ∧ walRead Hc = some σ⌝ ∗
        walSnapCert γn.cl σ ∗ walSnapDur νk.sd σ ∗ walDanglingValid γn.cl (γn.snapLoc id) Hc ∗
        isCommittedLogLb γn.cl l) ∨
      rnTakenK νk)

/-- (I-W; G5, ledger d772f26b3d) **Minting a durable-commit lower bound**: a prefix `Hp` of the history
(`walHistLb`) synced to its length and reading `σ`: the invariant raises its synced mark to `|Hp|` if lower and its
commit bound to `σ.commit`, and gives the bound's lower bound; the loop's half of the view (whose token refutes
the stop's taken state) passed through. Called after raft.go:291's `Sync` of a snapshot batch,
before the `notifyc` send (D14's mint point: `rnSnapSent1`). -/
abbrev rnDurK_commitLb.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (vk : WalViewK) (Hp : WalHist)
    (σ : StorContents),
    walRead Hp = some σ →
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ notCrashed -∗ £ 1 -∗ rnWalViewK νk vk -∗ walHistLb h Hp -∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hp.length) ={⊤}=∗
      notCrashed ∗ rnWalViewK νk vk ∗ rnCommitLb νk.γc σ.commit

/-- (C11, 2026-12-11; ledger "the WAL's live representation is `rnDurInvK` with a WAL slot", item 4) **The handover
at `Start`** (design §3; first start: `server.go:531`, before `go s.run()`): from the invariant and the loop's half of
the view at the fresh flag `true` (nothing saved: the history empty), the WAL's whole abstract state at the unsaved
WAL (`made md [] 0`, `walAbsOfHist md [] 0`) goes into the body's slot, which gives the persistent mark
`walHandedK νk γw md`; or the slot was handed already (at some `γw'`, `md'`) and the state is given back. -/
abbrev rnDurK_handover.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (vk : WalViewK) (γw : GName) (md : Robust.WalMeta)
    (E : CoPset),
    ↑rnDurKN ⊆ E →
    ⊢ rnDurInvK γn id νk h -∗ rnWalViewKF νk vk true -∗ ghostVar γw 1 (Robust.walAbsOfHist md [] 0) ={E}=∗
      rnWalViewKF νk vk true ∗
        (walHandedK νk γw md ∨
          (∃ (γw' : GName) (md' : Robust.WalMeta), walHandedK νk γw' md' ∗
            ghostVar γw 1 (Robust.walAbsOfHist md [] 0)))

end defs

end EtcdGrove
end Perennial
