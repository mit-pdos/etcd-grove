/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M0 scaffolding; branch `robust-scaffold/2026-12-09`, not for landing until coordinator-E,
and Frans through 03, have ruled on its texts).** The pure layer of `notes/etcd-robust-plan.md` §§2.3-2.4 as revised by
`/shared/tmp/zeldovich-proving-3/etcd-robust-coupling.md` (2026-12-09), every lemma proved (no `sorry` here):

- `WalAbs`, `walAbsCrash`: the WAL component's internal vocabulary (its `walRep`'s abstract state), op-granular: a
  crash keeps any prefix of the written `Save`s at least the synced one (risk (a): a first `Save` may be born by the
  crash).
- `DataAbs`, `dataAbsCrash`: the data component's internal vocabulary (n2os's P1/P2): the durable backend, an unsynced
  commit (a crash keeps either), the durable received images (a `GMap`, so ghost-storable).
- `WalFresh`, `DbFresh`, `phaseOk`: the member's lifecycle phase until its birth (the first durable `Save`), the only
  pure relation between the components (coupling revision §4.1). The contents' relation is carried by the
  components' certificates and read once at restart (`imageOk_of_certs`, not here).
- `MemberDur`, `DiskImage`, `absOf`: the member's abstract durable state, what boot reads.
-/
module

public import Proof.go_etcd_io.raft.v3.NodeApiVocabCore
public import Proof.go_etcd_io.raft.v3.Protocol.RaftState
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open go_etcd_io.raft.v3

section abs
variable [GooseExts]

/-! ## The WAL directory's abstract state -/

/-- The WAL's metadata (`wal.Create`'s `metadata` bytes: the member and cluster ids). -/
abbrev WalMeta := List w8

/-- **The WAL directory's abstract state** (§2.3, made op-granular by risk (a) of the coupling revision, n4b
2026-12-09: a whole unsynced `Save` may survive a crash, `GooseLang/Ext/AbsDisk/Impl.lean:115-119,197-200`,
`WalRecsH.lean:173-182`). `none`: no WAL a restart reads. `made md H m`: a WAL created with metadata `md`; `H` lists
the contents a restart reads after each `Save` record written since (`H[j-1]` at prefix `j`, no `Save` at prefix
`0`); `m ≤ |H|` is the sync mark. A crash keeps a prefix `j` with `m ≤ j ≤ |H|`. -/
inductive WalAbs where
  | none
  | made (md : WalMeta) (H : List StorContents) (m : Nat)

/-- **What a crash does to the WAL's abstract state**: a prefix at least the synced one survives, synced. -/
def walAbsCrash : WalAbs → WalAbs → Prop
  | .none, w' => w' = .none
  | .made md H m, w' => ∃ j, m ≤ j ∧ j ≤ H.length ∧ w' = .made md (H.take j) j

/-- Well-formed: the mark is within the history. -/
def WalAbs.wf : WalAbs → Prop
  | .made _ H m => m ≤ H.length
  | _ => True

/-- At rest: everything written is synced. -/
def WalAbs.rest : WalAbs → Prop
  | .made _ H m => m = H.length
  | _ => True

/-- The contents a restart reads (`ReadAll`), if a `Save` is there. -/
def WalAbs.contents? : WalAbs → Option StorContents
  | .made _ H _ => H.getLast?
  | _ => .none

/-! ## The data directory's abstract state -/

/-- **The data directory's abstract state** (§2.3; n2os's P1/P2, 2026-12-09): the durable backend `db` (`none`:
absent, or only bbolt's own init leftovers), a backend commit written but not yet synced (`pend`: between
`writeMeta`'s write and its `fdatasync`, `tx.go:615-624`, a crash keeps either; the WAL's `pend` situation), and the
received images whose files are durable (`member/snap/<i>.snap.db` after the directory's sync; files still pending,
`SaveDBFrom`'s before its sync and `ReleaseSnapDBs`' removals before theirs, stay inside the component's
representation). `snaps` is a `GMap`, so that the state can be held in a ghost variable. -/
structure DataAbs where
  db : Option backend.Data
  pend : Option backend.Data
  snaps : GMap w64 backend.Data

/-- No received image. -/
def DataAbs.noSnaps (d : DataAbs) : Prop := ∀ i, d.snaps !! i = .none

/-- The empty data directory. -/
def DataAbs.empty : DataAbs := ⟨.none, .none, ∅⟩

/-- The backends a crash may leave: the durable one, or the pending commit's. -/
def DataAbs.dbOut (d : DataAbs) (D : backend.Data) : Prop := d.db = some D ∨ d.pend = some D

/-- At rest: no pending commit. -/
def DataAbs.rest (d : DataAbs) : Prop := d.pend = .none

/-- **What a crash does to the data directory's abstract state**: the pending commit, if any, is kept or lost
(commits are otherwise atomic, `BoltCrashDb`; a received image's rename in flight is resolved inside the
component). -/
def dataAbsCrash (d d' : DataAbs) : Prop :=
  d' = { d with pend := .none } ∨ ∃ D, d.pend = some D ∧ d' = { d with db := some D, pend := .none }

/-! ## The member's lifecycle phase (the coupling revision, §4.1) -/

/-- **The WAL's lifecycle while no `Save` is durable** (`etcd-robust-coupling.md` §3.1): no WAL a restart reads, or a
durable WAL with no `Save`. After the first durable `Save` the WAL exports the persistent `walSaved` instead. -/
inductive WalFresh where
  | none
  | unsaved (md : WalMeta)
  /-- **A pending birth** (risk (a), adopted 2026-12-09): a first `Save` written, none synced. A crash may leave the
  WAL unsaved or born (`walAbsCrash_unborn`), so from the write on the member must hold what the born state needs. -/
  | pending (md : WalMeta)

/-- **The backend's lifecycle before the member's birth** (§3.2): no usable `db`, or a stage `D` of it. After the
birth the data component exports the persistent `dataBorn` instead. -/
inductive DbFresh where
  | absent
  | stage (D : backend.Data)

/-- The one fact of the data component the phase is stated over (R3, narrowed by §7 (a): an interrupted bbolt
init, init's empty database, or the meta bucket alone; `dbLeft`'s `blank = false` cases). -/
structure CoupleCtx where
  preCreate : backend.Data → Prop

/-- (D7, 2026-12-09) **A live backend**: its `meta` bucket present. `mvcc.NewStore` creates it and commits durably
(`mvcc/kvstore.go:119-125`) before the first `Save`; no commit deletes it (the only bucket deletion is
`TrimClusterFromBackend`'s of `cluster`, uncalled; defrag copies every bucket). Implies a non-empty backend
(`dbLive_ne`), which refutes a crash's torn `init` (`fileHoldsMDurCI`). -/
def dbLive (D : backend.Data) : Prop := (D !! go!"meta").isSome

theorem dbLive_ne {D : backend.Data} (h : dbLive D) : D ≠ ∅ := by
  rintro rfl
  simp [dbLive] at h

/-- **The pure lifecycle relation** the member invariant keeps until the birth (§4.1): a backend left with no WAL is
a pre-`wal.Create` stage. The contents' relation (WAL records, backend data, received images) is carried by the
components' certificates, not here (§4.2), and read once at restart (`imageOk_of_certs`). -/
def phaseOk (C : CoupleCtx) : WalFresh → DbFresh → Prop
  | .none, .absent => True
  | .none, .stage D => C.preCreate D
  | .unsaved _, _ => True
  /- (D1b, 2026-12-09) at a pending birth the backend is not empty: `NewServer` commits `mvcc.New`'s and the auth
  store's buckets durably (`ForceCommit`, `mvcc/kvstore.go:119-125`, `auth/store.go:1007`) before `Start` reaches the
  first `Save` (`raft.go:276`); only `unsaved` can meet a durably empty backend (the batched `CreateMetaBucket`). -/
  | .pending _, b => ∃ D, b = .stage D ∧ dbLive D

/-! ## The member's abstract durable state -/

/-- The durable part of an image the abstract state determines: the WAL's contents `σ`, the backend's data `D`, and
(R1-slot ruling (a), 2026-12-09) raft's durable state `S`, which the disk does not determine (`StorageHoldsHF S σ`
leaves `S.commit` and `S`'s entries below `σ.base` free) but which the image's WAL rows and the protocol's
`raftState` share: the abstract state is where disk and protocol state agree on it. (C2, approved 2026-12-09) Not the
WAL's metadata nor the received images: they stay the components' state (`WalAbs.made md`, `DataAbs.snaps`); the
member's id is pinned by the image's files row and the cluster id is no protocol fact, and a restart reads the one
received image it opens through the certificates (`snapOk`, `imageOk_of_certs`). -/
structure DiskImage where
  σ : StorContents
  D : backend.Data
  S : RaftState

/-- **The member's abstract durable state** (§2.4): a first start, or an image. -/
inductive MemberDur where
  | fresh
  | image (w : DiskImage)

/-- The member's abstract state of its components', at raft's durable state `S` (the protocol side's: no component
determines it, `DiskImage`). -/
def absOf (S : RaftState) : WalAbs → DataAbs → MemberDur
  | .made _ H _, d => match H.getLast?, d.db with
      | some σ, some D => .image ⟨σ, D, S⟩
      | _, _ => .fresh
  | _, _ => .fresh

/-! ## Pure lemmas -/

theorem walAbsCrash_rest {w w' : WalAbs} (h : walAbsCrash w w') : w'.rest := by
  cases w with
  | none => subst h; trivial
  | made md H m =>
    obtain ⟨j, -, hj, rfl⟩ := h
    simp only [WalAbs.rest, List.length_take]; omega

theorem walAbsCrash_wf {w w' : WalAbs} (h : walAbsCrash w w') : w'.wf := by
  cases w with
  | none => subst h; trivial
  | made md H m =>
    obtain ⟨j, -, hj, rfl⟩ := h
    simp only [WalAbs.wf, List.length_take]; omega

/-- A crash of a WAL at rest changes nothing. -/
theorem walAbsCrash_of_rest {w w' : WalAbs} (hr : w.rest) (h : walAbsCrash w w') : w' = w := by
  cases w with
  | none => exact h
  | made md H m =>
    simp only [WalAbs.rest] at hr
    obtain ⟨j, hmj, hj, rfl⟩ := h
    have : j = H.length := by omega
    subst this; simp [hr]

/-- **Crash idempotence**: a second crash changes nothing. -/
theorem walAbsCrash_idem {w w' w'' : WalAbs} (h : walAbsCrash w w') (h' : walAbsCrash w' w'') : w'' = w' :=
  walAbsCrash_of_rest (walAbsCrash_rest h) h'

/-- A well-formed WAL may crash (the relation is total on well-formed states). -/
theorem walAbsCrash_total {w : WalAbs} (hw : w.wf) : ∃ w', walAbsCrash w w' := by
  cases w with
  | none => exact ⟨_, rfl⟩
  | made md H m => exact ⟨_, H.length, hw, Nat.le_refl _, rfl⟩

theorem walAbsCrash_none {w' : WalAbs} : walAbsCrash .none w' ↔ w' = .none := Iff.rfl

/-- A crash keeps the metadata and a prefix of the history containing the synced part. -/
theorem walAbsCrash_made {md : WalMeta} {H : List StorContents} {m : Nat} {w' : WalAbs} :
    walAbsCrash (.made md H m) w' ↔ ∃ j, m ≤ j ∧ j ≤ H.length ∧ w' = .made md (H.take j) j := Iff.rfl

/-- **Born by the crash** (risk (a)): a created WAL with no synced `Save` and some written one crashes to no `Save`
or to a prefix with one. -/
theorem walAbsCrash_unborn {md : WalMeta} {H : List StorContents} {w' : WalAbs} (h : walAbsCrash (.made md H 0) w') :
    w' = .made md [] 0 ∨ ∃ j, 0 < j ∧ j ≤ H.length ∧ w' = .made md (H.take j) j := by
  obtain ⟨j, -, hj, rfl⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact .inl (by simp)
  · exact .inr ⟨j, hpos, hj, rfl⟩

theorem dataAbsCrash_rest {d d' : DataAbs} (h : dataAbsCrash d d') : d'.rest := by
  rcases h with rfl | ⟨D, -, rfl⟩ <;> rfl

theorem dataAbsCrash_of_rest {d d' : DataAbs} (hr : d.rest) (h : dataAbsCrash d d') : d' = d := by
  rcases h with rfl | ⟨D, hD, -⟩
  · cases d; simp only [DataAbs.rest] at hr; subst hr; rfl
  · simp only [DataAbs.rest] at hr; rw [hr] at hD; cases hD

/-- **Crash idempotence** for the data directory. -/
theorem dataAbsCrash_idem {d d' d'' : DataAbs} (h : dataAbsCrash d d') (h' : dataAbsCrash d' d'') : d'' = d' :=
  dataAbsCrash_of_rest (dataAbsCrash_rest h) h'

theorem dataAbsCrash_total (d : DataAbs) : ∃ d', dataAbsCrash d d' := ⟨_, .inl rfl⟩

/-- A crash keeps the received images, and leaves a backend a crash of `d` may leave. -/
theorem dataAbsCrash_snaps {d d' : DataAbs} (h : dataAbsCrash d d') : d'.snaps = d.snaps := by
  rcases h with rfl | ⟨D, -, rfl⟩ <;> rfl

theorem dataAbsCrash_dbOut {d d' : DataAbs} (h : dataAbsCrash d d') {D : backend.Data} (hD : d'.dbOut D) :
    d.dbOut D := by
  rcases h with rfl | ⟨D', hD', rfl⟩
  · rcases hD with h | h
    · exact .inl h
    · cases h
  · rcases hD with h | h
    · cases h; exact .inr hD'
    · cases h

theorem dataAbsCrash_db_some {d d' : DataAbs} (h : dataAbsCrash d d') (hd : ∃ D, d.db = some D) :
    ∃ D, d'.db = some D := by
  rcases h with rfl | ⟨D', -, rfl⟩
  · exact hd
  · exact ⟨D', rfl⟩

theorem noSnaps_crash {d d' : DataAbs} (h : dataAbsCrash d d') (hs : d.noSnaps) : d'.noSnaps := by
  intro i; rw [dataAbsCrash_snaps h]; exact hs i

/-- **The first-start collapse**: a WAL with no `Save` record is a fresh member. -/
theorem absOf_fresh_of_noSave {w : WalAbs} (hw : w.contents? = .none) (d : DataAbs) (S : RaftState) :
    absOf S w d = .fresh := by
  cases w with
  | none => rfl
  | made md H m =>
    simp only [WalAbs.contents?] at hw
    simp [absOf, hw]

/-- A WAL whose history is empty stays so across a crash (no `Save` was written). -/
theorem walAbsCrash_noSave {md : WalMeta} {m : Nat} {w' : WalAbs} (h : walAbsCrash (.made md [] m) w') :
    w' = .made md [] 0 := by
  obtain ⟨j, -, hj, rfl⟩ := h
  simp at hj; subst hj; rfl

/-! ## The phase's transitions (the first start, §2.6's table), pure -/

/-- `removeBackendDurably`: any WAL phase with no backend. -/
theorem phaseOk_removeBackend (C : CoupleCtx) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) :
    phaseOk C k .absent := by
  cases k with
  | none => trivial
  | unsaved md => trivial
  | pending md => exact absurd rfl (hk md)

/-- `wal.Discard` (`unsaved → none`) with no backend. -/
theorem phaseOk_discard (C : CoupleCtx) (md : WalMeta) (_h : phaseOk C (.unsaved md) .absent) :
    phaseOk C .none .absent := trivial

/-- `bootstrapBackend` with no WAL: the backend opened or created is a pre-`Create` stage. -/
theorem phaseOk_openBackend (C : CoupleCtx) {D₀ : backend.Data} (hD : C.preCreate D₀) :
    phaseOk C .none (.stage D₀) := hD

/-- `wal.Create` (`none → unsaved`): asks nothing of the backend. -/
theorem phaseOk_create (C : CoupleCtx) (md : WalMeta) (b : DbFresh) : phaseOk C (.unsaved md) b := by
  cases b <;> trivial

/-- A commit before the birth: an unsaved WAL asks nothing of the backend. -/
theorem phaseOk_commit_unsaved (C : CoupleCtx) (md : WalMeta) (b b' : DbFresh) (_h : phaseOk C (.unsaved md) b) :
    phaseOk C (.unsaved md) b' := phaseOk_create C md b'

/-- The WAL's phase of its abstract state, while no `Save` record is written. -/
def WalAbs.fresh? : WalAbs → Option WalFresh
  | .none => some .none
  | .made md [] _ => some (.unsaved md)
  | .made md (_ :: _) 0 => some (.pending md)
  | .made _ (_ :: _) (_ + 1) => .none

/-- Born: a non-blank `Save` is synced (F12 T5, #84 7578369718): some read of the synced prefix is not the blank
`walFresh`. Go's `Unsaved` (`unsaved.go`) calls a WAL saved once any state record is in it, and `wal.Save` writes
nothing on an empty state with no entries (`wal.go`, `Save`'s early return), so a synced prefix that reads blank is an
unsaved WAL. (E's text `H[m]? ≠ some walFresh` reads the last synced read; this is the same on every history Go writes,
where a read never returns to blank, and it is stable under a crash's prefix without a lemma about `walRead`.) A
`made` state whose synced reads are all blank and non-empty has no phase (`fresh?` is `none` there and it is not
born): Go never reaches it, and no invariant arm holds it (`compWalLife`). -/
def WalAbs.born : WalAbs → Prop
  | .made _ H m => ∃ c ∈ H.take m, c ≠ EtcdGrove.walFresh
  | _ => False

/-- A born state's synced prefix is non-empty. -/
theorem WalAbs.born_made {w : WalAbs} (hb : w.born) : ∃ md c H m, w = .made md (c :: H) (m + 1) := by
  cases w with
  | none => exact absurd hb id
  | made md H m =>
    obtain ⟨c, hc, -⟩ := hb
    cases H with
    | nil => simp at hc
    | cons c' H =>
      cases m with
      | zero => simp at hc
      | succ m => exact ⟨md, c', H, m, rfl⟩

/-- **A pending birth crashes to unsaved, born, or (a blank `Save` kept: Go writes none) blank-synced.** -/
theorem walAbsCrash_pending {w w' : WalAbs} {md : WalMeta} (h : walAbsCrash w w') (hk : w.fresh? = some (.pending md)) :
    w'.fresh? = some (.unsaved md) ∨ w'.born ∨ ∃ H j, w' = .made md H j ∧ ∀ c ∈ H.take j, c = EtcdGrove.walFresh := by
  cases w with
  | none => cases hk
  | made md' H m =>
    cases H with
    | nil => simp [WalAbs.fresh?] at hk
    | cons σ H =>
      cases m with
      | succ m => simp [WalAbs.fresh?] at hk
      | zero =>
        simp only [WalAbs.fresh?, Option.some.injEq, WalFresh.pending.injEq] at hk
        subst hk
        rcases walAbsCrash_unborn h with rfl | ⟨j, hj, -, rfl⟩
        · exact .inl rfl
        · by_cases hb : ∃ c ∈ (σ :: H).take j, c ≠ EtcdGrove.walFresh
          · exact .inr (.inl (by simpa [WalAbs.born, List.take_take] using hb))
          · refine .inr (.inr ⟨_, j, rfl, ?_⟩)
            intro c hc
            rw [List.take_take, Nat.min_self] at hc
            exact Classical.byContradiction fun hne => hb ⟨c, hc, hne⟩

/-- **Born stays born** across a crash. -/
theorem walAbsCrash_born {w w' : WalAbs} (h : walAbsCrash w w') (hb : w.born) : w'.born := by
  cases w with
  | none => cases hb
  | made md H m =>
    obtain ⟨j, hmj, hj, rfl⟩ := h
    obtain ⟨c, hc, hne⟩ := hb
    refine ⟨c, ?_, hne⟩
    rw [List.take_take, Nat.min_self]
    exact List.take_subset_take_left H hmj hc

/-- A crash keeps a fresh WAL's phase (no `Save` written; with one written, `walAbsCrash_unborn` applies). -/
theorem walAbsCrash_fresh {w w' : WalAbs} {k : WalFresh} (h : walAbsCrash w w') (hk : w.fresh? = some k)
    (hnp : ∀ md, k ≠ .pending md) : w'.fresh? = some k := by
  cases w with
  | none => subst h; exact hk
  | made md H m =>
    cases H with
    | nil => rw [walAbsCrash_noSave h]; exact hk
    | cons σ H =>
      cases m with
      | zero => simp only [WalAbs.fresh?, Option.some.injEq] at hk; exact absurd hk.symm (hnp md)
      | succ m => cases hk

/-- The first `Save`'s write (`unsaved → pending`) needs a live backend (D1b, D7: `mvcc.New`'s committed `meta` bucket),
which the image restarts from. -/
theorem phaseOk_firstWrite (C : CoupleCtx) (md : WalMeta) {D : backend.Data} (hD : dbLive D) :
    phaseOk C (.pending md) (.stage D) :=
  ⟨D, rfl, hD⟩

end abs

end Robust
end EtcdGrove
end Perennial
