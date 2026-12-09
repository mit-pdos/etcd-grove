/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M0 scaffolding; branch `robust-scaffold/2026-12-09`, not for landing until coordinator-E,
and Frans through 03, have ruled on its texts).** The pure layer of `notes/etcd-robust-plan.md` §§2.3-2.4: the two
storage components' abstract states, their crash relations, the member's coupling `couple` and its abstract durable
state `MemberDur`, with every pure lemma proved (no `sorry` in this file).

- `WalAbs`: the WAL directory (§2.3). `saved` carries the synced contents `σ` and the batch a `Save` has written but
  not yet synced (`pend`): a crash keeps either (a torn `Save` reads back as none, the fork's fix; a whole unsynced one
  may survive). That is the plan's `walReadCrash` made concrete at batch granularity.
- `DataAbs`: the data directory with the backend (§2.3): the durable backend `db` (`none`: no usable `db`), and the
  received images present, by index.
- `couple`: the pure relation the member keeps between them (§2.4), over two facts the data component owns
  (`CoupleCtx`: which data is a pre-`wal.Create` stage of the constructors' schema, and a backend's consistent
  index), so that this file names no file-level or mvcc definition.
-/
module

public import Proof.go_etcd_io.raft.v3.NodeApiVocabCore
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt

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

/-- **The WAL directory's abstract state** (§2.3). `none`: no WAL a restart reads (`wal.Exist` may answer either way,
and if `true`, `wal.Unsaved` answers `true`); `unsaved md`: a durable WAL with no `Save` (`Exist` and `Unsaved` both
`true`); `saved md σ pend`: a WAL whose synced records read back as `σ`, with `pend` the written, unsynced batch. -/
inductive WalAbs where
  | none
  | unsaved (md : WalMeta)
  | saved (md : WalMeta) (σ : StorContents) (pend : Option StorContents)

/-- **What a crash does to the WAL's abstract state**: nothing, but that the pending batch is either kept or lost. -/
def walAbsCrash : WalAbs → WalAbs → Prop
  | .none, w' => w' = .none
  | .unsaved md, w' => w' = .unsaved md
  | .saved md σ p, w' => w' = .saved md σ .none ∨ ∃ σp, p = some σp ∧ w' = .saved md σp .none

/-- At rest: no pending batch. -/
def WalAbs.rest : WalAbs → Prop
  | .saved _ _ p => p = .none
  | _ => True

/-- The contents a restart reads (`ReadAll`), if any. -/
def WalAbs.contents? : WalAbs → Option StorContents
  | .saved _ σ _ => some σ
  | _ => .none

/-! ## The data directory's abstract state -/

/-- **The data directory's abstract state** (§2.3): the durable backend (`none`: absent, or only bbolt's own init
leftovers) and the received images present (`member/snap/<i>.snap.db`), by index. -/
structure DataAbs where
  db : Option backend.Data
  snaps : Nat → Option backend.Data

/-- No received image. -/
def DataAbs.noSnaps (d : DataAbs) : Prop := ∀ i, d.snaps i = .none

/-- The empty data directory. -/
def DataAbs.empty : DataAbs := ⟨.none, fun _ => .none⟩

/-- **What a crash does to the data directory's abstract state**: nothing (commits are atomic, `BoltCrashDb`; a
rename in flight is resolved inside the component). -/
def dataAbsCrash (d d' : DataAbs) : Prop := d' = d

/-! ## The coupling -/

/-- The two facts of the data component the coupling is stated over. -/
structure CoupleCtx where
  /-- `D` is a stage of the constructors' schema before `wal.Create` returned (R3). -/
  preCreate : backend.Data → Prop
  /-- `D`'s consistent index. -/
  ci : backend.Data → Nat

/-- A WAL contents' live snapshot record above the backend's index has its image among the received ones. -/
def snapRows (C : CoupleCtx) (σ : StorContents) (d : DataAbs) : Prop :=
  ∀ s D, σ.snap = some s → d.db = some D → C.ci D < uint.nat s.Metadata'.Index' →
    ∃ Di, d.snaps (uint.nat s.Metadata'.Index') = some Di

/-- **The member's coupling of its two components** (§2.4). -/
def couple (C : CoupleCtx) : WalAbs → DataAbs → Prop
  | .none, d => d.noSnaps ∧ ∀ D, d.db = some D → C.preCreate D
  | .unsaved _, d => d.noSnaps
  | .saved _ σ p, d => (∃ D, d.db = some D) ∧ snapRows C σ d ∧ ∀ σp, p = some σp → snapRows C σp d

/-! ## The member's abstract durable state -/

/-- The durable part of an image the abstract state determines: the WAL's metadata and contents, the backend's data,
the received images. The protocol-level witnesses (raft's state, the applied log, the membership) are `memberProto`'s,
not the disk's. -/
structure DiskImage where
  md : WalMeta
  σ : StorContents
  D : backend.Data
  snaps : Nat → Option backend.Data

/-- **The member's abstract durable state** (§2.4): a first start, or an image. -/
inductive MemberDur where
  | fresh
  | image (w : DiskImage)

/-- The member's abstract state of its components' (at rest). -/
def absOf : WalAbs → DataAbs → MemberDur
  | .saved md σ _, d => match d.db with
      | some D => .image ⟨md, σ, D, d.snaps⟩
      | .none => .fresh
  | _, _ => .fresh

/-! ## Pure lemmas -/

theorem walAbsCrash_rest {w w' : WalAbs} (h : walAbsCrash w w') : w'.rest := by
  cases w with
  | none => subst h; trivial
  | unsaved md => subst h; trivial
  | saved md σ p =>
    rcases h with rfl | ⟨σp, -, rfl⟩ <;> rfl

/-- A crash of a WAL at rest changes nothing. -/
theorem walAbsCrash_of_rest {w w' : WalAbs} (hr : w.rest) (h : walAbsCrash w w') : w' = w := by
  cases w with
  | none => exact h
  | unsaved md => exact h
  | saved md σ p =>
    simp only [WalAbs.rest] at hr; subst hr
    rcases h with rfl | ⟨σp, hp, -⟩
    · rfl
    · cases hp

/-- **Crash idempotence**: a second crash changes nothing. -/
theorem walAbsCrash_idem {w w' w'' : WalAbs} (h : walAbsCrash w w') (h' : walAbsCrash w' w'') : w'' = w' :=
  walAbsCrash_of_rest (walAbsCrash_rest h) h'

/-- Every WAL may crash (the relation is total). -/
theorem walAbsCrash_total (w : WalAbs) : ∃ w', walAbsCrash w w' := by
  cases w with
  | none => exact ⟨_, rfl⟩
  | unsaved md => exact ⟨_, rfl⟩
  | saved md σ p => exact ⟨_, .inl rfl⟩

/-- A crash keeps the WAL's kind and metadata. -/
theorem walAbsCrash_none {w' : WalAbs} : walAbsCrash .none w' ↔ w' = .none := Iff.rfl

theorem walAbsCrash_unsaved {md : WalMeta} {w' : WalAbs} : walAbsCrash (.unsaved md) w' ↔ w' = .unsaved md :=
  Iff.rfl

/-- What a crash keeps of a saved WAL: the synced contents, or the pending batch's. -/
theorem walAbsCrash_saved {md : WalMeta} {σ : StorContents} {p : Option StorContents} {w' : WalAbs} :
    walAbsCrash (.saved md σ p) w' ↔ ∃ σ', (σ' = σ ∨ p = some σ') ∧ w' = .saved md σ' .none := by
  constructor
  · rintro (rfl | ⟨σp, hp, rfl⟩)
    · exact ⟨σ, .inl rfl, rfl⟩
    · exact ⟨σp, .inr hp, rfl⟩
  · rintro ⟨σ', (rfl | hp), rfl⟩
    · exact .inl rfl
    · exact .inr ⟨σ', hp, rfl⟩

theorem dataAbsCrash_idem {d d' d'' : DataAbs} (h : dataAbsCrash d d') (h' : dataAbsCrash d' d'') : d'' = d' := h'

/-- **The coupling survives a crash** (§2.4's `couple_crash`). -/
theorem couple_crash (C : CoupleCtx) {w w' : WalAbs} {d d' : DataAbs} (hc : couple C w d)
    (hw : walAbsCrash w w') (hd : dataAbsCrash d d') : couple C w' d' := by
  subst hd
  cases w with
  | none => subst hw; exact hc
  | unsaved md => subst hw; exact hc
  | saved md σ p =>
    obtain ⟨hdb, hσ, hp⟩ := hc
    rcases hw with rfl | ⟨σp, hσp, rfl⟩
    · exact ⟨hdb, hσ, fun _ h => by cases h⟩
    · exact ⟨hdb, hp σp hσp, fun _ h => by cases h⟩

/-- **The first-start collapse**: a WAL with no `Save` is, before and after any crash, a fresh member. -/
theorem absOf_fresh_of_not_saved {w : WalAbs} (hw : ∀ md σ p, w ≠ .saved md σ p) (d : DataAbs) :
    absOf w d = .fresh := by
  cases w with
  | none => rfl
  | unsaved md => rfl
  | saved md σ p => exact absurd rfl (hw md σ p)

theorem absOf_crash_fresh {w w' : WalAbs} (hw : ∀ md σ p, w ≠ .saved md σ p) (h : walAbsCrash w w') (d : DataAbs) :
    absOf w' d = .fresh := by
  cases w with
  | none => subst h; rfl
  | unsaved md => subst h; rfl
  | saved md σ p => exact absurd rfl (hw md σ p)

/-- A coupled saved WAL has a backend: its abstract state is an image. -/
theorem absOf_saved {C : CoupleCtx} {md : WalMeta} {σ : StorContents} {p : Option StorContents} {d : DataAbs}
    (hc : couple C (.saved md σ p) d) : ∃ D, d.db = some D ∧ absOf (.saved md σ p) d = .image ⟨md, σ, D, d.snaps⟩ := by
  obtain ⟨⟨D, hD⟩, -, -⟩ := hc
  exact ⟨D, hD, by simp [absOf, hD]⟩

/-- **What a crash does to the member's abstract state**: a fresh member stays fresh; an image keeps its metadata,
backend and received images, its WAL contents being the synced ones or the pending batch's. -/
theorem absOf_crash {C : CoupleCtx} {w w' : WalAbs} {d d' : DataAbs} (hc : couple C w d)
    (hw : walAbsCrash w w') (hd : dataAbsCrash d d') :
    (absOf w d = .fresh ∧ absOf w' d' = .fresh) ∨
    ∃ md σ p σ' D, w = .saved md σ p ∧ (σ' = σ ∨ p = some σ') ∧ d.db = some D ∧ d' = d ∧
      absOf w d = .image ⟨md, σ, D, d.snaps⟩ ∧ absOf w' d' = .image ⟨md, σ', D, d.snaps⟩ := by
  subst hd
  cases w with
  | none => subst hw; exact .inl ⟨rfl, rfl⟩
  | unsaved md => subst hw; exact .inl ⟨rfl, rfl⟩
  | saved md σ p =>
    obtain ⟨⟨D, hD⟩, -, -⟩ := hc
    obtain ⟨σ', hσ', rfl⟩ := walAbsCrash_saved.1 hw
    exact .inr ⟨md, σ, p, σ', D, rfl, hσ', hD, rfl, by simp [absOf, hD], by simp [absOf, hD]⟩

/-! ## The first start's transitions (§2.6's table), pure -/

/-- `removeBackendDurably` on a WAL without `Save`: the coupling holds for any WAL without `Save`. -/
theorem couple_removeBackend (C : CoupleCtx) {w : WalAbs} {d : DataAbs} (hw : ∀ md σ p, w ≠ .saved md σ p)
    (hs : d.noSnaps) : couple C w { d with db := .none } := by
  cases w with
  | none => exact ⟨hs, fun _ h => by cases h⟩
  | unsaved md => exact hs
  | saved md σ p => exact absurd rfl (hw md σ p)

/-- `wal.Discard` (`unsaved → none`) with no backend. -/
theorem couple_discard (C : CoupleCtx) {md : WalMeta} {d : DataAbs} (hc : couple C (.unsaved md) d)
    (hdb : d.db = .none) : couple C .none d :=
  ⟨hc, fun _ h => by rw [hdb] at h; cases h⟩

/-- `bootstrapBackend` with no WAL: the backend opened or created is a pre-`Create` stage. -/
theorem couple_openBackend (C : CoupleCtx) {d : DataAbs} {D₀ : backend.Data} (hc : couple C .none d)
    (hD : C.preCreate D₀) : couple C .none { d with db := some D₀ } :=
  ⟨hc.1, fun _ h => by cases h; exact hD⟩

/-- `wal.Create` (`none → unsaved`): asks nothing of the backend. -/
theorem couple_create (C : CoupleCtx) {d : DataAbs} (md : WalMeta) (hc : couple C .none d) :
    couple C (.unsaved md) d := hc.1

/-- A commit before the first `Save`: an unsaved WAL asks nothing of the backend. -/
theorem couple_commit_unsaved (C : CoupleCtx) {md : WalMeta} {d : DataAbs} (D' : backend.Data)
    (hc : couple C (.unsaved md) d) : couple C (.unsaved md) { d with db := some D' } := hc

/-- The first `Save` (`unsaved → saved`): the backend exists, and the first contents carry no snapshot record. -/
theorem couple_firstSave (C : CoupleCtx) {md : WalMeta} {d : DataAbs} {σ : StorContents} {D : backend.Data}
    (hc : couple C (.unsaved md) d) (hD : d.db = some D) (hσ : σ.snap = .none) :
    couple C (.saved md σ .none) d :=
  ⟨⟨D, hD⟩, (fun _ _ h _ _ => by simp [hσ] at h : snapRows C σ d), fun _ h => by cases h⟩

end abs

end Robust
end EtcdGrove
end Perennial
