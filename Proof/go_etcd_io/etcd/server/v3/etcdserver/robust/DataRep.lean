/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M2 scaffolding; branch `robust-scaffold-data/2026-12-09`, not for landing).** The data-directory
component (`notes/etcd-robust-plan.md` §2.3; the coupling revision `/shared/tmp/zeldovich-proving-3/etcd-robust-coupling.md`
§3.2): its exports (`dataFresh`, `dataBorn`, `dbIdxLb`, `snapOk`, `dataBornCertsAt`), its internal abstract state
`DataAbs` (`Abs.lean`), its private sub-states (`DataPh`) over today's rows, the store `isDataStore` (P4: an invariant
over the timeless body `dataBodyAt`, and the persistent handles `dataH`, pinned by one-shots), and the crash law's
statement.

The component's region: the data directory `dd`, `member`, `member/snap` and every name in it. Sub-states:

- `first`: a first start before the backend's open: the claims on the directories in `dataLeftHA`'s shape, the `db` row
  as the crash-aware file (`dbKeepF`), the lifecycle's half fresh.
- `opened`: the crash-mode open's record (a handle) from its commit point to the backend's move.
- `moved`: a first start after the backend's move, before the birth: the spine, the name `db`, the open backend's keep.
- `run o`: born (a first start after its first `Save`, or a restart): the backend open or closed, `dataBorn`.

Route (A) (risk (b), the lead's decision 2026-12-09): the snapshot directory's invariant exists from `member/snap`'s
`Mkdir` on, so received images may land while the member is fresh; the fresh rows claim only `db` there.

**Sorries**: listed in `robust/SCAFFOLD.md` with what each claims and why it is believable.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.BootCrashSub
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw
public import Proof.os.SharedAuX
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The exported vocabulary (coupling revision §3.2) -/

section exports
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- `DbFresh` in a ghost variable (`dataFresh`). -/
instance DbFresh.countable : Pos.Countable DbFresh :=
  .ofInjective (fun | .absent => Pos.Countable.encode (none : Option backend.Data)
                    | .stage D => Pos.Countable.encode (some D))
    (by rintro (_ | D) (_ | D') h <;> have h := Pos.encode_inj h <;> simp_all)

/-- (liveinst T2, 2026-12-10, ledger "D12′ per open") **An open's payload names**: the payload's pair `γdb` (whole in the
payload), the open's tie constants `γdt` (halves: the body's open arm, the payload's tie), and (T3) the open's
retirement one-shot `γrt` (`dataLive` at `false`, whole in the body while the open is current; `dataRetired`, discarded
at `true`, once a live install has unnamed its file). Per open, not per generation: a live install's old open keeps its
payload inside its running commit invariant while the new open needs a pair of its own (finding 10, G2/G3). -/
structure DataO where
  γdb : GName
  γdt : GName
  γrt : GName

instance DataO.countable : Pos.Countable DataO :=
  .ofInjective (fun o => Pos.Countable.encode (o.γdb, o.γdt, o.γrt))
    (by rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; have h := Pos.encode_inj h; simp_all)

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The backend's lifecycle before the birth** (§3.2), in halves: the member invariant holds one, the
component's representation the other. A one-shot over `Option DbFresh`: `none`, discarded, is the birth. -/
def dataFresh (γf : GName) (q : Qp) (b : DbFresh) : IProp GF :=
  dghostVar γf (DFrac.own q) (some b : Option DbFresh)

/-- **The member is born, on the data side** (§3.2; persistent): the lifecycle's one-shot discarded at `none`. -/
def dataBorn (γf : GName) : IProp GF := dghostVar γf DFrac.discard (none : Option DbFresh)

instance dataBorn_persistent (γf : GName) : Persistent (dataBorn (GF := GF) γf) := by
  unfold dataBorn; infer_instance

/-- **The backend's consistent-index floor** (§3.2; persistent): every backend a crash can leave has index at least
`i`. Removing the image `j` takes `dbIdxLb γix j` (risk (e): every deletion passes the floor). -/
def dbIdxLb (γix : GName) (i : w64) : IProp GF := monoNatLbOwn γix (uint.nat i)

instance dbIdxLb_persistent (γix : GName) (i : w64) : Persistent (dbIdxLb (GF := GF) γix i) := by
  unfold dbIdxLb; infer_instance

/-- **The image a WAL snapshot record at `j` names can be restored** (§3.2; today's `srvSnapSd`): its file is saved, or
the backend is at least at `j`. -/
def snapOk (γd γix : GName) (j : w64) : IProp GF := iprop(snapSaved γd j ∨ dbIdxLb γix j)

instance snapOk_persistent (γd γix : GName) (j : w64) : Persistent (snapOk (GF := GF) γd γix j) := by
  unfold snapOk; infer_instance

/-- **The data side of `bornCerts`** (MemberInv's `CompExports`), at the snapshot index `j` the first `Save`'s
records name (at a first start the WAL's `Create` record, index `0`; the WAL side supplies `j`). -/
def dataBornCertsAt (γd γix : GName) (j : w64) : IProp GF := snapOk γd γix j

end exports

/-! ## The internal abstract state's ties -/

section ties
variable [GooseExts]

/-- **The tie of the backend's record pair to the abstract state**: the durable data `Dl` is `db`; the committed data
`Dc` is the pending commit, or `Dl` itself at rest. Both are crash outcomes (`dbOut`). -/
def dataDbTie (d : DataAbs) (Dl Dc : backend.Data) : Prop :=
  d.db = some Dl ∧ ((d.pend = none ∧ Dc = Dl) ∨ d.pend = some Dc)

theorem dataDbTie_out {d : DataAbs} {Dl Dc : backend.Data} (h : dataDbTie d Dl Dc) :
    d.dbOut Dl ∧ d.dbOut Dc := by
  obtain ⟨h1, (⟨-, rfl⟩ | h2)⟩ := h
  · exact ⟨.inl h1, .inl h1⟩
  · exact ⟨.inl h1, .inr h2⟩

/-- The `db` row's data `Dd` of a first start before the open (`∅` for no file and for an interrupted `init`,
`dbIdle`) is the abstract `db`, `none` read as `∅`; nothing pending, or (M2, 2026-12-09) the removal of the backend
pending (`removeBackendDurably`'s unlink, before its sync: the data `∅`). Received images are admitted (route (A)).
(W1, H7-d11 2026-12-09) Or `removeBackendDurably`'s window (from its unlink to its return): no `db`, the row's data
`Dd` pending (a crash keeping the unlink leaves no `db`, one losing it the file at `Dd`, `dataAbsCrash`). -/
def dataFirstTie (d : DataAbs) (Dd : backend.Data) : Prop :=
  (d.db.getD ∅ = Dd ∧ (d.pend = none ∨ d.pend = some ∅)) ∨ (d.db = none ∧ d.pend = some Dd)

/-- **The lifecycle's tie to the abstract state** while fresh (decision 3, 2026-12-09): `absent` is no usable `db` and
nothing pending; `stage D` a usable `db` with `D` a backend a crash can leave, and, if `D` is a pre-`wal.Create`
stage (`C.preCreate`), so is every other backend a crash can leave. The second conjunct is what keeps `phaseOk C .none`
across a crash (`freshTie_crash`): while the WAL is `.none` the only write to the backend is `CreateMetaBucket`'s
(`server/etcdserver/bootstrap.go`: `bootstrap` -> `bootstrapBackend`'s `schema.CreateMetaBucket(be.BatchTx())`, before
`bootstrapStorage` -> `bootstrapNewWAL`'s `wal.Create`; `bootstrapCluster` in between writes no backend, and the
optional `maybeDefragBackend` commits that write and keeps the data), from `∅` or `init`'s empty database to the meta
bucket alone: both outcomes `preCreate` (`freshTie_commit`'s premise). After `wal.Create` the phase is `.unsaved` or
`.pending`, where `phaseOk` asks only for a stage, and a commit's sync moves the stage (`freshTie_sync`). -/
def freshTie (C : CoupleCtx) (d : DataAbs) : DbFresh → Prop
  | .absent => d.db = none ∧ d.pend = none
  | .stage D => d.db.isSome ∧ d.dbOut D ∧ (C.preCreate D → ∀ D', d.dbOut D' → C.preCreate D') ∧
      (dbLive D → ∀ D', d.dbOut D' → dbLive D')

/-- **A crash keeps the lifecycle's tie and the phase** (decision 3): the crash outcome `d'` is at rest, so at the stage
of its `db` (or still `absent`). -/
theorem freshTie_crash {C : CoupleCtx} {d d' : DataAbs} {b : DbFresh} {k : WalFresh} (h : freshTie C d b)
    (hc : dataAbsCrash d d') (hk : phaseOk C k b) : ∃ b', freshTie C d' b' ∧ phaseOk C k b' := by
  cases b with
  | absent =>
    obtain ⟨h1, h2⟩ := h
    have hr : d.rest := h2
    rw [dataAbsCrash_of_rest hr hc]
    exact ⟨.absent, ⟨h1, h2⟩, hk⟩
  | stage D =>
    obtain ⟨hs, hD, hcl, hne⟩ := h
    have hr' : d'.pend = none := dataAbsCrash_rest hc
    obtain ⟨D'', hD''⟩ : ∃ D'', d'.db = some D'' := by
      rcases hc with rfl | ⟨X, -, rfl⟩
      · exact Option.isSome_iff_exists.mp hs
      · exact ⟨X, rfl⟩
    have hout : d.dbOut D'' := dataAbsCrash_dbOut hc (.inl hD'')
    have hone : ∀ X, d'.dbOut X → X = D'' := by
      intro X hX
      rcases hX with hX | hX
      · rw [hD''] at hX; cases hX; rfl
      · rw [hr'] at hX; cases hX
    refine ⟨.stage D'', ⟨by rw [hD'']; rfl, .inl hD'', fun _ X hX => by rw [hone X hX]; assumption,
      fun h X hX => by rw [hone X hX]; exact h⟩, ?_⟩
    cases k with
    | none => exact hcl hk D'' hout
    | unsaved _ => trivial
    | pending _ =>
      obtain ⟨D1, hb1, hD1⟩ := hk
      cases hb1
      exact ⟨D'', rfl, hne hD1 D'' hout⟩

/-- (M2) **`freshTie_crash` with the stage independent of the phase**: the crash outcome's stage `b'` keeps every phase
`b` kept (what `dataCarry` hands the member, which moves the lifecycle). -/
theorem freshTie_crashK {C : CoupleCtx} {d d' : DataAbs} {b : DbFresh} (h : freshTie C d b)
    (hc : dataAbsCrash d d') : ∃ b', freshTie C d' b' ∧ ∀ k, phaseOk C k b → phaseOk C k b' := by
  cases b with
  | absent =>
    obtain ⟨h1, h2⟩ := h
    have hr : d.rest := h2
    rw [dataAbsCrash_of_rest hr hc]
    exact ⟨.absent, ⟨h1, h2⟩, fun _ hk => hk⟩
  | stage D =>
    obtain ⟨hs, hD, hcl, hne⟩ := h
    have hr' : d'.pend = none := dataAbsCrash_rest hc
    obtain ⟨D'', hD''⟩ : ∃ D'', d'.db = some D'' := by
      rcases hc with rfl | ⟨X, -, rfl⟩
      · exact Option.isSome_iff_exists.mp hs
      · exact ⟨X, rfl⟩
    have hout : d.dbOut D'' := dataAbsCrash_dbOut hc (.inl hD'')
    have hone : ∀ X, d'.dbOut X → X = D'' := by
      intro X hX
      rcases hX with hX | hX
      · rw [hD''] at hX; cases hX; rfl
      · rw [hr'] at hX; cases hX
    refine ⟨.stage D'', ⟨by rw [hD'']; rfl, .inl hD'', fun _ X hX => by rw [hone X hX]; assumption,
      fun h X hX => by rw [hone X hX]; exact h⟩, ?_⟩
    intro k hk
    cases k with
    | none => exact hcl hk D'' hout
    | unsaved _ => trivial
    | pending _ =>
      obtain ⟨D1, hb1, hD1⟩ := hk
      cases hb1
      exact ⟨D'', rfl, hne hD1 D'' hout⟩

/-- **A commit keeps the stage** (decision 3): a commit's state `d₁` (its outcomes the old ones and the committed
`Dn`, the stage `D` still one) keeps `stage D`, provided a pre-`wal.Create` `D` commits to a pre-`wal.Create` `Dn`
(`CreateMetaBucket`'s, the only commit while the WAL is `.none`; see `freshTie`). -/
theorem freshTie_commit {C : CoupleCtx} {d d₁ : DataAbs} {D Dn : backend.Data} (h : freshTie C d (.stage D))
    (hs : d₁.db.isSome) (hD : d₁.dbOut D) (hsub : ∀ X, d₁.dbOut X → d.dbOut X ∨ X = Dn)
    (hpc : C.preCreate D → C.preCreate Dn) (hne : dbLive D → dbLive Dn) : freshTie C d₁ (.stage D) := by
  obtain ⟨-, -, hcl, hne0⟩ := h
  refine ⟨hs, hD, fun hp X hX => ?_, fun hD0 X hX => ?_⟩
  · rcases hsub X hX with hX | rfl
    · exact hcl hp X hX
    · exact hpc hp
  · rcases hsub X hX with hX | rfl
    · exact hne0 hD0 X hX
    · exact hne hD0

/-- **A sync moves the stage** (decision 3): at rest at `Dn`, the stage is `Dn`, and the phase holds there if it held at
the old stage `D` and a pre-`wal.Create` `D` committed to a pre-`wal.Create` `Dn`. -/
theorem freshTie_sync {C : CoupleCtx} {d₂ : DataAbs} {D Dn : backend.Data} {k : WalFresh}
    (h : d₂.db = some Dn) (hr : d₂.pend = none) (hpc : C.preCreate D → C.preCreate Dn)
    (hne : dbLive D → dbLive Dn)
    (hk : phaseOk C k (.stage D)) : freshTie C d₂ (.stage Dn) ∧ phaseOk C k (.stage Dn) := by
  refine ⟨⟨by rw [h]; rfl, .inl h, fun hp X hX => ?_, fun hp X hX => ?_⟩, ?_⟩
  · rcases hX with hX | hX
    · rw [h] at hX; cases hX; exact hp
    · rw [hr] at hX; cases hX
  · rcases hX with hX | hX
    · rw [h] at hX; cases hX; exact hp
    · rw [hr] at hX; cases hX
  · cases k with
    | none => exact hpc hk
    | unsaved _ => trivial
    | pending _ =>
      obtain ⟨D1, hb1, hD1⟩ := hk
      cases hb1
      exact ⟨Dn, rfl, hne hD1⟩

end ties

/-- (D6) The data directory's abstract state is countable (for the store's ghost variable `γa`). -/
instance dataAbs_countable [GooseExts] : Pos.Countable DataAbs :=
  .ofInjective (fun d => Pos.Countable.encode (d.db, d.pend))
    (by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      have h := Pos.encode_inj h
      simp_all)

/-! ## The component's names and its client's parameters -/

/-- **The names fixed for the component's life** (one per member, across generations: global ghost). -/
structure DataN where
  /-- the file system's roots; the WAL root `rw` is one of them, outside the region -/
  R : Roots
  rw : GoString
  /-- the data directory -/
  dd : GoString
  /-- the snapshot directory's saved indices (`snapDirKeep`'s `γd`, raft's snapshot map `γ.snapLoc id`) -/
  γd : GName
  /-- the lifecycle (`dataFresh`/`dataBorn`) -/
  γf : GName
  /-- the consistent-index floor (`dbIdxLb`) -/
  γix : GName
  /-- the snapshot images' removal counter (`dataRmG`, its lower bound at `j + 1`; MR11 item 5, (i) + F1, H7-restcrash
  2026-12-09): allocated at the first start, held by the store's body with the floor (`dataFloorA`) -/
  γrm : GName

/-- **A generation's names** (allocated per generation `L`): the pins of the handles (P4), one-shots over the names of
the tokens and inodes the handles are at: the snapshot directory's invariant (`γps`: its token's name), the
crash-mode open's record (`γpr`: the file and data it was opened at, and its token's name) and the backend's commit
invariant (`γpk`: its token's name and the file): registries, a pin per open (D4, 2026-12-09; until then one-shots, one
per generation, with the record's token `γo` per generation). -/
structure DataG where
  γps : GName
  γpr : GName
  γpk : GName
  /-- (D2, 2026-12-09) the backend file's one-shot (today's `γk`): per generation, as a crash carries neither it nor
  the inode it names (a recovery rename moves `db` to a new inode) -/
  γk : GName
  /-- (D2) the payload's pair `(Dl, Dc)`, half in the payload, half in the representation: per generation, as a crash
  carries neither half -/
  γdb : GName
  /-- (D6, 2026-12-09) the store's abstract state `DataAbs`, half in the representation, half the client's (as the WAL
  store's `γw`): what an `osAUncX` client update over the abstract state agrees with (`dataStore_nest`) -/
  γa : GName
  /-- (D9, 2026-12-09) the store's view `DataView`, half in the body (every arm), half the client's (`walRW`'s shape):
  what the client's open, recovery and post steps agree with when they open the store -/
  γv : GName
  /-- (H7-d11, 2026-12-09) the first start's row state `(jd, cd, ms, Dd)`, half in the body (`dataDirs`), half code's
  (`dataCodeF`): per generation, allocated by `dataBootF` (was `DataN.γdr`, life-long, whole in the body) -/
  γdr : GName
  /-- ((a′), H7-d11, 2026-12-09) the generation's birth mark, the WAL store's `n.γbn` (`walBornG`/`walUnbornG`): the
  snapshot directory's images and removal facts are guarded by `walBornG γbn` (`snapHandle`), so before the birth the
  holder of `walUnbornG γbn` refutes them (`dataBody_crash`'s not-born output) -/
  γbn : GName
  /-- (W1, H7-d11, 2026-12-09) the generation's pending mark, the WAL store's `n.γpn` (`walNoPendG`/`walPendG`): the
  removal window of `removeBackendDurably` (the `.first` arm's window disjunct) holds half of `walNoPendG γpn`, lent by
  the WAL store's `compPendK`, which refutes the first `Save` (`walPendG γpn`) while the window is open -/
  γpn : GName
  /-- (W1 rev., H7-d11, 2026-12-09) the removal window's token: in the `.first` arm's rest disjunct, or the WAL store's
  `compPendK` (`walPendLent`) while the window holds the lent half; per generation, no tie -/
  γwt : GName
  /-- (gap (L), H7-restcrash 2026-12-09; #92 d4 M′ C3, ledger "#92 d4 M′ C2/C3": `gapL_revLost` retired) the
  generation's take token (`DataTk`): its revival take, one-shot (whole at `none` until the take, which discards it at
  `some j`: `dataTakeMark g j`), the ceiling `x0` code's half bounds the floor by, and (liveinst T1, D-T1.4′,
  2026-12-10) the live take in flight (`dataTakeLive`: code's half is the live install's ticket) -/
  γtk : GName
  /-- (H7-dataB, 2026-12-09, ledger "the first start's torn open lend") a first start's crash-mode open: its token (one open
  per first start, create or torn) -/
  γfo : GName
  /-- (D10, H7-D10e 2026-12-09, ledger "D10") **the open's tie constants** `(x, D0)`: the body's floor and the data at the
  open, in halves: one in the body's open arms, one in the payload (`dataKBTie`). A commit never steps it (the payload's
  step keeps its half); the body resets it where it holds both halves (an open's glue, `ren`'s take). (Replaces the torn
  open's `γtic`/`γtout`, deleted with `dataTornMd`.) -/
  γdt : GName
  /-- (liveinst T3, 2026-12-10) the generation's first open's retirement one-shot (`DataG.o`'s `γrt`) -/
  γrt : GName
  /-- (liveinst T1, D-T1.4′, 2026-12-10) **the generation's live-take marks**: a ghost map `GMap w64 Unit` whose
  elements are persistent (`dataLMark g j`), its authority in the body's floor (`dataLiveReg`, in `dataFloorT`, and at
  `∅` in the pre-birth arms' floor) -/
  γlt : GName
  /-- (#92 D28 (1) C5, E #92 7613082197) **the generation's unkeyed mark**, a one-shot: unshot (whole) in `run false`'s
  unkeyed payload (`dataKBun`: the payload a restart's boot carried, `KBc0`, not yet at the run's key), shot
  (`dataUkShot`, persistent) beside the keyed one. The restart's first open spends its one-shot re-key
  (`dataRekeyAt`) on the unkeyed payload and shoots it (`dataBkClosed_key`); the shot refutes the unkeyed payload after. -/
  γuk : GName
  /-- (#92 P15 (b) (C), E 7617400540, 2026-12-11) **the generation's current open** (`ghostVar γco _ o`, `dataCurOwn`):
  whole in the body before `run true` and at `.run false`, `ropen` and `live j true m`; halves at `.run true` and
  `.live j false m` (code's the other: its tie to the open `dataFloorDur.law` reads the sync output of) -/
  γco : GName

/-- (liveinst T2) **The generation's first open's names** (a first start's open, a restart's opens: the recovery's
rename takes the stopped open's payload back, so its second open reuses them). A live install's new open has names of
its own (`DataO`). -/
abbrev DataG.o (g : DataG) : DataO := ⟨g.γdb, g.γdt, g.γrt⟩

/-- **The client's parameters** (the member's, opaque to the component): its payload on the backend's two data (T10's
image facts, today's `srvKBF k`), timeless as `BMode.crash` needs; the received images' certificate (today's
`srvImageM γ`), and the consistent index of a backend's data (`metaIdxOf`). (The removal fact is the component's own,
`monoNatLbOwn c.γrm (j + 1)`, `dataRmG`: H7-restcrash 2026-12-09, (β′).) -/
structure DataCl (GF : BundledGFunctors) where
  KBc : backend.Data → backend.Data → IProp GF
  imgC : w64 → backend.Data → IProp GF
  idx : backend.Data → Nat
  hKBt : ∀ Dl Dc, Timeless (KBc Dl Dc)
  /-- (H7-lend2 2026-12-09, ledger "`DataCl.hImgT`") **The image certificate is timeless**, so that the take's lend record
  (`dataLend`, in the timeless body) keeps it for a crash's revival of the lent image. At the member: `srvImageM γ`,
  `srvImageM_timelessW` (`DataClWitness.lean`). -/
  hImgT : ∀ i D, Timeless (imgC i D)
  /-- (D1, 2026-12-09) **The payload read at either of its data** (today's `srvKB_at`): what a crash keeps of the
  payload at the backend the crash leaves (`dataCarry`'s born arm). -/
  KBat : ∀ (Dl Dc D : backend.Data), D = Dl ∨ D = Dc → KBc Dl Dc ⊢ KBc D D
  /-- (#92 D28 (1) (α), E #92 7612653221) **The carried payload**: what the store holds of a payload no open of this
  generation has taken yet (`dataKBLeft`, hence `dataFirstLife`, a restart's closed backend before its first open, and
  what a crash leaves: `dataCarry`), unkeyed by the generation's run names. Weaker than the payload (`KBc_0`); an open
  re-keys it (its caller's update). At the member's generation client `DataClF.atK γ κ`: the lineage's `KBc γ`, while
  `KBc` is `KBk γ κ`. Go (etcd fork `ffcd2bf6`, `server/etcdserver/bootstrap.go:76-102`): a first start whose WAL was
  not saved removes the backend durably and `Discard`s before `bootstrapBackend` opens it, after the generation exists:
  the payload it carries is keyed by no run. -/
  KBc0 : backend.Data → backend.Data → IProp GF
  hKBc0t : ∀ Dl Dc, Timeless (KBc0 Dl Dc)
  KBc_0 : ∀ Dl Dc, KBc Dl Dc ⊢ KBc0 Dl Dc
  /-- the member's lifecycle context (`phaseOk`'s, `freshTie`'s) -/
  C : CoupleCtx
  /-- (H7-dataB, 2026-12-09) the first start's create open's certificate and sync output (`dataMdG`) -/
  IC : backend.Data → backend.Data → IProp GF
  Out : backend.Data → IProp GF
  /-- (D10, H7-D10e 2026-12-09, ledger "D10", P1) **The client's pair is ordered**: the committed data's consistent index
  is at least the fallback's, and a live fallback has a live commit. Pure, read off `KBc` (`dataCl_KBord`). What makes
  the store's payload step a theorem (`dataKBStep_holds`). Go (etcd `9472867`): a pair belongs to one open of one file,
  the fallback an earlier commit of it; no commit deletes `meta` (`CreateMetaBucket` is `CreateBucketIfNotExists`,
  `schema/cindex.go:30-34`, `backend/batch_tx.go:136-145`; `defragdb` copies every bucket, `backend.go:830-836`; the
  only `UnsafeDeleteBucket` in `server/` is `membership.go:70`'s `Cluster`), and the saved index never decreases (its
  writers, the apply loop through `cindex.UnsafeSave`, `storage/hooks.go:46`). At the member (`srvKBF`) an M5
  obligation, arm by arm (SCAFFOLD, "`KBord`"). -/
  KBord : ∀ Dl Dc, KBc Dl Dc ⊢ ⌜idx Dl ≤ idx Dc ∧ (dbLive Dl → dbLive Dc)⌝
  /-- (D10) **The client's witness that `wal.Create` has not run** (at the member: `wal.Create`'s one-shot `γc` unshot,
  `dghostVar k.γc (own 1) none`, `srvCreateTie`'s `blank = false` arm). -/
  KBnone : IProp GF
  /-- (D10) **Before `wal.Create`, the payload's data are pre-images.** Go (etcd fork `94728676f`,
  `server/etcdserver/bootstrap.go`): `bootstrap`'s `bootstrapBackend` opens the backend (bbolt's `init`: `∅`), writes
  `schema.CreateMetaBucket(be.BatchTx())` (319) and may `maybeDefragBackend` (321, the same data), all before
  `bootstrapStorage` → `bootstrapNewWAL` → `wal.Create` (871); `bootstrapCluster`'s no-WAL paths write no backend, and
  `cluster.Finalize`/`NewServer` write only after `wal.Create`. So nothing is committed before `wal.Create` but `∅`,
  `meta`, and a defrag of them: `C.preCreate` (`bkPreImage`). Witnessed at the member's `srvKBF` with `γc` unshot
  (`srvKBF_KBpre`, `robust/DataClWitness.lean`). -/
  KBpre0 : ∀ D, KBc0 D D ∗ KBnone ⊢ ⌜C.preCreate D⌝
  /-- (hKBnone, coordinator-E #84 7590828870, 7590866513; ledger "`hKBnone`") **What the client keeps of a dropped
  payload**: the store holds it where no backend is left (`dataKBLeft`'s empty arm), so that the member can reset its
  `wal.Create` witness at `wal.Discard` (`DataClF.KBreset`). At the member: the lineage pin's half, `kbRunOwn`. -/
  KBown : IProp GF
  hKOt : Timeless KBown
  KBdrop0 : ∀ Dl Dc, KBc0 Dl Dc ⊢ KBown
  /-- (hKBnone) the `wal.Create` witness is timeless: the member invariant's tie holds it, and the removal re-arms it
  without a later credit (`dataCloseRm`). -/
  hKNt : Timeless KBnone
  /-- (#92 D28 (1) C6 (b2), E #92 7614541191) **Re-keying the carried payload before `wal.Create`**: with the client's
  `wal.Create` witness, the payload carried unkeyed at `(D, D)` becomes the generation's, keeping the witness. The first
  start's re-key, in `wal.Exist`'s false branch (`hNoWal`'s update; Go, etcd fork `ffcd2bf6`,
  `server/etcdserver/bootstrap.go:76-104`: `bootstrapBackend` runs only with no WAL, or after `removeBackendDurably` and
  `wal.Discard`). At `DataClF.at γ` trivial (`KBc0 = KBc`); at `DataClF.atK γ κ` `DataClF.KBrekeyN γ κ D`. -/
  KBrekey0 : ∀ D, KBc0 D D ∗ KBnone ⊢ |==> (KBc D D ∗ KBnone)

/-- (D10; #92 D28 (1) (α): through the carried payload, `KBc_0`) **Before `wal.Create`, the payload's data are
pre-images** (`KBpre0` at the payload). -/
theorem DataCl.KBpre {GF : BundledGFunctors} (cl : DataCl GF) (D : backend.Data) :
    cl.KBc D D ∗ cl.KBnone ⊢ ⌜cl.C.preCreate D⌝ := by
  iintro ⟨HK, Hn⟩
  ihave HK := cl.KBc_0 D D $$ HK
  iapply cl.KBpre0 D
  iframe HK Hn

/-- (hKBnone; #92 D28 (1) (α): through `KBc_0`) **What the client keeps of a dropped payload** (`KBdrop0`). -/
theorem DataCl.KBdrop {GF : BundledGFunctors} (cl : DataCl GF) (Dl Dc : backend.Data) : cl.KBc Dl Dc ⊢ cl.KBown := by
  iintro HK
  ihave HK := cl.KBc_0 Dl Dc $$ HK
  iapply cl.KBdrop0 Dl Dc $$ HK

/-- **The component's private sub-states** (see the file header). -/
inductive DataPh
  | first
  | opened
  | moved
  | run (o : Bool)
  /-- (D5, 2026-12-09) born, a restart's crash-mode open in flight: from the open's commit point (its record pinned)
  to its commit invariant (`run true`); `bkOpenRow`'s content (the restart's `open0`, and `open1 j` after the
  recovery's rename). (D9b, 2026-12-09) At the open's token name `γo`, which the view carries (`DataView`), so a client
  step at `(.ropen γo, J, i0)` knows the body's record token is its own. (liveinst T1, D-T1.1, 2026-12-10) At the
  open's names `n` (`DataO`): a restart's opens are at the generation's `g.o`, a live install's at its own. -/
  | ropen (γo : GName) (n : DataO)
  /-- (D5) born, the recovery's rename of the received image `j` onto `db`: the old backend stopped (closed, settled)
  and the image's file settled, `db` naming the old file or the new after a crash; `bkRenRow`'s content (`renamed j`) -/
  | ren (j : w64)
  /-- (liveinst T1, D-T1.2, 2026-12-10) born, a live install of the received image `j` (`applySnapshot`'s
  `OpenSnapshotBackend`): the rename of `<j>.snap.db` onto `db` committed, the old open still running and current;
  `dur = false` before the rename's `syncDir`, `dur = true` after it (the old open retired, the new backend closed).
  At the new open's names `m` (`DataO`), which the view carries (as `ropen`'s), so a client step at the live install
  knows the new backend's payload names (the mode `dataMdO m …` of `dataLive_open`). -/
  | live (j : w64) (dur : Bool) (m : DataO)

/-- (H7-d11, 2026-12-09) **Before the backend's move** (`first`, `opened`): no durable spine `member/snap` in the body,
no image received; their crash cases take no `snapDirKept` (`dataBodyCrashAt`). -/
def DataPh.preMove : DataPh → Bool
  | .first => true
  | .opened => true
  | .moved => false
  | .run _ => false
  | .ropen _ _ => false
  | .ren _ => false
  | .live _ _ _ => false

/-- (D10, H7-D10e 2026-12-09) **The open arms**: an open current (its payload outside the body; the arm's pair and
abstract state are the ones at the open). -/
def DataPh.openArm : DataPh → Bool
  | .opened => true
  | .moved => true
  | .run _ => true
  | .ropen _ _ => true
  | .live _ false _ => true
  | _ => false

/-- (D10, H7-D10e 2026-12-09, ledger "D10"; coordinator-approved) **The crash relation at a sub-state**: a crash outcome
of the abstract state (`dataAbsCrash`), or, in an open arm (whose `d` is the state at the open, S2), any outcome at rest
(at the payload's backend, `none` for an empty one): the backend the crash leaves is the payload's, which the member reads only through
`cl.KBc D' D'` (the carry). No consumer reads it to relate the member's state across the crash (the coordinator's
condition: `hdc` stays unconsumed in the comp crash). -/
def dataAbsCrashP (ph : DataPh) (d d' : DataAbs) : Prop :=
  dataAbsCrash d d' ∨ (ph.openArm = true ∧ d'.pend = none)

theorem dataAbsCrashP_of {ph : DataPh} {d d' : DataAbs} (h : dataAbsCrash d d') : dataAbsCrashP ph d d' := .inl h

/-- (liveinst T1) The dummy open names of `DataPh.code`'s constructors without any. -/
def DataO.dummy : DataO := ⟨0, 0, 0⟩

/-- (D9) `DataPh`'s code, injective (for `DataView`'s ghost variable). -/
def DataPh.code : DataPh → Nat × w64 × GName × DataO
  | .first => (0, 0, 0, .dummy)
  | .opened => (1, 0, 0, .dummy)
  | .moved => (2, 0, 0, .dummy)
  | .run false => (3, 0, 0, .dummy)
  | .run true => (4, 0, 0, .dummy)
  | .ropen γo n => (5, 0, γo, n)
  | .ren j => (6, j, 0, .dummy)
  | .live j false m => (7, j, 0, m)
  | .live j true m => (8, j, 0, m)

theorem DataPh.code_inj : Function.Injective DataPh.code := by
  intro a b h
  rcases a with _ | _ | _ | ⟨_ | _⟩ | ⟨ga, na⟩ | ja | ⟨ja, _ | _, ma⟩ <;>
    rcases b with _ | _ | _ | ⟨_ | _⟩ | ⟨gb, nb⟩ | jb | ⟨jb, _ | _, mb⟩ <;>
    simp_all [DataPh.code]

noncomputable instance DataPh.countable : Pos.Countable DataPh :=
  .ofInjective (fun p => Pos.Countable.encode p.code) (fun _ _ h => DataPh.code_inj (Pos.encode_inj h))

/-- (D9, 2026-12-09) **The store's visible view**: its sub-state and, for a born store, the snapshot directory `J` and
the backend file `i0` its name `db` names (`ren j`: the renamed image's inode). -/
abbrev DataView := DataPh × Ino × Ino

/-- (W1) **The removal window's tie**: no `db`, the backend `D` pending (its unlink not durable), and the lifecycle's
tie at the state before the unlink. -/
def dataWinTie (C : CoupleCtx) (d : DataAbs) (b : DbFresh) (D : backend.Data) : Prop :=
  d.db = none ∧ d.pend = some D ∧ freshTie C { d with db := some D, pend := none } b

/-- (W1) **A crash in the removal window** keeps the lifecycle's tie for every phase but the pending one: the outcome
with no `db` at `absent` (which `phaseOk` admits at `.none` and `.unsaved`), the one at `D` at the window's stage. -/
theorem freshTie_crashW {C : CoupleCtx} {d d' : DataAbs} {b : DbFresh} {D : backend.Data}
    (h : dataWinTie C d b D) (hc : dataAbsCrash d d') :
    ∃ b', freshTie C d' b' ∧ ∀ k, phaseOk C k b → (∀ md, k ≠ .pending md) → phaseOk C k b' := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hc with rfl | ⟨X, hX, rfl⟩
  · refine ⟨.absent, ⟨h1, rfl⟩, fun k _ hk => ?_⟩
    cases k with
    | none => trivial
    | unsaved _ => trivial
    | pending md => exact absurd rfl (hk md)
  · rw [h2] at hX; cases hX
    exact ⟨b, h3, fun _ hk _ => hk⟩

/-- (W1) A crash outcome of the window is the state before the unlink, or has no `db`. -/
theorem winTie_out {C : CoupleCtx} {d d' : DataAbs} {b : DbFresh} {D : backend.Data}
    (h : dataWinTie C d b D) (hc : dataAbsCrash d d') :
    d' = { d with db := some D, pend := none } ∨ d'.db = none := by
  obtain ⟨h1, h2, -⟩ := h
  rcases hc with rfl | ⟨X, hX, rfl⟩
  · exact .inr h1
  · rw [h2] at hX; cases hX; exact .inl rfl

/-- (W1) Outside the window the first start's tie is its first disjunct: a lifecycle tie refutes the window's. -/
theorem firstTie_of_fresh {C : CoupleCtx} {d : DataAbs} {Dd : backend.Data} {b : DbFresh}
    (h : dataFirstTie d Dd) (hf : freshTie C d b) :
    d.db.getD ∅ = Dd ∧ (d.pend = none ∨ d.pend = some ∅) := by
  rcases h with h | ⟨h1, h2⟩
  · exact h
  · exfalso
    cases b with
    | absent => rw [hf.2] at h2; cases h2
    | stage D => have := hf.1; rw [h1] at this; cases this

section kbleft
variable [GooseExts] {GF : BundledGFunctors}

/-- (D1b, 2026-12-09) **The client's payload at a fresh member's backend**: none needed while the abstract `db` reads as
`∅` (none yet, or `init`'s empty database), else the payload at it (what a crash leaving the member born carries to
`dataCarry`'s born arm, `dataBirthCrash`). -/
def dataKBLeft (cl : DataCl GF) (d : DataAbs) : IProp GF :=
  iprop((⌜d.db.getD ∅ = ∅⌝ ∗ cl.KBown) ∨ ∃ D, ⌜d.db = some D⌝ ∗ cl.KBc0 D D)

instance dataKBLeft_timeless (cl : DataCl GF) (d : DataAbs) : Timeless (dataKBLeft (GF := GF) cl d) := by
  haveI := cl.hKBc0t
  haveI := cl.hKOt
  unfold dataKBLeft; infer_instance

/-- (hKBnone) **The owner's side of what is left**: the empty arm's, or the payload's (`KBdrop`). -/
theorem dataKBLeft_own (cl : DataCl GF) (d : DataAbs) : dataKBLeft (GF := GF) cl d ⊢ cl.KBown := by
  unfold dataKBLeft
  iintro (⟨-, H⟩ | ⟨%D, -, H⟩)
  · iexact H
  · iapply cl.KBdrop0 D D $$ H

theorem dataKBLeft_gone (cl : DataCl GF) {d : DataAbs} (h : d.db.getD ∅ = ∅) : cl.KBown ⊢ dataKBLeft (GF := GF) cl d := by
  unfold dataKBLeft; iintro H; ileft; iframe H; ipureintro; exact h

theorem dataKBLeft_some0 (cl : DataCl GF) {d : DataAbs} {D : backend.Data} (h : d.db = some D) :
    cl.KBc0 D D ⊢ dataKBLeft (GF := GF) cl d := by
  unfold dataKBLeft; iintro H; iright; iexists D; iframe H; ipureintro; exact h

/-- (#92 D28 (1) (α)) A payload left is carried unkeyed (`KBc_0`). -/
theorem dataKBLeft_some (cl : DataCl GF) {d : DataAbs} {D : backend.Data} (h : d.db = some D) :
    cl.KBc D D ⊢ dataKBLeft (GF := GF) cl d :=
  (cl.KBc_0 D D).trans (dataKBLeft_some0 cl h)

theorem dataKBLeft_out (cl : DataCl GF) {d d' : DataAbs} (h : d'.db = d.db ∨ d'.db.getD ∅ = ∅) :
    dataKBLeft (GF := GF) cl d ⊢ dataKBLeft cl d' := by
  rcases h with h | h
  · unfold dataKBLeft; rw [h]
  · iintro H; iapply dataKBLeft_gone cl h; iapply dataKBLeft_own cl d $$ H

/-- (D10, H7-D10e 2026-12-09, ledger "D10") **The `.none` phase's obligation, the client's**: at the `db` a crash left,
the client's payload there (`dataKBLeft`) and its witness that `wal.Create` has not run give a pre-`wal.Create` stage
(`DataCl.KBpre`). What discharges the `.none` guard of `dataCarry`'s not-born clause (`dataPreNone_holds`): a crash at an
open arm leaves the payload's backend, whose history the body does not see. -/
def dataPreNone (cl : DataCl GF) (d' : DataAbs) : IProp GF :=
  iprop(∀ D, ⌜d'.db = some D⌝ -∗ cl.KBc0 D D -∗ cl.KBnone -∗ ⌜cl.C.preCreate D⌝)

theorem dataPreNone_holds (cl : DataCl GF) (d' : DataAbs) : ⊢ dataPreNone (GF := GF) cl d' := by
  unfold dataPreNone
  iintro %D %_hD HK Hn
  iapply cl.KBpre0 D
  iframe HK Hn

/-- (D10) **The `.none` guard from the payload left and the witness** (a non-empty backend left carries the payload). -/
theorem dataKBLeft_preNone (cl : DataCl GF) (d' : DataAbs) :
    dataKBLeft (GF := GF) cl d' ∗ cl.KBnone ⊢ ⌜∀ D, d'.db = some D → D ≠ ∅ → cl.C.preCreate D⌝ := by
  unfold dataKBLeft
  iintro ⟨(⟨%h, -⟩ | ⟨%D, %hD, HK⟩), Hn⟩
  · ipureintro
    intro D hD hne
    rw [hD, Option.getD_some] at h; exact absurd h hne
  · ihave %hp := cl.KBpre0 D $$ [HK Hn]
    · iframe HK Hn
    ipureintro
    intro D' hD' _
    rw [hD] at hD'; cases hD'; exact hp

end kbleft

/-! ## The rows -/

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (#92 D28 (1) C5, E #92 7613082197) **The restart's one-shot re-key at the backend's data `D`** (the restart contract's
input to its first open): from the image's payload at the run's names (`DataClF.KBrekeyI` at `RK`, whose authorities
make it one-shot). -/
def dataRekeyAt (cl : DataCl GF) (E : CoPset) (D : backend.Data) : IProp GF :=
  iprop(cl.KBc0 D D ={E}=∗ cl.KBc D D)

/-- (liveinst T3, 2026-12-10, ledger "D12′ per open") **The open is retired** (persistent; exported): a live install
has unnamed its file (the rename onto `db` and its `syncDir`, `storage/backend.go:71-75`), so its commits need not be
images (`dataICw`): `applySnapshot`'s old backend after `consistIndex.SetBackend(newbe)` (`server.go:1092`). -/
def dataRetired (o : DataO) : IProp GF := dghostVar o.γrt DFrac.discard true

/-- (liveinst T3) **The open is current** (the body's): the one-shot unshot. -/
def dataLive (o : DataO) : IProp GF := dghostVar o.γrt (DFrac.own 1) false

instance dataRetired_persistent (o : DataO) : Persistent (dataRetired (GF := GF) o) := by
  unfold dataRetired; infer_instance

instance dataRetired_timeless (o : DataO) : Timeless (dataRetired (GF := GF) o) := by
  unfold dataRetired; infer_instance

instance dataLive_timeless (o : DataO) : Timeless (dataLive (GF := GF) o) := by
  unfold dataLive; infer_instance

/-- (liveinst T3) A current open is not retired. -/
theorem dataLive_retired (o : DataO) : dataLive (GF := GF) o ∗ dataRetired o ⊢ False := by
  unfold dataLive dataRetired
  iintro ⟨H1, H2⟩
  ihave %Hv := dghostVar_valid_2 o.γrt false (DFrac.own 1) true DFrac.discard $$ H1 H2
  exfalso; exact absurd Hv.2 (by decide)

/-- (liveinst T3) **The retirement** (at the live install's `syncDir`): the live one-shot becomes the retired witness. -/
theorem dataLive_retire (o : DataO) : dataLive (GF := GF) o ⊢ |==> dataRetired o := by
  unfold dataLive dataRetired
  iintro H
  imod dghostVar_update true o.γrt false $$ H with H
  iapply dghostVar_persist o.γrt 1 true $$ H

/-- (#92 P15 (b) (C), E 7617223469 and 7617400540, 2026-12-11) **Code's half of the generation's current open**
(`γco`): at `run true` code holds one half and the body the other at its open `n` (agreement: code's `o` is `n`, so the
body's `dataLive n` refutes `dataRetired o`, `dataFloorDur.law`); the body holds it whole elsewhere, and moves it to the
new open at the live install's durable rename (`dataLive_dur`, code's half its pre). -/
def dataCurOwn (g : DataG) (o : DataO) : IProp GF := ghostVar g.γco (1 : Qp).half o

instance dataCurOwn_timeless (g : DataG) (o : DataO) : Timeless (dataCurOwn (GF := GF) g o) := by
  unfold dataCurOwn; infer_instance

/-- (P15 (b) (C)) **Code's tie to the store's current open** at the phase `ph`: at `run true` code's half of `γco`, at
`live j true o` the phase names it. -/
def dataCurO (g : DataG) (ph : DataPh) (o : DataO) : IProp GF :=
  iprop((⌜ph = .run true⌝ ∗ dataCurOwn g o) ∨ ⌜∃ j, ph = .live j true o⌝)

instance dataCurO_timeless (g : DataG) (ph : DataPh) (o : DataO) : Timeless (dataCurO (GF := GF) g ph o) := by
  unfold dataCurO; infer_instance

/-- (P15 (b) (C), E 7617400540) **The body's whole `γco`**, at any open: the arms where code holds no half and no open
is current (before the birth, `ren`); `ropen γo n` and `live j true m` hold it whole at their open. -/
def dataCoW (g : DataG) : IProp GF := iprop(∃ o : DataO, ghostVar g.γco 1 o)

/-- (P15 (b) (C)) **The body's `γco` at `run o`**: half at the open `n`, and the other half too at `run false` (code's
at `run true`, `dataCurOwn`). -/
def dataCoRun (g : DataG) (o : Bool) (n : DataO) : IProp GF :=
  iprop(ghostVar g.γco (1 : Qp).half n ∗ (⌜o = true⌝ ∨ ghostVar g.γco (1 : Qp).half n))

instance dataCoW_timeless (g : DataG) : Timeless (dataCoW (GF := GF) g) := by unfold dataCoW; infer_instance
instance dataCoRun_timeless (g : DataG) (o : Bool) (n : DataO) : Timeless (dataCoRun (GF := GF) g o n) := by
  unfold dataCoRun; infer_instance

/-- (P15 (b) (C)) **`dataCurOwn` agrees with the body's half**. -/
theorem dataCurOwn_agree (g : DataG) (o n : DataO) :
    dataCurOwn (GF := GF) g o ∗ ghostVar g.γco (1 : Qp).half n ⊢ ⌜o = n⌝ := by
  unfold dataCurOwn
  iintro ⟨H1, H2⟩
  iapply ghostVar_agree g.γco o _ n _ $$ H1 H2

/-- (P15 (b) (C)) **The give-back**: the body's whole `γco`, moved to `m` and split, code's half `dataCurOwn g m`. -/
theorem dataCoW_give (g : DataG) (m : DataO) :
    dataCoW (GF := GF) g ⊢ |==> (ghostVar g.γco (1 : Qp).half m ∗ dataCurOwn g m) := by
  unfold dataCoW dataCurOwn
  iintro ⟨%o, H⟩
  imod ghostVar_update m g.γco o $$ H with H
  imodintro
  iapply (ghostVar_split_half g.γco (1 : Qp) m).1 $$ H

/-- (P15 (b) (C)) **The take**: code's half at `o` and the body's at `n` give `o = n`, joined whole (moved to `m`). -/
theorem dataCurOwn_take (g : DataG) (o n m : DataO) :
    dataCurOwn (GF := GF) g o ∗ ghostVar g.γco (1 : Qp).half n ⊢ |==> (⌜o = n⌝ ∗ ghostVar g.γco 1 m) := by
  unfold dataCurOwn
  iintro ⟨H1, H2⟩
  icases ghostVar_agree g.γco o _ n _ $$ H1 H2 with %he
  imod ghostVar_update_halves m g.γco o n $$ H1 H2 with ⟨H1, H2⟩
  imodintro
  isplitr; · ipureintro; exact he
  iapply (ghostVar_split_half g.γco (1 : Qp) m).2
  iframe H1 H2

/-- (P15 (b) (C)) **Whole from the two halves at `n`** (`run false`'s, `ropen`'s re-entry). -/
theorem dataCoW_of_halves (g : DataG) (n : DataO) :
    ghostVar (GF := GF) g.γco (1 : Qp).half n ∗ ghostVar g.γco (1 : Qp).half n ⊢ dataCoW g := by
  unfold dataCoW
  iintro ⟨H1, H2⟩
  iexists n
  iapply (ghostVar_split_half g.γco (1 : Qp) n).2
  iframe H1 H2

/-- (P15 (b) (C)) **`run false`'s `γco`, from the whole** (at the open `n`). -/
theorem dataCoRun_false (g : DataG) (n : DataO) :
    dataCoW (GF := GF) g ⊢ |==> dataCoRun g false n := by
  unfold dataCoW dataCoRun
  iintro ⟨%o, H⟩
  imod ghostVar_update n g.γco o $$ H with H
  icases (ghostVar_split_half g.γco (1 : Qp) n).1 $$ H with ⟨H1, H2⟩
  imodintro
  iframe H1
  iright; iexact H2

/-- (P15 (b) (C)) **`run false`'s `γco` whole**. -/
theorem dataCoRun_false_W (g : DataG) (n : DataO) :
    dataCoRun (GF := GF) g false n ⊢ dataCoW g := by
  unfold dataCoRun
  iintro ⟨H1, (%h | H2)⟩
  · cases h
  · iapply dataCoW_of_halves g n; iframe H1 H2

/-- (D10, H7-D10e 2026-12-09, ledger "D10") **The payload's tie**: the open's constants `w = (x, D0)` (the body's floor
and the data at the open, the half of `γdt` the body's other half agrees with at a crash), and the pair above the floor
and live if `D0` is. A commit keeps it (`DataCl.KBord`): it is what the body's frozen facts (`dataDbTie` at the open)
become at the payload's current pair. -/
def dataKBTie (o : DataO) (cl : DataCl GF) (Dl Dc : backend.Data) : IProp GF :=
  iprop(∃ w : Nat × backend.Data, ghostVar o.γdt (1 : Qp).half w ∗
    ⌜w.1 ≤ cl.idx Dl ∧ w.1 ≤ cl.idx Dc ∧ (dbLive w.2 → dbLive Dl ∧ dbLive Dc)⌝)

instance dataKBTie_timeless (o : DataO) (cl : DataCl GF) (Dl Dc : backend.Data) :
    Timeless (dataKBTie (GF := GF) o cl Dl Dc) := by
  unfold dataKBTie; infer_instance

/-- **The component's payload** on the backend's pair `(Dl, Dc)` (D10, H7-D10e 2026-12-09, ledger "D10": was half of
`γdb`): the pair `γdb` whole, the client's payload and the tie. The body holds no part of `γdb` while an open is
current, so the payload's step is the client's and a `ghostVar_update` (`dataKBStep_holds`). -/
def dataKB (o : DataO) (cl : DataCl GF) (Dl Dc : backend.Data) : IProp GF :=
  iprop(ghostVar o.γdb 1 (Dl, Dc) ∗ (dataRetired o ∨ cl.KBc Dl Dc ∗ dataKBTie o cl Dl Dc))

instance dataKB_timeless (o : DataO) (cl : DataCl GF) (Dl Dc : backend.Data) :
    Timeless (dataKB (GF := GF) o cl Dl Dc) := by
  haveI := cl.hKBt Dl Dc
  unfold dataKB dataRetired; infer_instance

/-- (liveinst T3) **The current open's payload**: its live half refutes the retired arm. -/
theorem dataKB_live (o : DataO) (cl : DataCl GF) (Dl Dc : backend.Data) :
    dataLive (GF := GF) o ∗ dataKB o cl Dl Dc ⊢
      dataLive o ∗ ghostVar o.γdb 1 (Dl, Dc) ∗ cl.KBc Dl Dc ∗ dataKBTie o cl Dl Dc := by
  unfold dataKB
  iintro ⟨Hl, Hg, (#Hr | ⟨HK, HT⟩)⟩
  · iexfalso; iapply dataLive_retired o $$ [$Hl $Hr]
  · iframe Hl Hg HK HT

/-- (liveinst T3) **The mode's certificate**: retired, or the client's. -/
def dataICw (o : DataO) (IC : backend.Data → backend.Data → IProp GF) (Dn S : backend.Data) : IProp GF :=
  iprop(dataRetired o ∨ IC Dn S)

/-- (liveinst T3) **The mode's sync output**: retired, or the client's. -/
def dataOutw (o : DataO) (Out : backend.Data → IProp GF) (D : backend.Data) : IProp GF :=
  iprop(dataRetired o ∨ Out D)

/-- (#92 D28 (2), E #92 7610301042) **A first start's open's inputs**: the client's certificate and sync output at the
open, and the names of their saved predicates. The caller allocates them at the open, once the run's names exist, as
the restart's opens take theirs (`dataOpenIn`). Until D28 (2) they were the generation's `DataG.γfic`/`γfout`,
allocated at the member's first boot (`dataBootF`), before any run: a certificate fixed there could not name the run
its open serves. -/
structure DataFO (GF : BundledGFunctors) where
  IC : backend.Data → backend.Data → IProp GF
  Out : backend.Data → IProp GF
  gic : GName
  gout : GName

/-- (#92 D28 (2)) **The open's saved predicates** at the generation's open names `g.o`: the mode's certificate and
sync output (`dataICw`, `dataOutw`) saved at `fo.gic`/`fo.gout`, discarded. -/
def dataFOIn (g : DataG) (fo : DataFO GF) : IProp GF :=
  iprop(savedPredOwn fo.gic DFrac.discard (fun p : backend.Data × backend.Data => dataICw g.o fo.IC p.1 p.2) ∗
    savedPredOwn fo.gout DFrac.discard (dataOutw g.o fo.Out))

instance dataFOIn_persistent (g : DataG) (fo : DataFO GF) : Persistent (dataFOIn (GF := GF) g fo) := by
  unfold dataFOIn; infer_instance

/-- (#92 D28 (2)) **The open's saved predicates allocated** at a certificate and output. -/
theorem dataFOIn_alloc (g : DataG) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) :
    ⊢ |==> ∃ gic gout : GName, dataFOIn (GF := GF) g ⟨IC, Out, gic, gout⟩ := by
  imod saved_pred_alloc (GF := GF) (fun p : backend.Data × backend.Data => dataICw g.o IC p.1 p.2) DFrac.discard
    DFrac.valid_discard with ⟨%gic, #Hic⟩
  imod saved_pred_alloc (GF := GF) (dataOutw g.o Out) DFrac.discard DFrac.valid_discard with ⟨%gout, #Hout⟩
  imodintro
  iexists gic, gout
  iunfold dataFOIn
  iframe Hic Hout

/-- (#92 D28 (2)) `dataFOIn_alloc` with the inputs a variable (its certificate and output named by equations). -/
theorem dataFOIn_allocV (g : DataG) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) :
    ⊢ |==> ∃ fo : DataFO GF, ⌜fo.IC = IC ∧ fo.Out = Out⌝ ∗ dataFOIn (GF := GF) g fo := by
  imod (dataFOIn_alloc (GF := GF) g IC Out) with ⟨%gic, %gout, #H⟩
  imodintro
  iexists ⟨IC, Out, gic, gout⟩
  iframe H
  ipureintro; exact ⟨rfl, rfl⟩

/-- (D10) **The tie read against the body's half** `(x, D0)`: the payload's pair is above the body's floor `x`, and live
if `D0` is. -/
theorem dataKBTie_agree (o : DataO) (cl : DataCl GF) (x : Nat) (D0 Dl Dc : backend.Data) :
    ⊢ ghostVar o.γdt (1 : Qp).half (x, D0) -∗ dataKBTie (GF := GF) o cl Dl Dc -∗
      ⌜x ≤ cl.idx Dl ∧ x ≤ cl.idx Dc ∧ (dbLive D0 → dbLive Dl ∧ dbLive Dc)⌝ := by
  unfold dataKBTie
  iintro H ⟨%w, Hw, %hw⟩
  icases ghostVar_agree _ _ _ _ _ $$ H Hw with %he
  subst he
  ipureintro; exact hw

/-- (D10) `KBord` keeping the payload. -/
theorem dataCl_KBord (cl : DataCl GF) (Dl Dc : backend.Data) :
    cl.KBc Dl Dc ⊢ ⌜cl.idx Dl ≤ cl.idx Dc ∧ (dbLive Dl → dbLive Dc)⌝ ∗ cl.KBc Dl Dc :=
  persistent_entails_right (cl.KBord Dl Dc)

/-- (D10) **The payload at an open**: at `(D, D)`, the tie at `(x, D)` (the body's half the other), for a floor below
`D`. -/
theorem dataKB_intro (o : DataO) (cl : DataCl GF) (x : Nat) (D : backend.Data) (hx : x ≤ cl.idx D) :
    ghostVar o.γdb 1 (D, D) ∗ cl.KBc D D ∗ ghostVar o.γdt (1 : Qp).half (x, D) ⊢ dataKB (GF := GF) o cl D D := by
  unfold dataKB dataKBTie
  iintro ⟨Hdb, HK, Ht⟩
  iframe Hdb
  iright
  iframe HK
  iexists (x, D)
  iframe Ht
  ipureintro
  exact ⟨hx, hx, fun h => ⟨h, h⟩⟩

/-- (D9) **A half of the store's view** (the body's, in every arm; the client's, from `dataBoot_born`). -/
def dataView (g : DataG) (v : DataView) : IProp GF := ghostVar g.γv (1 : Qp).half v

theorem dataView_agree (g : DataG) (v1 v2 : DataView) :
    ⊢ dataView (GF := GF) g v1 -∗ dataView g v2 -∗ ⌜v1 = v2⌝ := by
  iintro H1 H2
  iunfold dataView at H1 H2
  iapply ghostVar_agree g.γv v1 _ v2 _ $$ H1 H2

theorem dataView_update (g : DataG) (v1 v2 v : DataView) :
    ⊢ dataView (GF := GF) g v1 -∗ dataView g v2 ==∗ dataView g v ∗ dataView g v := by
  iintro H1 H2
  iunfold dataView at H1 H2
  iunfold dataView
  iapply ghostVar_update_halves v g.γv v1 v2 $$ H1 H2

/-- **The name `db` of the snapshot directory `J` names the backend file `i0`, across a crash**: `srvDbName`'s
content, the body's share (D8, 2026-12-09: half, `srvRowShare`; code holds the other half, `nameAtFQJ`, for the Go
calls on the backend path; until then the whole claim). -/
def dataDbName (J i0 : Ino) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
    nameCrash h J go!"db" (durNamed i0))

/-- (D8) **The name `db` at rest, whole** (the idle's: before a store holds the body's half and code the other):
the whole claim, its current entry the backend file `i0`, and the crash promise. -/
def dataDbNameW (J i0 : Ino) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file i0)⌝ ∗
    osNames J (.only [go!"db"]) (DFrac.own 1) h ∗ nameCrash h J go!"db" (durNamed i0))

/-- (D5) **The name `db` during the recovery's rename**: the old backend file `i0` or the received image's `is`, across a
crash (`bkRenNameF`'s claim and promise, `durOldNew`, at the body's half, D8: code's half is the rename's `bkRecParts`
row; the shared invariant is `dataH`'s). (#92 d4 M′ C2 step 3, ledger "#92 d4 M′ C2/C3": the pair promise) The history
is the one before the rename, `h0` (with `db`'s promise there, `durNamed i0`), with the rename's entry `er` logged at
`xr`: a crash over this claim and the lent source's (`dataRenRec`, the same entry) keeps or loses the rename whole
(`crashLeaves_ren_pair`). -/
def dataRenName (J i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
    nameCrash h J go!"db" (durOldNew i0 is) ∗
    ∃ (h0 : NamesH) (cd : Ents), ⌜h = h0.log xr er cd ∧ cd !! go!"db" = some (.file is) ∧ er.op.Writes J go!"db"⌝ ∗
      nameCrash h0 J go!"db" (durNamed i0))

/-- (D9) The body's name `db` at the phase `ph` (`moved`, `run o`, `ropen`): its half of the claim and its half of the
view at `(ph, J, i0)`. -/
def dataDbNameV (g : DataG) (ph : DataPh) (J i0 : Ino) : IProp GF :=
  iprop(dataDbName J i0 ∗ dataView g (ph, J, i0))

/-- (D9) The body's name `db` during the rename of the image `j`: the view at the renamed inode `is`. -/
def dataRenNameV (g : DataG) (j : w64) (J i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) : IProp GF :=
  iprop(dataRenName J i0 is xr er ∗ dataView g (.ren j, J, is))

/-- (liveinst T1, D-T1.2) The body's name `db` during a live install of the image `j`, before the rename's `syncDir`:
the rename's claim and pair promise, and the view at the renamed inode `is`. -/
def dataLiveNameV (g : DataG) (j : w64) (m : DataO) (J i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) : IProp GF :=
  iprop(dataRenName J i0 is xr er ∗ dataView g (.live j false m, J, is))

/-! ### The snapshot directory's claim in a fresh row (route (A)) -/

/-- (route (A)) **The data directory's claims below `jd`, with the snapshot directory's invariant**: as
`dataSubClaims`, but on `js` only the name `db` (before the backend's move, `e = false`) or nothing (after it, when
`dataDbName` holds `db`): every other name of `member/snap` (`.touch`, the `<i>.snap.db` names, temporaries) is the
snapshot directory's invariant's (`snap.snapDirOwn`'s `.except snapDirNames` and `snapFreeAll`'s), allocated when the
first start makes the directory, so that received images may land while the member is fresh. The claim on `db` at
its own fraction `qs` (the claim split (a), 2026-12-09: the body holds half, code the other, `removeBackendDurably`'s
share `q`). -/
def dataSubRowA (e : Bool) (q qs : Qp) (ms : DataSub) : IProp GF :=
  match ms with
  | none => iprop(True)
  | some (jm, cm, none) => cm.own jm q
  | some (jm, cm, some (js, hs)) =>
      iprop(cm.own jm q ∗ if e then iprop(True) else osNames js (.only [go!"db"]) (DFrac.own qs) hs)

/-- (snap-lend R1, H7-data2 2026-12-09; ledger "snap-lend (hTM, hSS)") **Code's half of the first start's directory
claims at the row state `x = (jd, cd, ms, Dd)`**: of the data directory's and, once made, `member`'s (the body's
`dataDirs` holds the other halves). What the lent `TouchDirAll`s and `bootstrapSnapshot` take from their caller
(`osNamesLend`, `osNamesLendMk`: the body lends its own half per step). -/
def dataRowC (x : Ino × DirCl × DataSub × backend.Data) : IProp GF :=
  iprop(x.2.1.own x.1 (1 : Qp).half ∗ match x.2.2.1 with
    | some (jm, cm, _) => cm.own jm (1 : Qp).half
    | none => iprop(True))

end rows

/-- (route (A)) **`dataLeftP` with the snapshot directory's other names the invariant's**: as `dataLeftP` above
`member/snap`; in it, only `db`'s crash outcome (nothing or a file). -/
def dataLeftPA [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (blank : Bool) (K : Nat → Prop) : Prop :=
  (∀ b, (cd.val jd K b).isSome → b ∈ [go!".touch", go!"member"]) ∧ touchP (cd.val jd K) ∧
  ((cd.val jd K go!"member" = none ∧ blank = false) ∨
   ∃ jm cm ss, ms = some (jm, cm, ss) ∧ cd.val jd K go!"member" = some (.dir jm) ∧
    (∀ b, (cm.val jm K b).isSome → b ∈ [go!".touch", go!"snap"]) ∧ touchP (cm.val jm K) ∧
    ((cm.val jm K go!"snap" = none ∧ blank = false) ∨
     ∃ js hs, ss = some (js, hs) ∧ cm.val jm K go!"snap" = some (.dir js) ∧
      (hs.valAfter js K go!"db" = none ∨ ∃ i, hs.valAfter js K go!"db" = some (.file i))))

/-- (snap-lend R1, H7-data2 2026-12-09; ledger "snap-lend (hTM, hSS)") **The row's directories are the claims' current
entries**: once the row names `member` at `jm`, `jd`'s claims hold it there now (a crash keeping every entry), and once
it names `member/snap` at `js`, `jm`'s claims hold that. `dataLeftHA` gives the converse (no row, no directory); the
first start never removes them. What the lent `TouchDirAll(member)` and `bootstrapSnapshot` read to pick their mode
(a `mkdir`, or the existing directory and its spine). -/
def dataMsTie [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) : Prop :=
  ∀ jm cm ss, ms = some (jm, cm, ss) → cd.val jd (fun _ => True) go!"member" = some (.dir jm) ∧
    ∀ js hs, ss = some (js, hs) → cm.val jm (fun _ => True) go!"snap" = some (.dir js)

/-- `dataMsTie` does not read the snapshot directory's claim history. -/
theorem dataMsTie_hs [GooseExts] {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH}
    (h : dataMsTie jd cd (some (jm, cm, some (js, hs)))) : dataMsTie jd cd (some (jm, cm, some (js, hs'))) := by
  intro jm' cm' ss' he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := h jm cm (some (js, hs)) rfl
  refine ⟨h1, fun js' hs'' he' => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  exact h2 js hs rfl

/-- (route (A)) `dataLeftH` at `dataLeftPA`. -/
def dataLeftHA [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (blank : Bool) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) → dataLeftPA jd cd ms blank K

theorem dataLeftPA_of_dataLeftP [GooseExts] {jd : Ino} {cd : DirCl} {ms : DataSub} {blank : Bool} {K : Nat → Prop}
    (h : dataLeftP jd cd ms blank K) : dataLeftPA jd cd ms blank K := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm, cm, ss, e1, e2, e3, e4, h5⟩
  · exact .inl h3
  · refine .inr ⟨jm, cm, ss, e1, e2, e3, e4, ?_⟩
    rcases h5 with h5 | ⟨js, hs, f1, f2, -, -, f5, -⟩
    · exact .inl h5
    · exact .inr ⟨js, hs, f1, f2, f5⟩

/-- (M2, 2026-12-09) **The name `db` unreachable after a crash keeping `K`**: the member directory, the snapshot
directory or the name `db` of the row's claims lost (before `member/snap` is made, always: no file). -/
def dataDbGoneK [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (K : Nat → Prop) : Prop :=
  match ms with
  | some (jm, cm, some (js, hs)) => cd.val jd K go!"member" ≠ some (.dir jm) ∨
      cm.val jm K go!"snap" ≠ some (.dir js) ∨ hs.valAfter js K go!"db" = none
  | _ => True

/-- (M2, 2026-12-09) **A crash that loses `db` leaves the abstract `db` empty**: at every crash keeping the claims'
entries below the commit bound `n` where `db` is unreachable, the abstract `db` is `∅` (`none` read as `∅`), or its
removal is pending (`dataFirstTie`). What `first`'s crash needs to pick the crash outcome; the steps that make the
directories, create `db` (after both directories' entries are below `n`) and remove it (`pend := some ∅` from the
unlink to its sync) keep it. (ps2-f0e, 2026-12-09) `opened`'s body holds it too, for the same reason: from the
crash-mode open's commit point the name `db` is pending (`dataDbOpened`'s `pendNamed`), and a crash losing it (or
`member`, `member/snap`) must leave the abstract `db` empty. Go: the crash-mode `Open` creates `db` and syncs only the
file (`init`'s `fdatasync`; bbolt and `backend.New` sync no directory), so until the name is durable the only data is
`init`'s, `∅`; the first commit (`CreateMetaBucket`, `bootstrap.go`) runs after `Open` returns, and the durable data
moves past `∅` only at a commit's sync, after the create entry is committed. An obligation on the (unwritten) open
step: it establishes the tie (at `∅` for a created file, from `first`'s for an existing one) and the commit step
keeps it with `n` raised past the create entry. -/
def dataGoneTie [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (d : DataAbs) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
    dataDbGoneK jd cd ms K → d.db.getD ∅ = ∅ ∨ d.pend = some ∅

/-- ((b′), D29, #92 7610824839, d26b 2026-12-11) **The made directories survive every crash keeping the claims' entries
below `n`**: once the row names `member/snap`, a crash keeping those entries keeps `member` at `jm` in `jd` and `snap` at
`js` in `jm`. The made rows state it (`.first` once the pin is set, `.opened`): the pin, the snapshot directory's
invariant and its handle are set at `TouchDirAll(SnapDir)`'s return (`bootstrap.go:243`), after the fork's
`TouchDirAll` synced the parent (`client/pkg/fileutil/fileutil.go:57-62, :80-84`), which raises `n` past both mkdirs
(`fileutil.TouchDirAll.spec`'s `.dir` arm, #92 item 7). So a not-born crash after the pin never loses the directory,
whose images (bare `cl.imgC`, D6) it cannot refute. -/
def dataMkDur [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
    ∀ jm cm js hs, ms = some (jm, cm, some (js, hs)) →
      cd.val jd K go!"member" = some (.dir jm) ∧ cm.val jm K go!"snap" = some (.dir js)

/-- `dataMkDur` is monotone in the commit bound. -/
theorem dataMkDur_mono [GooseExts] {jd : Ino} {cd : DirCl} {ms : DataSub} {n n' : Nat} (hn : n ≤ n')
    (h : dataMkDur jd cd ms n) : dataMkDur jd cd ms n' :=
  fun K hK => h K (fun c hc y e E he hy => hK c hc y e E he (Nat.lt_of_lt_of_le hy hn))

/-! ### The first start's `db` row, settled at every `blank` (H7-dataB, 2026-12-09) -/

section dbkeepS
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [L : GooseLocalGS GF]

/-- (H7-dataB, 2026-12-09, ledger "the first start's torn open lend", F2) **`dbIdle` settled at every `blank`**: the
image arm keeps the settled facts (`0 < len`, no sync cut, the sync sizes) at `blank = true` too, where `dbIdle` drops
them; the data is restricted (`∅` or the meta bucket alone) only at `blank = false`. What the crash-mode `Open` of a
torn first start needs (`fileHoldsMDurCI`), and what the idle's file is (`dataDbLeftAt`: settled). -/
def dbIdleS (blank : Bool) (D : bbolt.Data) : CState → IProp GF
  | none => iprop(⌜D = ∅⌝)
  | some (_, x) => iprop(∃ (m : OsMeta) (bs : List w8), ⌜x = durSt m bs⌝ ∗ (⌜bbolt.initImgC m bs ∧ D = ∅⌝ ∨
      ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧
        bbolt.boltImage bs D ∧ bs.length ≤ bbolt.boltMaxMapSize⌝ ∗ bbolt.boltImageRcpt (hG := ⟨G, L⟩) bs ∗
        ⌜0 < bs.length ∧ m.cut = none ∧ (∃ l, m.xs = some l ∧ ∀ x ∈ l, x = bs.length) ∧
          (D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅ ∨
            blank = true)⌝))

/-- (H7-dataB) **`dbKeepF` over `dbIdleS`** (the `.first` body's `db` row, `dataDbFirst`). -/
def dbKeepFS (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) : IProp GF :=
  iprop(∃ (γk : GName) (s : CState), ghostVar γk (1 : Qp).half s ∗ invResS (L := L) s ∗ dbStOk (L := L) blank s ∗
    ⌜dbTie js hs n s⌝ ∗
    ghostVar γk (1 : Qp).half s ∗ thrResS (L := L) s ∗ ⌜CsWf s⌝ ∗ dbIdleS blank D s)

theorem dbIdleS_weak (blank : Bool) (D : bbolt.Data) (s : CState) :
    dbIdleS (L := L) blank D s ⊢ dbIdle (L := L) blank D s := by
  rcases s with _ | ⟨i, x⟩
  · unfold dbIdleS dbIdle; exact .rfl
  · unfold dbIdleS dbIdle
    iintro ⟨%m, %bs, %hx, (%h | ⟨%hm, Hr, %hs⟩)⟩
    · iexists m, bs
      isplitr; · ipureintro; exact hx
      ileft; ipureintro; exact h
    · iexists m, bs
      isplitr; · ipureintro; exact hx
      iright
      isplitr; · ipureintro; exact hm
      isplitl [Hr]; · iexact Hr
      ipureintro
      obtain ⟨hpos, hcut, hxs, hD⟩ := hs
      rcases hD with hD | hD | hb
      · exact .inl ⟨hpos, hcut, hxs, .inl hD⟩
      · exact .inl ⟨hpos, hcut, hxs, .inr hD⟩
      · exact .inr hb

theorem dbIdleS_of_false (D : bbolt.Data) (s : CState) :
    dbIdle (L := L) false D s ⊢ dbIdleS (L := L) false D s := by
  rcases s with _ | ⟨i, x⟩
  · unfold dbIdleS dbIdle; exact .rfl
  · unfold dbIdleS dbIdle
    iintro ⟨%m, %bs, %hx, (%h | ⟨%hm, Hr, %hs⟩)⟩
    · iexists m, bs
      isplitr; · ipureintro; exact hx
      ileft; ipureintro; exact h
    · iexists m, bs
      isplitr; · ipureintro; exact hx
      iright
      isplitr; · ipureintro; exact hm
      isplitl [Hr]; · iexact Hr
      ipureintro
      rcases hs with ⟨hpos, hcut, hxs, hD⟩ | hb
      · rcases hD with hD | hD
        · exact ⟨hpos, hcut, hxs, .inl hD⟩
        · exact ⟨hpos, hcut, hxs, .inr (.inl hD)⟩
      · simp at hb

/-- (H7-dataB) The settled row is a row (`dbKeepF`'s readers: the crash, `dbKeepF_crashD`). -/
theorem dbKeepFS_weak (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) :
    dbKeepFS (L := L) js hs n blank D ⊢ dbKeepF (L := L) js hs n blank D := by
  unfold dbKeepFS dbKeepF
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hv2, Ht, %hwf, Hid⟩
  iexists γk, s
  iframe Hv1 Hi Hok
  isplitr; · ipureintro; exact ht
  iframe Hv2 Ht
  isplitr; · ipureintro; exact hwf
  iapply dbIdleS_weak; iexact Hid

/-- (H7-dataB) At `blank = false` every row is settled. -/
theorem dbKeepFS_of_false (js : Ino) (hs : NamesH) (n : Nat) (D : bbolt.Data) :
    dbKeepF (L := L) js hs n false D ⊢ dbKeepFS (L := L) js hs n false D := by
  unfold dbKeepFS dbKeepF
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hv2, Ht, %hwf, Hid⟩
  iexists γk, s
  iframe Hv1 Hi Hok
  isplitr; · ipureintro; exact ht
  iframe Hv2 Ht
  isplitr; · ipureintro; exact hwf
  iapply dbIdleS_of_false; iexact Hid

/-- (H7-dataB) The row at another claim history `hs'` that ties every state `hs` ties (a step's outcome on the claim). -/
theorem dbKeepFS_retie (js : Ino) (hs hs' : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data)
    (h : ∀ s, dbTie js hs n s → dbTie js hs' n s) :
    dbKeepFS (L := L) js hs n blank D ⊢ dbKeepFS (L := L) js hs' n blank D := by
  unfold dbKeepFS
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro; exact h s ht

/-- (window, #92 7608694065; the lead's (c), 2026-12-11) **`dbTie` over the crashes keeping the window's `mkdir`**
(the log index `x` of `member/snap`'s `mkdir`): in the window the commit bound `n` may not yet cover `x`, and a crash
dropping `x` reads `db` in no directory of the row (`jm`'s `snap` does not name `js`, `dataWinK`), so the tie is needed
only at `K x`. Past the return (every writer of `db` in `js` below `n`) it is `dbTie` again (`dbKeepFSX_close`). -/
def dbTieX (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (s : CState) : Prop :=
  ∀ K : Nat → Prop, K x → (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) →
    ∀ i, hs.valAfter js K go!"db" = some (.file i) → sIno s = some i

/-- (window) **`dbKeepFS` at the window's tie `dbTieX x`** (the window arm's `db` row, `dataDbFirstF`). -/
def dbKeepFSX (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) : IProp GF :=
  iprop(∃ (γk : GName) (s : CState), ghostVar γk (1 : Qp).half s ∗ invResS (L := L) s ∗ dbStOk (L := L) blank s ∗
    ⌜dbTieX x js hs n s⌝ ∗
    ghostVar γk (1 : Qp).half s ∗ thrResS (L := L) s ∗ ⌜CsWf s⌝ ∗ dbIdleS blank D s)

/-- (window) **The window's row made fresh** (the snapshot directory's `mkdir`): state `none`, `db` absent at every
crash keeping the `mkdir` (`mkNew`'s crash value). -/
theorem dbKeepFSX_fresh (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool)
    (hnone : ∀ K : Nat → Prop, K x → hs.valAfter js K go!"db" = none) :
    ⊢ |==> dbKeepFSX (L := L) x js hs n blank ∅ := by
  imod ghostVar_alloc (GF := GF) (none : CState) with ⟨%γk, Hv⟩
  icases (ghostVar_split_half γk (1 : Qp) (none : CState)).1 $$ Hv with ⟨Hv1, Hv2⟩
  imodintro
  unfold dbKeepFSX
  iexists γk, none
  iframe Hv1
  simp only [invResS, dbStOk, thrResS, dbIdleS, CsWf]
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro
    intro K hKx _ i hv
    rw [hnone K hKx] at hv; cases hv
  iframe Hv2
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  ipureintro; trivial

/-- (window) **The window's row across a step of `js`'s claim keeping `db`'s value at every crash keeping `x`**. -/
theorem dbKeepFSX_retie (x : Nat) (js : Ino) (hs hs' : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data)
    (h : ∀ s, dbTieX x js hs n s → dbTieX x js hs' n s) :
    dbKeepFSX (L := L) x js hs n blank D ⊢ dbKeepFSX (L := L) x js hs' n blank D := by
  unfold dbKeepFSX
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro; exact h s ht

/-- (window) Every row is a window row (the tie at fewer crashes). -/
theorem dbKeepFS_X (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) :
    dbKeepFS (L := L) js hs n blank D ⊢ dbKeepFSX (L := L) x js hs n blank D := by
  unfold dbKeepFS dbKeepFSX
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro; exact fun K _ hK => ht K hK

/-- (window) `valAfter` reads only the kept-ness of the entries writing the name. -/
theorem valAfter_congr_writers (h : NamesH) (j : Ino) (b : GoString) (K K' : Nat → Prop)
    (hKK : ∀ y e E, (y, e, E) ∈ h.ents → e.op.Writes j b → (K y ↔ K' y)) :
    h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  have : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) := by
    apply List.filter_congr
    intro xe hxe
    obtain ⟨y, e, E⟩ := xe
    by_cases hw : e.op.Writes j b
    · simp only [hw, and_true, (hKK y e E hxe hw)]
    · simp only [hw, and_false]
  rw [this]

/-- (window) **Out of the window** (the return, `bootstrapSnapshot`'s C1(a)): once every entry of `hs` writing `db`
is below the bound, a crash keeping `hs`'s entries below `n` reads `db` as the crash keeping everything does, and that
one keeps the `mkdir`: the window's tie is `dbTie` again. -/
theorem dbKeepFSX_close (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n) :
    dbKeepFSX (L := L) x js hs n blank D ⊢ dbKeepFS (L := L) js hs n blank D := by
  unfold dbKeepFS dbKeepFSX
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro
  intro K hK i hf
  rw [valAfter_congr_writers hs js go!"db" K (fun _ => True)
    (fun y e E hy hwr => ⟨fun _ => trivial, fun _ => hK y e E hy (hw y e E hy hwr)⟩)] at hf
  exact ht (fun _ => True) trivial (fun _ _ _ _ _ => trivial) i hf

/-- (window, #92 7608694065) **The `db` row at a state naming the file `i`** (`dbKeepF` with its tie read at one
crash: `dbKeepF_crashD`'s and the window's row `dbKeepFSX`'s common form). -/
def dbKeepFAt (i : Ino) (blank : Bool) (D : bbolt.Data) : IProp GF :=
  iprop(∃ (γk : GName) (s : CState), ghostVar γk (1 : Qp).half s ∗ invResS (L := L) s ∗ dbStOk (L := L) blank s ∗
    ⌜sIno s = some i⌝ ∗
    ghostVar γk (1 : Qp).half s ∗ thrResS (L := L) s ∗ ⌜CsWf s⌝ ∗ dbIdle (L := L) blank D s)

/-- (window) **The row read at a crash keeping its claim's entries below `n`**. -/
theorem dbKeepFS_at (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) (K : Nat → Prop)
    (i : Ino) (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hf : hs.valAfter js K go!"db" = some (.file i)) :
    dbKeepFS (L := L) js hs n blank D ⊢ dbKeepFAt (L := L) i blank D := by
  unfold dbKeepFS dbKeepFAt
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hv2, Ht, %hwf, Hid⟩
  iexists γk, s
  isplitl [Hv1]; · iexact Hv1
  isplitl [Hi]; · iexact Hi
  isplitl [Hok]; · iexact Hok
  isplitr; · ipureintro; exact ht K hK i hf
  isplitl [Hv2]; · iexact Hv2
  isplitl [Ht]; · iexact Ht
  isplitr; · ipureintro; exact hwf
  iapply dbIdleS_weak; iexact Hid

/-- (window) **The window row read at a crash keeping `x`**: the state names the file the crash finds. -/
theorem dbKeepFSX_at (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) (K : Nat → Prop)
    (i : Ino) (hKx : K x) (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hf : hs.valAfter js K go!"db" = some (.file i)) :
    dbKeepFSX (L := L) x js hs n blank D ⊢ dbKeepFAt (L := L) i blank D := by
  unfold dbKeepFSX dbKeepFAt
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hv2, Ht, %hwf, Hid⟩
  iexists γk, s
  isplitl [Hv1]; · iexact Hv1
  isplitl [Hi]; · iexact Hi
  isplitl [Hok]; · iexact Hok
  isplitr; · ipureintro; exact ht K hKx hK i hf
  isplitl [Hv2]; · iexact Hv2
  isplitl [Ht]; · iexact Ht
  isplitr; · ipureintro; exact hwf
  iapply dbIdleS_weak; iexact Hid

end dbkeepS

/-! The generation's take token: ghost state only, over `AllG`, before the rows that name it (`dataRmG`'s mark). -/
section takeG
variable {GF : BundledGFunctors} [AllG GF]

/-- (liveinst T1, D-T1.4′, 2026-12-10) **The take token's value**: the revival take (`none` until made, then
`some (j, Js, Dj)`, discarded), the ceiling `x0` (the floor is at most `x0`), and the live take in flight (`none`, or
`some (j, Dj)` from `dataLiveTake` to `dataLive_dur`). (D26 route (b) D1, #92 7609291060, 2026-12-11) Both takes record
the image `Dj` they read from the snapshot directory, so the take's later steps (the lent rename, the live install)
agree on it through the token (`dataTakeMark_agree`, `dataTakeLive_agree`), in place of the store's image registry
`γs` (deleted): a take mints its own mark, so a second generation's take of the same index needs no agreement with an
earlier one. -/
abbrev DataTk := Option (Nat × Ino × backend.Data) × Nat × Option (w64 × backend.Data)

/-- (gap (L), (β′)) **The generation's revival take, not yet made, at the boot floor `x0`, no live take in flight**: a
half of `g.γtk` at `(none, x0, none)`. Code holds one half (from `dataBoot_born`, the birth), the body's floor
(`dataFloorT`) the other, with its floor `x ≤ x0`: at a take, the halves' agreement bounds the body's floor by what code
knows of `x0` (its ceiling). -/
def dataTakeFree (g : DataG) (x0 : Nat) : IProp GF :=
  dghostVar g.γtk (DFrac.own (1 : Qp).half) ((none, x0, none) : DataTk)

instance dataTakeFree_timeless (g : DataG) (x0 : Nat) : Timeless (dataTakeFree (GF := GF) g x0) := by
  unfold dataTakeFree; infer_instance

/-- (gap (L)) **The generation's revival take was made at `j`** (persistent: `g.γtk` discarded at
`(some (j, Js, Dj), x0, none)`). (M′'s lend, H7-lend 2026-12-09, ledger "the take mark pins the lent file's directory") With
the directory `Js` of the lent file's claim (the token's `js`): a crash before the rename is durable names the lent
claim's directory from the mark. (D26 (b) D1, 2026-12-11) With the image `Dj` the take read. -/
def dataTakeMark (g : DataG) (j : w64) (Js : Ino) (Dj : backend.Data) : IProp GF :=
  iprop(∃ x0 : Nat, dghostVar g.γtk DFrac.discard ((some (uint.nat j, Js, Dj), x0, none) : DataTk))

instance dataTakeMark_persistent (g : DataG) (j : w64) (Js : Ino) (Dj : backend.Data) :
    Persistent (dataTakeMark (GF := GF) g j Js Dj) := by
  unfold dataTakeMark; infer_instance

/-- Two take marks agree (one take per generation): the index, the directory and (D26 (b) D1) the image. -/
theorem dataTakeMark_agree (g : DataG) (j j' : w64) (Js Js' : Ino) (Dj Dj' : backend.Data) :
    dataTakeMark (GF := GF) g j Js Dj ∗ dataTakeMark g j' Js' Dj' ⊢ ⌜uint.nat j = uint.nat j' ∧ Js = Js' ∧ Dj = Dj'⌝ := by
  unfold dataTakeMark
  iintro ⟨⟨%x0, H1⟩, ⟨%x1, H2⟩⟩
  icases dghostVar_agree g.γtk _ _ _ _ $$ H1 H2 with %hag
  simp only [Prod.mk.injEq, Option.some.injEq] at hag
  ipureintro; exact ⟨hag.1.1, hag.1.2.1, hag.1.2.2⟩

/-- (liveinst T1, D-T1.4′, 2026-12-10) **A live take of `j` in flight, at the ceiling `x0`**: a half of `g.γtk` at
`(none, x0, some (j, Dj))`. Code's half is the live install's ticket (out of `dataLiveTake`, into `dataLive_ren` and
`dataLive_dur`); the floor's is the in-flight state's. It disagrees with `dataTakeFree` (one live take at a time) and
with every revival mark (no live take beside a revival take). (D26 (b) D1, 2026-12-11) With the image `Dj` the take
read (`dataTakeLive_agree`). -/
def dataTakeLive (g : DataG) (x0 : Nat) (j : w64) (Dj : backend.Data) : IProp GF :=
  dghostVar g.γtk (DFrac.own (1 : Qp).half) ((none, x0, some (j, Dj)) : DataTk)

instance dataTakeLive_timeless (g : DataG) (x0 : Nat) (j : w64) (Dj : backend.Data) :
    Timeless (dataTakeLive (GF := GF) g x0 j Dj) := by
  unfold dataTakeLive; infer_instance

/-- (D26 (b) D1, 2026-12-11) **The two halves of a live take agree**: the ceiling, the index and the image. -/
theorem dataTakeLive_agree (g : DataG) (x0 x1 : Nat) (j j' : w64) (Dj Dj' : backend.Data) :
    dataTakeLive (GF := GF) g x0 j Dj ∗ dataTakeLive g x1 j' Dj' ⊢
      dataTakeLive (GF := GF) g x0 j Dj ∗ dataTakeLive g x1 j' Dj' ∗ ⌜x0 = x1 ∧ j = j' ∧ Dj = Dj'⌝ := by
  unfold dataTakeLive
  iintro ⟨H1, H2⟩
  icases dghostVar_agree g.γtk _ _ _ _ $$ H1 H2 with %hag
  simp only [Prod.mk.injEq, Option.some.injEq, true_and] at hag
  iframe H1 H2
  ipureintro; exact ⟨hag.1, hag.2.1, hag.2.2⟩

/-- (liveinst T1, D-T1.4′, 2026-12-10) **A live take's mark at `j`** (persistent): `j` in the generation's live-take
registry `g.γlt` (`dataLiveReg`). The live take's removal fact (`dataRmG`). -/
def dataLMark (g : DataG) (j : w64) : IProp GF := ghostMapElem g.γlt j DFrac.discard ()

instance dataLMark_persistent (g : DataG) (j : w64) : Persistent (dataLMark (GF := GF) g j) := by
  unfold dataLMark; infer_instance

instance dataLMark_timeless (g : DataG) (j : w64) : Timeless (dataLMark (GF := GF) g j) := by
  unfold dataLMark; infer_instance

/-- (#92 d4 hSC revival live-install, Option U, 2026-12-11, `notes/hsc-laws.md` "a revival generation has no later live
install") **The revival take made at `j`, a half of its ticket**: a half of `g.γtk` at `(some (j, Js, Dj), x0, none)`,
owned (`dataTakeMark`'s value, not discarded), so the token can be freed again. Code's half is the revival's ticket
(out of `dataSnapTake`, through the lent rename `dataRen_stepL` into `dataRen_done`, which frees the token at `j` and gives
code its free half back); the floor's is `dataFloorT`'s revival disjunct. It disagrees with `dataTakeFree` and with
`dataTakeLive` (so neither a live take nor a free half meets a revival ticket). -/
def dataTakeRev (g : DataG) (x0 : Nat) (j : w64) (Js : Ino) (Dj : backend.Data) : IProp GF :=
  dghostVar g.γtk (DFrac.own (1 : Qp).half) ((some (uint.nat j, Js, Dj), x0, none) : DataTk)

instance dataTakeRev_timeless (g : DataG) (x0 : Nat) (j : w64) (Js : Ino) (Dj : backend.Data) :
    Timeless (dataTakeRev (GF := GF) g x0 j Js Dj) := by
  unfold dataTakeRev; infer_instance

/-- The two halves of a revival ticket agree: the ceiling, the index, the directory and the image. -/
theorem dataTakeRev_agree (g : DataG) (x0 x1 : Nat) (j j' : w64) (Js Js' : Ino) (Dj Dj' : backend.Data) :
    dataTakeRev (GF := GF) g x0 j Js Dj ∗ dataTakeRev g x1 j' Js' Dj' ⊢
      dataTakeRev (GF := GF) g x0 j Js Dj ∗ dataTakeRev g x1 j' Js' Dj' ∗ ⌜x0 = x1 ∧ j = j' ∧ Js = Js' ∧ Dj = Dj'⌝ := by
  unfold dataTakeRev
  iintro ⟨H1, H2⟩
  icases dghostVar_agree g.γtk _ _ _ _ $$ H1 H2 with %hag
  simp only [Prod.mk.injEq, Option.some.injEq] at hag
  obtain ⟨⟨hj, hJs, hDj⟩, hx, -⟩ := hag
  have hjj : j = j' := by
    apply BitVec.eq_of_toNat_eq
    simp only [uint.nat, W64] at hj ⊢
    omega
  iframe H1 H2
  ipureintro; exact ⟨hx, hjj, hJs, hDj⟩

end takeG

section rows2
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The claims of a first start's directories** (`dataKeepF`'s body without its `db` row, route (A)'s
`dataSubRowA`): the data directory `dd` a root `jd` of `R` other than the WAL root, the claims in `dataLeftHA`'s shape
at the commit bound `n` (at some `blank`: the coupling's), the commit bound, the row state `(jd, cd, ms, Dd)` whole;
half of `jd`'s and `jm`'s claims (snap-lend R1, 2026-12-09: code holds the other halves, `dataRowC`), the row's
directories named as the claims have them now (`dataMsTie`, snap-lend R1);
half of the claim on `member/snap/db` (the claim split (a), 2026-12-09: the other half code's, `S.Fx0`'s rows). -/
def dataDirs (c : DataN) (g : DataG) (e blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data) :
    IProp GF :=
  iprop(⌜(c.dd, jd) ∈ c.R ∧ c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧ dataLeftHA jd cd ms n blank⌝ ∗
    cd.own jd (1 : Qp).half ∗ dataSubRowA e (1 : Qp).half (1 : Qp).half ms ∗ osCommitLb n ∗ ghostVar g.γdr (1 : Qp).half (jd, cd, ms, Dd) ∗
    ⌜dataMsTie jd cd ms⌝)

/-- **The first start's `db` row before the open** (`dataDbRow`'s first arm): once the snapshot directory `js` is
made, the file `db` in the crash-aware form at the data `Dd` with its durability condition and the backend file's
one-shot pending (half since H7-d11, 2026-12-09: code holds the other, `dataCodeF`, as the main tree's `dataDbRow`);
before, no file (`Dd = ∅`). -/
def dataDbFirst (c : DataN) (g : DataG) (blank : Bool) (ms : DataSub) (n : Nat) (Dd : backend.Data) : IProp GF :=
  match ms with
  | some (_, _, some (js, hs)) =>
      iprop(⌜dbDurOk js hs n⌝ ∗ dbKeepFS (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank Dd ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ∃ J i0 : Ino, dataView g (.first, J, i0))
  | _ => iprop(⌜Dd = ∅⌝ ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ∃ J i0 : Ino, dataView g (.first, J, i0))

/-- (window, the lead's (c), 2026-12-11) **A crash finding `member/snap` at the row's `js` kept its `mkdir`** (logged at
`x`): at every crash keeping the claims' entries below `n`, `jm`'s `snap` naming `js` forces `K x`. The mkdir lender
makes it (`snap` was absent at every such crash before the `mkdir`, `dataLeftHA`, and the `mkdir` is the claim's last
entry writing `snap`); the window's crash uses it to read the `db` row at `K x` (`dbKeepFSX_at`). -/
def dataWinK [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (n x : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
    ∀ jm cm js hs, ms = some (jm, cm, some (js, hs)) → cd.val jd K go!"member" = some (.dir jm) →
      cm.val jm K go!"snap" = some (.dir js) → K x

/-- (window, the lead's (c)) **The `db` row at the window flag `w`**: `dataDbFirst` outside the window; in it, at the
`mkdir`'s index `x` (`dataWinK`), the row's tie only at crashes keeping `x` (`dbKeepFSX`):
the commit bound need not cover `x` until `bootstrapSnapshot` returns, and a new directory's claim says nothing of
crashes dropping its `mkdir` (#92, hss3: `osNames_newDir_fresh` covers `K x` only). The `.first` arm's row. -/
def dataDbFirstF (w : Bool) (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub)
    (n : Nat) (Dd : backend.Data) : IProp GF :=
  match w, ms with
  | false, _ => dataDbFirst c g blank ms n Dd
  | true, some (_, _, some (js, hs)) =>
      iprop(∃ x : Nat, ⌜dataWinK jd cd ms n x⌝ ∗
        dbKeepFSX (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs n blank Dd ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ∃ J i0 : Ino, dataView g (.first, J, i0))
  | true, _ => dataDbFirst c g blank ms n Dd

theorem dataDbFirstF_false (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : dataDbFirstF (GF := GF) false c g blank jd cd ms n Dd = dataDbFirst c g blank ms n Dd := rfl

theorem dataDbFirstF_of_false (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : dataDbFirst (GF := GF) c g blank ms n Dd ⊢ dataDbFirstF false c g blank jd cd ms n Dd := .rfl

theorem dataDbFirstF_to_false (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : dataDbFirstF (GF := GF) false c g blank jd cd ms n Dd ⊢ dataDbFirst c g blank ms n Dd := .rfl

/-- (window) **The row's half of the view**, lent and taken back (every arm of `dataDbFirstF` ends in it). -/
theorem dataDbFirstF_view (w : Bool) (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub)
    (n : Nat) (Dd : backend.Data) :
    dataDbFirstF (GF := GF) w c g blank jd cd ms n Dd ⊢ ∃ J i0 : Ino, dataView g (.first, J, i0) ∗
      (dataView g (.first, J, i0) -∗ dataDbFirstF w c g blank jd cd ms n Dd) := by
  rcases w with _ | _ <;> rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;>
    simp only [dataDbFirstF, dataDbFirst]
  all_goals first
    | (iintro ⟨%h1, H2, %J, %i0, Hv⟩
       iexists J, i0; iframe Hv; iintro Hv
       isplitr; · ipureintro; exact h1
       iframe H2; iexists J, i0; iexact Hv)
    | (iintro ⟨%h1, H2, H3, %J, %i0, Hv⟩
       iexists J, i0; iframe Hv; iintro Hv
       isplitr; · ipureintro; exact h1
       iframe H2 H3; iexists J, i0; iexact Hv)
    | (iintro ⟨%x, %h1, H2, H3, %J, %i0, Hv⟩
       iexists J, i0; iframe Hv; iintro Hv
       iexists x
       isplitr; · ipureintro; exact h1
       iframe H2 H3; iexists J, i0; iexact Hv)

/-- (window, the lead's (c): the crash side) **The window's `db` row at a crash keeping `member/snap` at `js`**: the
crash keeps the claims' entries below `n`, `member` at `jm` and `snap` at `js`, so it keeps the `mkdir` (`dataWinK`),
and the row's state names the file the crash finds in `js` (`dbKeepFSX_at`). -/
theorem dataDbFirstF_win_at (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl)
    (js : Ino) (hs : NamesH) (n : Nat) (Dd : backend.Data) (K : Nat → Prop) (i : Ino)
    (hK : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (hmem : cd.val jd K go!"member" = some (.dir jm)) (hsnap : cm.val jm K go!"snap" = some (.dir js))
    (hf : hs.valAfter js K go!"db" = some (.file i)) :
    dataDbFirstF (GF := GF) true c g blank jd cd (some (jm, cm, some (js, hs))) n Dd ⊢
      dbKeepFAt (G := hG.goose_globalGS) (L := hG.goose_localGS) i blank Dd := by
  unfold dataDbFirstF
  iintro ⟨%x, %hp, Hk, -⟩
  have hKx := hp K hK jm cm js hs rfl hmem hsnap
  iapply dbKeepFSX_at (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs n blank Dd K i hKx
    (fun y e E hy hl => hK hs (by simp [dataHs]) y e E hy hl) hf
  iexact Hk

/-- (window) **The `db` row at a crash keeping the claims below `n`, `member` at `jm` and `snap` at `js`**, either flag:
the row's state names the file the crash finds in `js` (`dbKeepFS_at`, `dataDbFirstF_win_at`). -/
theorem dataDbFirstF_atK (w : Bool) (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino)
    (cm : DirCl) (js : Ino) (hs : NamesH) (n : Nat) (Dd : backend.Data) (K : Nat → Prop) (i : Ino)
    (hK : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (hmem : cd.val jd K go!"member" = some (.dir jm)) (hsnap : cm.val jm K go!"snap" = some (.dir js))
    (hf : hs.valAfter js K go!"db" = some (.file i)) :
    dataDbFirstF (GF := GF) w c g blank jd cd (some (jm, cm, some (js, hs))) n Dd ⊢
      dbKeepFAt (G := hG.goose_globalGS) (L := hG.goose_localGS) i blank Dd := by
  rcases w with _ | _
  · simp only [dataDbFirstF, dataDbFirst]
    iintro ⟨-, Hk, -⟩
    iapply dbKeepFS_at (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank Dd K i
      (fun y e E hy hl => hK hs (by simp [dataHs]) y e E hy hl) hf
    iexact Hk
  · exact dataDbFirstF_win_at c g blank jd cd jm cm js hs n Dd K i hK hmem hsnap hf


/-- **A pin** (P4): the one-shot `γp` set, for good, at `x`. -/
def dataPin {A : Type} [Pos.Countable A] (γp : GName) (x : A) : IProp GF := dghostVar γp DFrac.discard (some x)

instance dataPin_persistent {A : Type} [Pos.Countable A] (γp : GName) (x : A) :
    Persistent (dataPin (GF := GF) γp x) := by
  unfold dataPin; infer_instance

/-- A pin not yet set (half: the other half is the handles' registry's). -/
def dataPinNone (A : Type) [Pos.Countable A] (γp : GName) : IProp GF :=
  dghostVar γp (DFrac.own (1 : Qp).half) (none : Option A)

/-- ((a′), H7-d11 2026-12-09) **What the body's crash borrows before the birth** (`first`, `opened`, `moved`: the
fresh store's phases, whose crash leaves the member not born, `born = false`): the generation's unborn mark
(`compWalLife`'s unborn arm's, through the comp crash), which refutes the removal facts (`dataRmG`'s guard: no
`ReleaseSnapDBs` before the birth). (D6, d26b 2026-12-11) And the member invariant's not-born snapshot map
(`compX.unborn`'s second part): the map's authority (the pin unset) or the pin's receipt (set); the crash puts the
authority in the idle's rows (`dataMemberIdle`), the receipt being refuted by an unset pin. -/
def dataUnbornIn (c : DataN) (g : DataG) : DataPh → IProp GF
  | .first | .opened | .moved =>
    iprop(walUnbornG g.γbn ∗ (ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, dataPin g.γps γk))
  | _ => iprop(emp)

/-- ((a′), H7-d11 2026-12-09) **What the body's crash gives back before the birth**: the unborn mark. (D6, d26b
2026-12-11) The snapshot map's authority stays with the store's idle rows (the raw directory's, or alone where no
directory is left), for the next first start (`dataBootF`), no longer to the pin's receipt holder. -/
def dataUnbornOut (_c : DataN) (g : DataG) : DataPh → IProp GF
  | .first | .opened | .moved => iprop(walUnbornG g.γbn)
  | _ => iprop(emp)

/-- (D4, 2026-12-09) **A registry's pin** (persistent): `x` registered at some key of the registry `γ`, so its handle
is in the registry for good (`dataReg_lookup`). One per open: an open registers its own (`dataReg_add`). -/
def dataPinK {A : Type} [Pos.Countable A] (γ : GName) (x : A) : IProp GF := iprop(∃ k : Nat, k ↪[γ]□ x)

instance dataPinK_persistent {A : Type} [Pos.Countable A] (γ : GName) (x : A) :
    Persistent (dataPinK (GF := GF) γ x) := by
  unfold dataPinK; infer_instance

instance dataPinK_timeless {A : Type} [Pos.Countable A] (γ : GName) (x : A) : Timeless (dataPinK (GF := GF) γ x) := by
  unfold dataPinK; infer_instance

/-- (D4) **A registry of handles** (the handles' registry's slots for the per-open handles): every registered `x`
(keys below `n`) has its handle. Only grows. -/
def dataReg {A : Type} [Pos.Countable A] (γ : GName) (H : A → IProp GF) : IProp GF :=
  iprop(∃ (n : Nat) (M : GMap Nat A), ⌜∀ k, n ≤ k → M !! k = none⌝ ∗ ghostMapAuth γ 1 M ∗ [∗map] _k ↦ x ∈ M, H x)

/-- A registered handle, read (the registry kept). -/
theorem dataReg_lookup {A : Type} [Pos.Countable A] (γ : GName) (H : A → IProp GF) [∀ x, Persistent (H x)] (x : A) :
    dataReg γ H ∗ dataPinK γ x ⊢ dataReg γ H ∗ H x := by
  unfold dataReg dataPinK
  iintro ⟨⟨%n, %M, %hn, Ha, #Hm⟩, ⟨%k, #Hk⟩⟩
  icombine Ha Hk gives %hl
  ihave #Hx := (BigSepM.bigSepM_lookup (Φ := fun (_ : Nat) (v : A) => H v) hl) $$ Hm
  iframe Hx
  iexists n, M
  iframe Ha Hm
  ipureintro; exact hn

/-- A handle registered (its pin made). -/
theorem dataReg_add {A : Type} [Pos.Countable A] (γ : GName) (H : A → IProp GF) (x : A) :
    ⊢ dataReg γ H ∗ H x ==∗ dataReg γ H ∗ dataPinK γ x := by
  unfold dataReg dataPinK
  iintro ⟨⟨%n, %M, %hn, Ha, Hm⟩, Hx⟩
  imod ghost_map_insert_persist n x (hn n (Nat.le_refl n)) $$ Ha with ⟨Ha, #Hk⟩
  imodintro
  isplitl [Ha Hm Hx]
  · iexists n + 1, <[n := x]> M
    iframe Ha
    isplitr
    · ipureintro
      intro k hk
      rw [GMap.lookup_insert_ne _ _ (by omega)]
      exact hn k (by omega)
    iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (v : A) => H v) (hn n (Nat.le_refl n))).2
    iframe Hx Hm
  · iexists n; iexact Hk

/-- An empty registry. -/
theorem dataReg_alloc {A : Type} [Pos.Countable A] (H : A → IProp GF) : ⊢ |==> ∃ γ, dataReg (GF := GF) γ H := by
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := A) with ⟨%γ, Ha⟩
  imodintro
  iexists γ
  unfold dataReg
  iexists 0, ∅
  iframe Ha
  isplitr
  · ipureintro; intro k _; rfl
  iapply BigSepM.bigSepM_empty.2; iempintro

/-- **The first start's opened `db`** (`dbOpenF`'s content, without (O4) and `γc`), the body's part: the name `db`
pending at the record's inode `i0` against the snapshot directory's claim, the record's pin at `(i0, D, γo)` with its
crashed side's token `γo` (the record itself is a handle, `dataHB`; D4: the token per open), two later credits for
the record's crash law, and the one-shot shot at `i0`. -/
def dataDbOpened (c : DataN) (g : DataG) (ms : DataSub) (n : Nat) (i0 : Ino) (D : backend.Data) : IProp GF :=
  match ms with
  | some (_, _, some (js, hs)) =>
      iprop(⌜(∃ c, theFs GF = some c) ∧ ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) →
          pendNamed i0 (hs.valAfter js K go!"db")⌝ ∗
        ∃ γo : GName, dataPinK g.γpr (i0, D, γo, g.o) ∗ token γo ∗ £ 1 ∗ £ 1 ∗ dghostVar g.γk DFrac.discard (some i0) ∗
          ∃ J : Ino, dataView g (.opened, J, i0))
  | _ => iprop(False)

/-- **The backend's keep, open**, the body's part: the commit invariant's pin at its token's name `γt` and the file
`i0` (the invariant itself is a handle), the token, a later credit for the crash handler. -/
def dataBkOpen (g : DataG) (o : DataO) (i0 : Ino) : IProp GF :=
  iprop(∃ γt : GName, dataPinK g.γpk (γt, i0, o) ∗ token γt ∗ £ 1)

/-- (D5) **A restart's crash-mode open in flight**, the body's part: the open's record pinned at `(i0, D, γo)` (a
handle, registered by the open at its commit point), its token, two later credits for the record's crash law
(`bkOpenRow`'s). -/
def dataBkROpen (g : DataG) (o : DataO) (i0 : Ino) (γo : GName) : IProp GF :=
  iprop(∃ D : backend.Data, dataPinK g.γpr (i0, D, γo, o) ∗ token γo ∗ £ 1 ∗ £ 1)

/-- (#92 D28 (1) C5) **The generation's payload is keyed** (`DataG.γuk` shot): persistent; the restart's first open's
witness, carried to the recovery's second open (`dataROpenW`, `dataQrJ`). -/
def dataUkShot (g : DataG) : IProp GF := dghostVar g.γuk DFrac.discard true

instance dataUkShot_persistent (g : DataG) : Persistent (dataUkShot (GF := GF) g) := by
  unfold dataUkShot; infer_instance

instance dataUkShot_timeless (g : DataG) : Timeless (dataUkShot (GF := GF) g) := by
  unfold dataUkShot; infer_instance

/-- (#92 D28 (1) C6 (b2), E #92 7614541191) **The first start's payload with the generation's mark**
(`dataFirstLife`'s): keyed (`γuk` shot) at no backend (the owner's side) or at the backend's data, or unkeyed (`γuk`
unshot) as the crash leftover `dataKBLeft`. The first start's re-key, in `wal.Exist`'s false branch (`hNoWal`'s update,
`DataCl.KBrekey0`), moves the unkeyed arm to the keyed one and shoots the mark; the producers of `dataFirstLife`
(`dataBootF`, the removal and its abort, `wal.Discard`'s update) keep the mark unshot with the unkeyed arm. Weaker
than nothing a consumer needs: `dataKBLeftU_left` (`KBc_0`). -/
def dataKBLeftU (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop((dataUkShot g ∗ ((⌜d.db.getD ∅ = ∅⌝ ∗ cl.KBown) ∨ ∃ D, ⌜d.db = some D⌝ ∗ cl.KBc D D)) ∨
    (dghostVar g.γuk (DFrac.own 1) false ∗ dataKBLeft cl d))

instance dataKBLeftU_timeless (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    Timeless (dataKBLeftU (GF := GF) cl g d) := by
  haveI := cl.hKOt
  haveI := fun D => cl.hKBt D D
  unfold dataKBLeftU; infer_instance

/-- (C6) **What a consumer of the first start's payload reads**: the crash leftover (`KBc_0`). -/
theorem dataKBLeftU_left (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataKBLeftU (GF := GF) cl g d ⊢ dataKBLeft cl d := by
  unfold dataKBLeftU
  iintro (⟨-, (⟨%h, Ho⟩ | ⟨%D, %hD, HK⟩)⟩ | ⟨-, HL⟩)
  · iapply dataKBLeft_gone cl h $$ Ho
  · iapply dataKBLeft_some cl hD $$ HK
  · iexact HL

/-- (C6) **The unkeyed arm** (the producers': the mark unshot with the leftover). -/
theorem dataKBLeftU_un (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dghostVar g.γuk (DFrac.own 1) false ∗ dataKBLeft cl d ⊢ dataKBLeftU (GF := GF) cl g d := by
  unfold dataKBLeftU
  iintro H; iright; iexact H

/-- (C6) **The payload at the same backend, or dropped** (`dataKBLeft_out` in either arm; the keyed payload drops to the
owner's side, `DataCl.KBdrop`). -/
theorem dataKBLeftU_out (cl : DataCl GF) (g : DataG) {d d' : DataAbs} (h : d'.db = d.db ∨ d'.db.getD ∅ = ∅) :
    dataKBLeftU (GF := GF) cl g d ⊢ dataKBLeftU cl g d' := by
  unfold dataKBLeftU
  iintro (⟨#Hs, HK⟩ | ⟨Hu, HL⟩)
  · ileft
    iframe Hs
    rcases h with h | h
    · rw [h]; iexact HK
    · ileft
      isplitr; · ipureintro; exact h
      icases HK with (⟨-, Ho⟩ | ⟨%D, -, HK⟩)
      · iexact Ho
      · iapply cl.KBdrop D D $$ HK
  · iright
    iframe Hu
    iapply dataKBLeft_out cl h $$ HL

/-- (C6) **The owner's side borrowed at no backend** (`dataFirstLife_own`'s): an update on `cl.KBown` runs in either arm. -/
theorem dataKBLeftU_own (cl : DataCl GF) (g : DataG) (d : DataAbs) (Q : IProp GF) (hdb : d.db = none) :
    dataKBLeftU (GF := GF) cl g d ∗ (cl.KBown -∗ |==> (Q ∗ cl.KBown)) ⊢ |==> (dataKBLeftU cl g d ∗ Q) := by
  unfold dataKBLeftU dataKBLeft
  iintro ⟨(⟨#Hs, (⟨%h0, Ho⟩ | ⟨%D, %hD, -⟩)⟩ | ⟨Hm, (⟨%h0, Ho⟩ | ⟨%D, %hD, -⟩)⟩), Hu⟩
  · imod Hu $$ Ho with ⟨HQ, Ho⟩
    imodintro
    iframe HQ
    ileft
    iframe Hs
    ileft; iframe Ho; ipureintro; exact h0
  · iexfalso; ipureintro; rw [hdb] at hD; cases hD
  · imod Hu $$ Ho with ⟨HQ, Ho⟩
    imodintro
    iframe HQ
    iright
    iframe Hm
    ileft; iframe Ho; ipureintro; exact h0
  · iexfalso; ipureintro; rw [hdb] at hD; cases hD

/-- (#92 D28 (1) C5) **The unkeyed payload** (a restart's boot's, `dataBoot_born`): `γdb` whole at `(D, D)`, the
carried payload `KBc0` and its tie, and the unshot mark. -/
def dataKBun (o : DataO) (g : DataG) (cl : DataCl GF) (D : backend.Data) : IProp GF :=
  iprop(ghostVar o.γdb 1 (D, D) ∗ cl.KBc0 D D ∗ dataKBTie o cl D D ∗ dghostVar g.γuk (DFrac.own 1) false)

instance dataKBun_timeless (o : DataO) (g : DataG) (cl : DataCl GF) (D : backend.Data) :
    Timeless (dataKBun (GF := GF) o g cl D) := by
  haveI := cl.hKBc0t D D
  unfold dataKBun; infer_instance

/-- **The backend's keep, closed** (`KeepBc`'s content): the durable file `Close` left, settled (`fileHoldsMDurS`:
what a crash leaves, `fileHoldsMDurS_crash`, and what the crash-mode `Open` takes; D3, 2026-12-09, was
`fileHoldsMDur`), at the payload's pair `(Dn, Dn)`. -/
def dataBkClosed (g : DataG) (o : DataO) (cl : DataCl GF) (i0 : Ino) (Dn : backend.Data) : IProp GF :=
  iprop(fileHoldsMDurS i0 Dn ∗ ((dataKB o cl Dn Dn ∗ dataUkShot g) ∨ dataKBun o g cl Dn))

/-- (#92 D28 (1) C5) **The closed payload keyed** (the restart's first open's re-key): the keyed payload with the
shot, or the unkeyed one re-keyed by code's one-shot `dataRekeyAt` (the shot refutes it once spent), give the keyed
payload and the shot. -/
theorem dataBkClosed_key (g : DataG) (o : DataO) (cl : DataCl GF) (E : CoPset) (Dn : backend.Data) :
    ((dataKB o cl Dn Dn ∗ dataUkShot g) ∨ dataKBun o g cl Dn) ∗ (dataRekeyAt cl E Dn ∨ dataUkShot g) ⊢
      |={E}=> dataKB (GF := GF) o cl Dn Dn ∗ dataUkShot g := by
  iintro ⟨(⟨HK, #Hs⟩ | Hun), Hr⟩
  · imodintro; iframe HK Hs
  unfold dataKBun
  icases Hun with ⟨Hdb, H0, HT, Hu⟩
  icases Hr with (Hr | #Hs)
  rotate_left
  · iexfalso
    unfold dataUkShot
    ihave %Hv := dghostVar_valid_2 g.γuk false (DFrac.own 1) true DFrac.discard $$ Hu Hs
    exfalso; exact absurd Hv.2 (by decide)
  unfold dataRekeyAt
  imod Hr $$ H0 with HK
  imod dghostVar_update true g.γuk false $$ Hu with Hu
  imod dghostVar_persist g.γuk 1 true $$ Hu with #Hs
  imodintro
  unfold dataKB dataUkShot
  iframe Hdb Hs
  iright
  iframe HK HT

/-- **The snapshot directory's pin in the body**: before the snapshot directory exists, the pin unset, and no authority on
the directory's saved indices `c.γd` (item (5), H7-d11 2026-12-09: raft's snapshot map `C.γ.snapLoc id`, whose one
authority the member invariant's not-born arm `compX.unborn` keeps; it leaves that arm when the directory's invariant
is allocated, which `dataSnapsB … true` pins: see SCAFFOLD, "item (5)"); from its `Mkdir` on (route (A): at a first
start too), the invariant's pin at its token's name and the token. (D26 (b) D4, #92 7609291060, 2026-12-11) The images'
registry `γs` and the abstract images are deleted: a take records the image it read in the take token (`DataTk`). -/
def dataSnapsB (c : DataN) (g : DataG) (made : Bool) : IProp GF :=
  if made then iprop(∃ γk : GName, dataPin g.γps γk ∗ token γk)
  else dataPinNone GName g.γps

/-- Whether the first start has made `member/snap`. -/
def DataSub.snapMade : DataSub → Bool
  | some (_, _, some _) => true
  | _ => false

/-! ### The window (route (A), #92 7608694065; the spine state, #92 7608633444)

`member/snap` made (the lent `mkdir`'s commit in `bootstrapSnapshot`, or a crash that left it), its invariant not yet
allocated: the body holds half of the snapshot directory's whole claim `(js, .except [])` (code the other half, the
lender's `mkHalf`), the images' map unset (`dataSnapsB … false`) and the pin unset, so a crash in the window gives the
snapshot map back through `dataUnbornOut` (the body's unset half refutes every receipt). `bootstrapSnapshot`'s return
(`hSS`) joins the halves, carves the invariant's names out, takes the map (`compX_takeSnapMapG`), allocates the
invariant and leaves the window (`w := false`, `dataSnapsB … true`). -/

/-- (window) **The snapshot directory's names as every crash keeping the committed entries finds them**: once a crash
keeps `member/snap` at `js`, it names only `.touch` (nothing or a file) and `db` (`dataLeftP`'s `js` shape, which route
(A)'s `dataLeftPA` leaves to the invariant; at a crash keeping `member` too, the mkdir lender's `dataWinH_mkdirS`): what the window's crash needs to rebuild the snapshot directory raw
(`snapCrash.snapDirRawNA`). -/
def dataWinH (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
    ∀ jm cm js hs, ms = some (jm, cm, some (js, hs)) → cd.val jd K go!"member" = some (.dir jm) →
      cm.val jm K go!"snap" = some (.dir js) →
      (∀ b, (hs.valAfter js K b).isSome → b ∈ [go!".touch", go!"db"]) ∧ touchP (hs.valAfter js K)

/-- (window) **The body's half of the claims below `jd`**: outside the window, route (A)'s (`dataSubRowA`, `js`'s
claim on `db` only); in it (`w`), the snapshot directory made and half of its whole claim (`dataSubClaims`). -/
def dataSubRowF (w : Bool) (ms : DataSub) : IProp GF :=
  if w then iprop(⌜DataSub.snapMade ms = true⌝ ∗ dataSubClaims (1 : Qp).half ms)
  else dataSubRowA false (1 : Qp).half (1 : Qp).half ms

/-- (window) **`dataDirs` at `first`, with the window** (`dataDirs c g false` when `w = false`, `dataDirsF_false`):
in the window, the body's half of `js`'s whole claim and its crash shape (`dataWinH`). -/
def dataDirsF (c : DataN) (g : DataG) (w blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : IProp GF :=
  iprop(⌜(c.dd, jd) ∈ c.R ∧ c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧ dataLeftHA jd cd ms n blank ∧
      (w = true → dataWinH jd cd ms n)⌝ ∗
    cd.own jd (1 : Qp).half ∗ dataSubRowF w ms ∗ osCommitLb n ∗ ghostVar g.γdr (1 : Qp).half (jd, cd, ms, Dd) ∗
    ⌜dataMsTie jd cd ms⌝)

theorem dataDirsF_false (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) :
    dataDirsF (GF := GF) c g false blank jd cd ms n Dd ⊣⊢ dataDirs c g false blank jd cd ms n Dd := by
  unfold dataDirsF dataDirs dataSubRowF
  simp only [Bool.false_eq_true, ↓reduceIte, false_implies, and_true]
  exact .rfl

/-- (window) A claim set `dataSubRowF w` at a member directory, its `jm` claims lent and taken back changed. -/
theorem dataSubRowF_take (w : Bool) (jm : Ino) (cm : DirCl) (ss : Option (Ino × NamesH)) :
    dataSubRowF (GF := GF) w (some (jm, cm, ss)) ⊢
      cm.own jm (1 : Qp).half ∗ ∀ cm' : DirCl, cm'.own jm (1 : Qp).half -∗ dataSubRowF w (some (jm, cm', ss)) := by
  cases w
  · rcases ss with _ | ⟨js, hs⟩
    · simp only [dataSubRowF, dataSubRowA, Bool.false_eq_true, ↓reduceIte]
      iintro H; iframe H; iintro %cm' H'; iexact H'
    · simp only [dataSubRowF, dataSubRowA, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨H, Hr⟩; iframe H; iintro %cm' H'; iframe H' Hr
  · rcases ss with _ | ⟨js, hs⟩
    · simp only [dataSubRowF, dataSubClaims, ↓reduceIte, DataSub.snapMade]
      iintro ⟨%h, -⟩; exact absurd h (by simp)
    · simp only [dataSubRowF, dataSubClaims, ↓reduceIte, DataSub.snapMade]
      iintro ⟨%h, H, Hr⟩; iframe H; iintro %cm' H'; iframe H' Hr

/-- (window, hss3 2026-12-11, the lead's OK) **A quarter of the unset pin**: in the window the body holds one (its
unset half split at the `mkdir` of `member/snap`), code's probe token on `js` the other, which refutes a made row out
of the window (its pin set, `dataSnapsB true`): the probe lender's case `w = false` (`dataPinQ_pinned`). -/
def dataPinQ (γp : GName) : IProp GF := dghostVar γp (DFrac.own ((1 : Qp).half).half) (none : Option GName)

/-- (window) **The images' row at the window flag**: `dataSnapsB` outside the window; in it, at the unset pin's
quarter (`dataPinQ`), the other quarter in code's probe token. -/
def dataSnapsW (c : DataN) (g : DataG) (w made : Bool) : IProp GF :=
  if w then dataPinQ g.γps else dataSnapsB c g made

theorem dataPinQ_pinned (g : DataG) (γk : GName) :
    dataPin (GF := GF) g.γps γk ∗ dataPinQ g.γps ⊢ False := by
  unfold dataPin dataPinQ
  iintro ⟨Hp, Hn⟩
  icases dghostVar_agree g.γps _ _ _ _ $$ Hp Hn with %he
  cases he

/-- Two quarters of the unset pin are the unset half. -/
theorem dataPinQ_join (γp : GName) : dataPinQ (GF := GF) γp ∗ dataPinQ γp ⊢ dataPinNone GName γp := by
  unfold dataPinQ dataPinNone
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  rw [← Qp.half_add_half ((1 : Qp).half)]
  iexact H

theorem dataSnapsW_false (c : DataN) (g : DataG) (m : Bool) :
    dataSnapsW (GF := GF) c g false m ⊣⊢ dataSnapsB c g m := by
  unfold dataSnapsW; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

/-- (window) **A set pin refutes the window**: the images' row at an unset pin (`dataSnapsB … false`) holds the
pin's unset half, which a set pin `dataPin` (persistent, code's from `bootstrapSnapshot`'s return on) refutes. -/
theorem dataSnapsB_pinned (c : DataN) (g : DataG) (γk : GName) (m : Bool) :
    dataPin (GF := GF) g.γps γk ∗ dataSnapsB c g m ⊢ ⌜m = true⌝ ∗ dataSnapsB c g m := by
  cases m
  · simp only [dataSnapsB, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hp, Hn⟩
    unfold dataPin dataPinNone
    icases dghostVar_agree g.γps _ _ _ _ $$ Hp Hn with %he
    cases he
  · iintro ⟨-, H⟩; iframe H; ipureintro; rfl

/-- (window) **A set pin refutes the window** (`dataSnapsW`'s form, in the shape the closings read). -/
theorem dataSnapsW_pinned (c : DataN) (g : DataG) (γk : GName) (w m : Bool) :
    dataPin (GF := GF) g.γps γk ∗ dataSnapsW c g w m ⊢ ⌜(m && !w) = true⌝ ∗ dataSnapsB c g (m && !w) := by
  cases w
  · simp only [dataSnapsW, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
    exact dataSnapsB_pinned c g γk m
  · simp only [dataSnapsW, ↓reduceIte]
    iintro ⟨Hp, Hq⟩
    iexfalso; iapply dataPinQ_pinned g γk; iframe Hp Hq

/-- (window) Back to the arm's form out of the window (the closings after `dataSnapsW_pinned`). -/
theorem dataSnapsW_of_B (c : DataN) (g : DataG) (m : Bool) :
    dataSnapsB (GF := GF) c g (m && !false) ⊢ dataSnapsW c g false m := by
  cases m <;> exact (dataSnapsW_false c g _).2

/-- (window) Out of the window at a made row: `snapMade ms && !w = true`. -/
theorem dataWin_false {ms : DataSub} {w : Bool} (h : (DataSub.snapMade ms && !w) = true) : w = false := by
  cases w <;> simp_all

/-- (window) No window before `member/snap` is made. -/
theorem dataSubRowF_notMade (w : Bool) (ms : DataSub) (h : DataSub.snapMade ms = false) :
    dataSubRowF (GF := GF) w ms ⊢ ⌜w = false⌝ ∗ dataSubRowF w ms := by
  cases w
  · iintro H; iframe H; ipureintro; rfl
  · simp only [dataSubRowF, ↓reduceIte]
    iintro ⟨%h', -⟩; rw [h] at h'; cases h'

/-- **The backend in a run**: open (`dataBkOpen`) or closed at rest (`dataBkClosed`). -/
def dataBkRun (c : DataN) (cl : DataCl GF) (g : DataG) (o : Bool) (n : DataO) (i0 : Ino) (Dl Dc : backend.Data) : IProp GF :=
  if o then dataBkOpen g n i0 else iprop(⌜Dc = Dl ∧ n = g.o⌝ ∗ dataBkClosed g n cl i0 Dl)

/-! ### The handles (P4) -/

/-- **A received image's certificate**: the client's `cl.imgC` alone (D26 (b) D6, #92 7609291060, E 7610259402 and
7610843631, 2026-12-11: P21's directory at `cl.imgC`; until then guarded by the generation's birth mark, which refuted
every image before the birth, H7-d11 (a′) 2026-12-09). A peer's snapshot is saved before the birth (`tr.Start`,
`server.go:426`, precedes the first WAL `Save`, `raft.go:276`; rafthttp's handler saves at `api/rafthttp/http.go:279`),
so a not-born crash keeps the directory whole with its certified files and the snapshot map's authority
(`dataMemberIdle`'s snap arm); the directory is never lost once the pin is set (`dataMkDur`). -/
def dataImgG (c : DataN) (cl : DataCl GF) (g : DataG) (i : w64) (D : backend.Data) : IProp GF :=
  iprop(cl.imgC i D)

/-- ((a′)) The removal fact, guarded by the birth mark (a born client supplies it: `walBornG` is persistent). (M′'s lend,
H7-lend 2026-12-09, ledger "the lend body") Or the generation's take mark at `i`: the revival's take leaves `i` in the
snapshot directory's `E ∖ M` lent, not removed, so the counter is not raised (the floor's lend record keeps the file).
(liveinst T1, D-T1.4′, 2026-12-10) Or a live take's mark at `i` (`dataLMark`): the live take leaves `i` in the
snapshot directory's `E ∖ M`, its file lent to the live install; the floor's registry has it in flight or the counter
past it. -/
def dataRmG (c : DataN) (g : DataG) (i : w64) : IProp GF :=
  iprop(walBornG g.γbn ∗
    (monoNatLbOwn c.γrm (uint.nat i + 1) ∨ (∃ (Js : Ino) (D : backend.Data), dataTakeMark g i Js D) ∨ dataLMark g i))

/-- The snapshot directory's invariant at the token `γk` (`snapDirKeep`'s invariant, its token in the body), its images
and removal facts guarded by the generation's birth mark ((a′)). -/
def snapHandle (c : DataN) (cl : DataCl GF) (g : DataG) (γk : GName) : IProp GF :=
  iprop(∃ γl γh : GName,
    inv snapDirN (snapDirInvK (config.snapDirOf c.dd) c.γd γk γl γh (dataImgG c cl g) (dataRmG c g)))

instance snapHandle_persistent (c : DataN) (cl : DataCl GF) (g : DataG) (γk : GName) :
    Persistent (snapHandle (GF := GF) c cl g γk) := by
  unfold snapHandle; infer_instance

/-- The crash-mode open's record at `(i0, D)`, its token `γo` (`bkRecTok`'s record; `x = (i0, D, γo)`), its payload the store's `dataKB g cl` (D10, 2026-12-09:
the torn open's frozen payload, H7-dataB's `dataKBT`, deleted). -/
def recHandle (c : DataN) (cl : DataCl GF) (g : DataG) (x : Ino × backend.Data × GName × DataO) : IProp GF :=
  iprop(∃ (KB : backend.Data → backend.Data → IProp GF) (IC : backend.Data → backend.Data → IProp GF)
      (Out : backend.Data → IProp GF) (gic gout : GName) (P : BParams) (W Pk : BNames → IProp GF),
      ⌜KB = dataKB x.2.2.2 cl⌝ ∗ bkRecAt x.1 x.2.1 KB IC Out gic gout x.2.2.1 P W Pk)

instance recHandle_persistent (c : DataN) (cl : DataCl GF) (g : DataG) (x : Ino × backend.Data × GName × DataO) :
    Persistent (recHandle (GF := GF) c cl g x) := by
  unfold recHandle; infer_instance

/-- The backend's commit invariant at `(γt, i0)` (`KeepB`'s `cmtInvKc`). -/
def bkHandle (c : DataN) (cl : DataCl GF) (g : DataG) (x : GName × Ino × DataO) : IProp GF :=
  iprop(∃ (γb : BNames) (P : BParams) (W Pk : IProp GF) (IC : backend.Data → backend.Data → IProp GF)
      (Out : backend.Data → IProp GF) (gic gout : GName), cmtInvKc γb P W Pk x.2.1 (dataKB x.2.2 cl) IC Out gic gout x.1)

instance bkHandle_persistent (c : DataN) (cl : DataCl GF) (g : DataG) (x : GName × Ino × DataO) :
    Persistent (bkHandle (GF := GF) c cl g x) := by
  unfold bkHandle; infer_instance

/-- **A pinned handle's registry slot**: the pin unset (its other half in the body), or set at `x` with the handle at
`x` (persistent once set). -/
def pinSlot {A : Type} [Pos.Countable A] (γp : GName) (H : A → IProp GF) : IProp GF :=
  iprop(dataPinNone A γp ∨ ∃ x : A, dataPin γp x ∗ H x)

/-- **The handles' registry** (P4): the snapshot directory's pinned handle, and (D4) the registries of the crash-mode
opens' records and of the backends' commit invariants, a pin per open. Opened only to read or add a handle (a later
credit), never inside an `osAUnc`-shaped update. -/
def dataHB (c : DataN) (cl : DataCl GF) (g : DataG) : IProp GF :=
  iprop(pinSlot g.γps (snapHandle c cl g) ∗ dataReg g.γpr (recHandle c cl g) ∗ dataReg g.γpk (bkHandle c cl g))

/-- The handles' namespace. -/
def dataHN : Namespace := nroot.@"robustDataH"

/-- **The component's persistent handle** (P4): the file system's shared invariant and the handles' registry. -/
def dataH (c : DataN) (cl : DataCl GF) (g : DataG) : IProp GF :=
  iprop(osSharedInv c.R ∗ inv dataHN (dataHB c cl g))

instance dataH_persistent (c : DataN) (cl : DataCl GF) (g : DataG) : Persistent (dataH (GF := GF) c cl g) := by
  unfold dataH; infer_instance

/-! ## The body (timeless) -/

/-- (W1, H7-d11 2026-12-09) **`first`'s lifecycle tie and payload**: at rest (or `init`'s write pending), the tie and
the payload at `d`; in `removeBackendDurably`'s window (its unlink to its return: `dataWinTie`), both at the state
before the unlink, with the half of the generation's not-written mark the WAL store lent (`compPendK`'s `walPendLent`),
which refutes the first `Save` while the window is open. (#92 D28 (1) C6 (b2), E #92 7614541191) The payload with the
generation's mark, `dataKBLeftU` (keyed once the first start's re-key has run). -/
def dataFirstLife (cl : DataCl GF) (g : DataG) (d : DataAbs) (b : DbFresh) : IProp GF :=
  iprop((⌜freshTie cl.C d b⌝ ∗ dataKBLeftU cl g d ∗ token g.γwt) ∨
    (∃ D, ⌜dataWinTie cl.C d b D⌝ ∗ dataKBLeftU cl g { d with db := some D, pend := none } ∗ walNoPendH g.γpn))

instance dataFirstLife_timeless (cl : DataCl GF) (g : DataG) (d : DataAbs) (b : DbFresh) :
    Timeless (dataFirstLife (GF := GF) cl g d b) := by
  haveI := fun d => dataKBLeftU_timeless (GF := GF) cl g d
  unfold dataFirstLife walNoPendH; infer_instance

/-- (W1, H7-d11 2026-12-09) **The removal's unlink opens the window** (ghost side of `removeBackendDurably`'s AU at
the unlink): at rest with a backend `D`, the lifecycle tie and payload at `d` become the window's at
`{d with db := none, pend := some D}` (a crash may still find the file at `D`), with the half of the generation's
not-written mark the WAL store lends (`compPendK`'s second half, its arm moved to `walPendLent`). -/
theorem dataFirstLife_lend (cl : DataCl GF) (g : DataG) (d : DataAbs) (b : DbFresh) (D : backend.Data)
    (hdb : d.db = some D) (hp : d.pend = none) :
    dataFirstLife cl g d b ∗ walNoPendH g.γpn ⊢
      dataFirstLife cl g { d with db := none, pend := some D } b ∗ token g.γwt := by
  unfold dataFirstLife
  iintro ⟨(⟨%hf, HKL, Ht⟩ | ⟨%D', %hw, -, Hh'⟩), Hh⟩
  · have hd : ({ { d with db := none, pend := some D } with db := some D, pend := none } : DataAbs) = d := by
      cases d; simp_all
    isplitr [Ht]
    · iright
      iexists D
      isplitr
      · ipureintro; exact ⟨rfl, rfl, by rw [hd]; exact hf⟩
      rw [hd]; iframe HKL Hh
    · iexact Ht
  · exfalso; rw [hw.1] at hdb; cases hdb

/-- (W1, H7-d11 2026-12-09) **The removal's return closes the window** (`removeBackendDurably`'s commit: the unlink
durable): with both lifecycle halves (the member's from `memberInvR`) at the window's stage `b` and the WAL phase `k`
not pending (the lent half refutes `.pending`, `walPendG_noPendH`), the lifecycle moves to `absent` (`phaseOk C k
.absent` at `.none` and `.unsaved`), the abstract state to no `db` and nothing pending, the payload is dropped
(`dataKBLeft`'s `∅` arm), and the lent half goes back to the WAL store. -/
theorem dataFirstLife_close (cl : DataCl GF) (g : DataG) (γf : GName) (d : DataAbs) (b : DbFresh) (D : backend.Data)
    (hw : dataWinTie cl.C d b D) :
    dataFirstLife cl g d b ∗ dataFresh γf (1 : Qp).half b ∗ dataFresh γf (1 : Qp).half b ∗ token g.γwt ==∗
      dataFirstLife cl g { d with pend := none } .absent ∗ dataFresh γf (1 : Qp).half .absent ∗
        dataFresh γf (1 : Qp).half .absent ∗ walNoPendH g.γpn := by
  unfold dataFirstLife
  iintro ⟨(⟨%hf, -⟩ | ⟨%D', %hw', HKL, Hh⟩), Hf1, Hf2, Ht⟩
  · exfalso
    obtain ⟨h1, h2, -⟩ := hw
    cases b with
    | absent => rw [hf.2] at h2; cases h2
    | stage _ => have := hf.1; rw [h1] at this; cases this
  · unfold dataFresh
    imod dghostVar_update_halves (some DbFresh.absent : Option DbFresh) γf _ _ $$ Hf1 Hf2 with ⟨Hf1, Hf2⟩
    imodintro
    iframe Hf1 Hf2 Hh
    ileft
    isplitr
    · ipureintro; exact ⟨hw'.1, rfl⟩
    isplitr [Ht]
    · iapply dataKBLeftU_out cl g (.inr (by simp [hw'.1])) $$ HKL
    · iexact Ht

/-- (W1) At a not-pending phase the window's stage moves to `absent`: `phaseOk` holds there. -/
theorem phaseOk_absent_notPend (C : CoupleCtx) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) :
    phaseOk C k .absent := by
  cases k with
  | none => trivial
  | unsaved _ => trivial
  | pending md => exact absurd rfl (hk md)

end rows2

/-! The index floor, the removal counter and the take mark: ghost state only, over `AllG` (no `HeapGS`), so that a
crash's carry (at the next generation's context) and the body's (at this one's) name the same resources. -/
section floorG
variable {GF : BundledGFunctors} [AllG GF]

/-- **The index floor's authority with the removal counter's** (MR11 item 5, (i) + F1, H7-restcrash 2026-12-09, ledger
"the snapshot-removal counter `γrm`"): the floor `x`'s authority and the removal counter's at some `n ≤ x + 1`, so that
every bound on the floor (`x ≤ cl.idx D`) bounds the counter by `cl.idx D + 1`. Interim: nothing raises the counter
yet (the raise, at the durable rename, is open). -/
def dataFloorA (c : DataN) (x : Nat) : IProp GF :=
  iprop(monoNatAuthOwn c.γix 1 x ∗ ∃ n : Nat, monoNatAuthOwn c.γrm 1 n ∗ ⌜n ≤ x + 1⌝)

instance dataFloorA_timeless (c : DataN) (x : Nat) : Timeless (dataFloorA (GF := GF) c x) := by
  unfold dataFloorA; infer_instance

/-- The floor's lower bound, the authority kept. -/
theorem dataFloorA_lb (c : DataN) (x : Nat) : dataFloorA c x ⊢ dataFloorA c x ∗ monoNatLbOwn c.γix x := by
  unfold dataFloorA
  iintro ⟨Hx, Hr⟩
  ihave #Hlb := monoNatLbOwn_get c.γix 1 x $$ Hx
  iframe Hx Hr Hlb

/-- (liveinst T1, D-T1.4′, 2026-12-10) **The live-take registry at the removal counter `n`, the live take `lo` in
flight**: the authority of `g.γlt` at `T`; every mark in `T` is `lo`'s or has the counter past it (so a crash maps
every live mark but the in-flight one to `monoNatLbOwn c.γrm (i + 1)`, `dataRmW_*`). -/
def dataLiveReg (g : DataG) (n : Nat) (lo : Option w64) : IProp GF :=
  iprop(∃ T : GMap w64 Unit, ghostMapAuth g.γlt 1 T ∗ ⌜∀ i, T !! i ≠ none → lo = some i ∨ uint.nat i + 1 ≤ n⌝)

instance dataLiveReg_timeless (g : DataG) (n : Nat) (lo : Option w64) : Timeless (dataLiveReg (GF := GF) g n lo) := by
  unfold dataLiveReg; infer_instance

/-- The empty registry (a boot's allocation). -/
theorem dataLiveReg_empty (g : DataG) (n : Nat) (lo : Option w64) :
    ghostMapAuth (GF := GF) g.γlt 1 (∅ : GMap w64 Unit) ⊢ dataLiveReg g n lo := by
  unfold dataLiveReg
  iintro H
  iexists (∅ : GMap w64 Unit)
  isplitl [H]; · iexact H
  ipureintro
  intro i hi
  exact absurd (GMap.lookup_empty i) hi

/-- The registry at a higher counter. -/
theorem dataLiveReg_mono (g : DataG) (n n' : Nat) (lo : Option w64) (h : n ≤ n') :
    dataLiveReg (GF := GF) g n lo ⊢ dataLiveReg g n' lo := by
  unfold dataLiveReg
  iintro ⟨%T, H, %hT⟩
  iexists T
  isplitl [H]; · iexact H
  ipureintro
  intro i hi
  rcases hT i hi with h1 | h1
  · exact .inl h1
  · exact .inr (by omega)

/-- A mark's place in the registry (the registry kept: `icombine … gives`, as `dataReg_lookup`). -/
theorem dataLiveReg_mark (g : DataG) (n : Nat) (lo : Option w64) (i : w64) :
    dataLiveReg (GF := GF) g n lo ∗ dataLMark g i ⊢ dataLiveReg g n lo ∗ ⌜lo = some i ∨ uint.nat i + 1 ≤ n⌝ := by
  unfold dataLiveReg dataLMark
  iintro ⟨⟨%T, H, %hT⟩, #Hm⟩
  icombine H Hm gives %hl
  isplitl [H]
  · iexists T
    isplitl [H]; · iexact H
    ipureintro; exact hT
  ipureintro
  exact hT i (by rw [hl]; exact Option.some_ne_none _)

/-- The live take's mark minted (`ghost_map_insert_persist`: `j` is not yet in `T`, or `j + 1 ≤ n ≤ uint.nat j`). -/
theorem dataLiveReg_insert (g : DataG) (n : Nat) (j : w64) (hj : n ≤ uint.nat j) :
    dataLiveReg (GF := GF) g n none ==∗ dataLiveReg g n (some j) ∗ dataLMark g j := by
  unfold dataLiveReg dataLMark
  iintro ⟨%T, H, %hT⟩
  have hfresh : T !! j = none := by
    cases h : T !! j with
    | none => rfl
    | some u =>
      rcases hT j (by rw [h]; exact Option.some_ne_none _) with h1 | h1
      · cases h1
      · omega
  imod ghost_map_insert_persist j () hfresh $$ H with ⟨H, #Hm⟩
  imodintro
  isplitl [H]
  · iexists T.insert j ()
    isplitl [H]; · iexact H
    ipureintro
    intro i hi
    by_cases e : j = i
    · exact .inl (by rw [e])
    · right
      have hi' : T !! i ≠ none := by
        rw [GMap.lookup_insert_ne T () e] at hi; exact hi
      rcases hT i hi' with h1 | h1
      · cases h1
      · exact h1
  iexact Hm

/-- The in-flight take resolved (the durable rename: the counter past `j`). -/
theorem dataLiveReg_done (g : DataG) (n n' : Nat) (j : w64) (h : n ≤ n') (hj : uint.nat j + 1 ≤ n') :
    dataLiveReg (GF := GF) g n (some j) ⊢ dataLiveReg g n' none := by
  unfold dataLiveReg
  iintro ⟨%T, H, %hT⟩
  iexists T
  isplitl [H]; · iexact H
  ipureintro
  intro i hi
  right
  rcases hT i hi with h1 | h1
  · obtain rfl := Option.some.inj h1
    exact hj
  · omega

end floorG

section rows2b
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-! ### The take's lend (M′ design (B), #92 H7-lend 2026-12-09, ledger "M′ lend body addendum", "the take mark pins the
lent file's directory") -/

/-- **The lend record**: what the store keeps of the snapshot file `<j>.snap.db` it lent to the revival's take (code holds
the other half of the name's claim, `snapHeldQ … ½ Js …`): its half of the claim on the name in the member's snapshot
directory `Js` (pinned: the path `config.snapDirOf c.dd` at the store's roots `c.R` names `Js`), the name's crash
promise (saved, durable), the settled durable file and its image `Dj`'s certificate (`□ dataImgG`, timeless by
`DataCl.hImgT`: H7-lend2 2026-12-09, ledger "`DataCl.hImgT`"). A crash before the rename is durable finds the file here,
and its certificate for the image's revival into the snapshot directory. (D26 (b) D1, 2026-12-11) At the image `Dj`
the take read (the take token's, so the lent rename agrees with it through the mark). -/
def dataLend (c : DataN) (cl : DataCl GF) (g : DataG) (j : w64) (Js : Ino) (Dj : backend.Data) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ∃ (b : GoString) (h : NamesH) (i : Ino),
    ⌜snap.snapDBPath (config.snapDirOf c.dd) j = child (config.snapDirOf c.dd) b ∧ NameOk b ∧
      h.cur !! b = some (.file i)⌝ ∗
    osPathS c.R (config.snapDirOf c.dd) DFrac.discard Js ∗
    osNames Js (.only [b]) (DFrac.own (1 : Qp).half) h ∗ nameCrash h Js b (durNamed i) ∗
    fileHoldsMDurS i Dj ∗ □ dataImgG c cl g j Dj)

/-- (#92 d4 M′ C2 step 2, 2026-12-10, ledger "#92 d4 M′ C2/C3") **The lent rename's committed record**: what the store
keeps once the revival's rename of the lent `<j>.snap.db` (the `ren jr` arm's file `is`, image `Ds`) has committed, the
rename's entry `er` logged at `xr`: the take is at the rename's index (`j = jr`), the image's index reaches it
(`uint.nat j ≤ cl.idx Ds`, from the image's certificate, `dataImgRec.law`), and of the lend record the source's half
claim at the rename's history (its entry `b` deleted by `er`, which writes it), the source's crash promise before the
rename (`durNamed is`), the directory's path at the store's roots and the image's certificate. With `dataRenName`'s
pair promise (the same `xr`, `er`), a crash keeps or loses the rename whole: kept, `db` names `is` (the floor's done
state); lost, the source names `is` again (the revival's file back in the snapshot directory). -/
def dataRenRec (c : DataN) (cl : DataCl GF) (g : DataG) (jr : w64) (is : Ino) (Ds : backend.Data) (xr : Nat)
    (er : Fs.LogEntry) (j : w64) (Js : Ino) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ⌜j = jr ∧ uint.nat j ≤ cl.idx Ds⌝ ∗ ∃ (b : GoString) (h : NamesH),
    ⌜snap.snapDBPath (config.snapDirOf c.dd) j = child (config.snapDirOf c.dd) b ∧ NameOk b ∧
      h.cur !! b = some (.file is) ∧ er.op.Writes Js b⌝ ∗
    osPathS c.R (config.snapDirOf c.dd) DFrac.discard Js ∗
    osNames Js (.only [b]) (DFrac.own (1 : Qp).half) (h.log xr er (GMap.delete b h.cur)) ∗
    nameCrash h Js b (durNamed is) ∗ □ dataImgG c cl g j Ds)

/-- (gap (L), H7-restcrash 2026-12-09; (β′); M′'s lend, H7-lend 2026-12-09, ledger "M′ lend body addendum"; #92 d4 M′ C2
step 2, 2026-12-10: the committed state a record predicate) **The born arms' floor**: the index floor's authority at
`x` and the removal counter's at `n ≤ x + 1` (`dataFloorA`'s), and the generation's take: not made (the body's half of
the take token at a boot floor `x0 ≥ x`), or made at `j` in the directory `Js` (`dataTakeMark`) and then lent
(`dataLend`: the store keeps the file), done (the durable rename raised the counter to `j + 1`, `dataRen_done`; at
least, as the floor may be past `j`) or committed (`Rc j Js`: the lent rename's record, `dataRenRec`, in the `ren j` arm; `False` in the others). The counter
stays at most `x + 1` in every state, so a crash leaves the strict floor (`dataFloor_crashK`) with no gap. (liveinst T1,
D-T1.4′, 2026-12-10) With the live-take registry (`dataLiveReg`) at the counter, and a third take state: a live take of
`j` in flight, lent (the floor's half of the take token at `(none, x0, some j)`, `x ≤ x0 < j`, the registry with `j` in
flight, `dataLend`: the store keeps the file until the live rename commits, which moves the state into the
`live j false` arm's `dataFloorLR`). -/
def dataFloorT (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (Rc : w64 → Ino → IProp GF) : IProp GF :=
  iprop(monoNatAuthOwn c.γix 1 x ∗ ∃ n : Nat, monoNatAuthOwn c.γrm 1 n ∗ ⌜n ≤ x + 1⌝ ∗
    ((∃ x0 : Nat, dataTakeFree g x0 ∗ ⌜x ≤ x0⌝ ∗ dataLiveReg g n none) ∨
      (∃ (x0 : Nat) (j : w64) (Js : Ino) (Dj : backend.Data), dataTakeRev g x0 j Js Dj ∗
        ((dataLiveReg g n (some j) ∗ (dataLend c cl g j Js Dj ∨ Rc j Js)) ∨
          (dataLiveReg g n none ∗ ⌜uint.nat j + 1 ≤ n⌝))) ∨
      ∃ (x0 : Nat) (j : w64) (Js : Ino) (Dj : backend.Data), dataTakeLive g x0 j Dj ∗ ⌜x ≤ x0 ∧ x0 < uint.nat j⌝ ∗
        dataLiveReg g n (some j) ∗ dataLend c cl g j Js Dj))

/-- (liveinst T1, D-T1.4′, 2026-12-10) **The `live j false` arm's floor**: the authorities, the live take of `j` in
flight (the floor's half of the take token at `(none, x0, some j)`, `x ≤ x0 < j`, the registry with `j` in flight) and
its committed record, the `ren j` arm's (`dataRenRec`: the source's half claim at the rename's history, its crash
promise before it, the image's certificate and `uint.nat j ≤ cl.idx Ds`). With `dataLiveNameV`'s pair promise a crash
keeps or loses the rename whole (`dataRen_pairCrash`). The floor's half refutes every revival mark: no revival take is
lent or done beside a live install. -/
def dataFloorLR (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (j : w64) (is : Ino) (Ds : backend.Data)
    (xr : Nat) (er : Fs.LogEntry) : IProp GF :=
  iprop(monoNatAuthOwn c.γix 1 x ∗ ∃ (n x0 : Nat) (Js : Ino), monoNatAuthOwn c.γrm 1 n ∗
    ⌜n ≤ x + 1 ∧ x ≤ x0 ∧ x0 < uint.nat j⌝ ∗ dataTakeLive g x0 j Ds ∗ dataLiveReg g n (some j) ∗
    dataRenRec c cl g j is Ds xr er j Js)

/-- The committed state of the arms with no lent rename. -/
abbrev noRec : w64 → Ino → IProp GF := fun _ _ => iprop(False)

/-- The strict floor, with the body's half of the take token at `x0 ≥ x` and the empty registry's authority (liveinst
T1: a boot's, or the pre-birth arms'), is a born arm's. -/
theorem dataFloorA_T (c : DataN) (cl : DataCl GF) (g : DataG) (x x0 : Nat) (Rc : w64 → Ino → IProp GF) (hx : x ≤ x0) :
    dataFloorA (GF := GF) c x ∗ dataTakeFree (GF := GF) g x0 ∗ dataLiveReg g 0 none ⊢
      dataFloorT (GF := GF) c cl g x Rc := by
  unfold dataFloorA dataFloorT
  iintro ⟨⟨Hx, %n, Hn, %hn⟩, Ht, Hreg⟩
  iframe Hx; iexists n; iframe Hn
  isplitr; · ipureintro; exact hn
  ileft
  iexists x0
  isplitl [Ht]; · iexact Ht
  isplitr; · ipureintro; exact hx
  iapply dataLiveReg_mono g 0 n none (Nat.zero_le n); iexact Hreg

/-- (#92 d4 M′ C2) **The floor's committed state weakened** (`noRec`'s `False` into the `ren j` arm's record, at the
recovery's own rename, which commits no lent record). -/
theorem dataFloorT_mono (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (Rc Rc' : w64 → Ino → IProp GF)
    (h : ∀ j Js, Rc j Js ⊢ Rc' j Js) :
    dataFloorT (GF := GF) c cl g x Rc ⊢ dataFloorT (GF := GF) c cl g x Rc' := by
  unfold dataFloorT
  iintro ⟨Hx, %n, Hn, %hn, Hor⟩
  iframe Hx; iexists n; iframe Hn
  isplitr; · ipureintro; exact hn
  icases Hor with (Hf | ⟨%x0, %j, %Js, %Dj, Hm, Hk⟩ | Hlv)
  · ileft; iexact Hf
  · iright; ileft; iexists x0, j, Js, Dj
    isplitl [Hm]; · iexact Hm
    icases Hk with (⟨Hreg, (Hl | Hr)⟩ | Hd)
    · ileft; iframe Hreg; ileft; iexact Hl
    · ileft; iframe Hreg; iright; iapply h; iexact Hr
    · iright; iexact Hd
  · iright; iright; iexact Hlv

/-- (β′) **The take's opening of the floor**: with code's half of the take token at `x0`, the body's floor is untaken
(a mark or a live take would disagree with the half), its token half at the same `x0`, the removal counter at most
`x + 1` and the live-take registry with nothing in flight. -/
theorem dataFloorT_open (c : DataN) (cl : DataCl GF) (g : DataG) (x x0 : Nat) (Rc : w64 → Ino → IProp GF) :
    dataFloorT (GF := GF) c cl g x Rc ∗ dataTakeFree (GF := GF) g x0 ⊢
      monoNatAuthOwn c.γix 1 x ∗ ⌜x ≤ x0⌝ ∗
        (∃ n : Nat, monoNatAuthOwn c.γrm 1 n ∗ ⌜n ≤ x + 1⌝ ∗ dataLiveReg g n none) ∗
        dataTakeFree g x0 ∗ dataTakeFree g x0 := by
  unfold dataFloorT
  iintro ⟨⟨Hx, %n, Hn, %hn, Hor⟩, Ht⟩
  icases Hor with (⟨%x1, Hb, %hx1, Hreg⟩ | ⟨%x2, %j, %Js, %Dj, Hm, -⟩ | ⟨%x1, %j, %Js, %Dj, Hlv, -⟩)
  · unfold dataTakeFree
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hb Ht with %hag
    simp at hag
    subst hag
    isplitl [Hx]; · iexact Hx
    isplitr; · ipureintro; exact hx1
    isplitl [Hn Hreg]
    · iexists n
      isplitl [Hn]; · iexact Hn
      isplitr; · ipureintro; exact hn
      iexact Hreg
    isplitl [Hb]; · iexact Hb
    iexact Ht
  · unfold dataTakeRev dataTakeFree
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hm Ht with %hag
    simp at hag
  · unfold dataTakeLive dataTakeFree
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hlv Ht with %hag
    simp at hag

/-- (#92 d4 hSC revival live-install, Option U, 2026-12-11) **The revival take's closing of the floor, lent** (the take,
and the lent rename's abort): the authorities (the counter not raised: the take lends, it does not remove), the floor's
half of the revival ticket, the registry with `j` in flight (the take's removal fact is its live-take mark,
`dataLMark g j`) and the lend record give the lent floor. -/
theorem dataFloorT_revLend (c : DataN) (cl : DataCl GF) (g : DataG) (x n x0 : Nat) (Rc : w64 → Ino → IProp GF)
    (j : w64) (Js : Ino) (Dj : backend.Data) (hn : n ≤ x + 1) :
    monoNatAuthOwn (GF := GF) c.γix 1 x ∗ monoNatAuthOwn c.γrm 1 n ∗ dataTakeRev g x0 j Js Dj ∗
      dataLiveReg g n (some j) ∗ dataLend c cl g j Js Dj ⊢ dataFloorT c cl g x Rc := by
  iintro ⟨Hx, Hn, Hm, Hreg, Hl⟩
  unfold dataFloorT
  iframe Hx; iexists n; iframe Hn
  isplitr; · ipureintro; exact hn
  iright; ileft; iexists x0, j, Js, Dj
  isplitl [Hm]; · iexact Hm
  ileft; iframe Hreg; ileft; iexact Hl

/-- (Option U) **The lent rename's opening of the floor**: with code's half of the revival ticket, an arm's floor with
no committed state (`noRec`), below the take's index (`x < j`: the opened backend's data is below the revived image's),
is lent at the ticket's take (a free floor or a live take disagrees with the ticket; the halves agree on the take; a
done one would have the floor at `j`): the authorities, the registry, the floor's half and the lend record, and code's
half back. -/
theorem dataFloorT_revOpen (c : DataN) (cl : DataCl GF) (g : DataG) (x x0 : Nat) (j : w64) (Js : Ino)
    (Dj : backend.Data) (hx : x < uint.nat j) :
    dataFloorT (GF := GF) c cl g x noRec ∗ dataTakeRev g x0 j Js Dj ⊢
      monoNatAuthOwn c.γix 1 x ∗ (∃ n : Nat, monoNatAuthOwn c.γrm 1 n ∗ ⌜n ≤ x + 1⌝ ∗ dataLiveReg g n (some j) ∗
        dataTakeRev g x0 j Js Dj) ∗ dataLend c cl g j Js Dj ∗ dataTakeRev g x0 j Js Dj := by
  unfold dataFloorT
  iintro ⟨⟨Hx, %n, Hn, %hn, Hor⟩, Ht⟩
  icases Hor with (⟨%x1, Hb, -⟩ | ⟨%x1, %j', %Js', %Dj', Hm, Hk⟩ | ⟨%x1, %j', %Js', %Dj', Hlv, -⟩)
  · unfold dataTakeFree dataTakeRev
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hb Ht with %hag
    simp at hag
  rotate_left
  · unfold dataTakeLive dataTakeRev
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hlv Ht with %hag
    simp at hag
  icases dataTakeRev_agree g x1 x0 j' j Js' Js Dj' Dj $$ [Hm Ht] with ⟨Hm, Ht, %hag⟩
  · iframe Hm Ht
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hag
  icases Hk with (⟨Hreg, (Hl | Hr)⟩ | ⟨-, %hd⟩)
  · isplitl [Hx]; · iexact Hx
    isplitl [Hn Hreg Hm]
    · iexists n
      isplitl [Hn]; · iexact Hn
      isplitr; · ipureintro; exact hn
      iframe Hreg Hm
    iframe Hl Ht
  · unfold noRec; iexfalso; iexact Hr
  · exfalso; omega

/-- (Option U) **The lent rename's commit closes the floor**: the authorities, the floor's half of the revival ticket,
the registry with `j` in flight and the committed record `Rc` (the `ren j` arm's `dataRenRec`) give the floor. -/
theorem dataFloorT_revCommit (c : DataN) (cl : DataCl GF) (g : DataG) (x n x0 : Nat) (Rc : w64 → Ino → IProp GF)
    (j : w64) (Js : Ino) (Dj : backend.Data) (hn : n ≤ x + 1) :
    monoNatAuthOwn (GF := GF) c.γix 1 x ∗ monoNatAuthOwn c.γrm 1 n ∗ dataTakeRev g x0 j Js Dj ∗
      dataLiveReg g n (some j) ∗ Rc j Js ⊢ dataFloorT c cl g x Rc := by
  iintro ⟨Hx, Hn, Hm, Hreg, Hr⟩
  unfold dataFloorT
  iframe Hx; iexists n; iframe Hn
  isplitr; · ipureintro; exact hn
  iright; ileft; iexists x0, j, Js, Dj
  isplitl [Hm]; · iexact Hm
  ileft; iframe Hreg; iright; iexact Hr

/-- (#92 d4 M′ C2 step 4, 2026-12-10; Option U, 2026-12-11) **The rename durable, no revival ticket** (`ren j → run
false` of the recovery's rename, `dataRen_done` at `j = b`): the `ren j` arm's floor at the image `Ds` (`x ≤ cl.idx Ds`)
becomes the run arm's at a floor `x' ≤ cl.idx Ds`. A committed revival record (a state no step of the recovery makes,
handled since no ticket refutes it) raises the floor to `j`, the removal counter to `j + 1`, resolves the registry and
leaves the floor's half of the ticket alone (a revival ticket's other half meets it only at `dataRen_stepL`, whose data
is below `j`, or at `dataFloorT_doneR`); every other state is kept. -/
theorem dataFloorT_doneL (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (jr : w64) (is : Ino) (Ds : backend.Data)
    (xr : Nat) (er : Fs.LogEntry) (hx : x ≤ cl.idx Ds) :
    dataFloorT (GF := GF) c cl g x (dataRenRec c cl g jr is Ds xr er) ⊢
      |==> ∃ x' : Nat, ⌜x' ≤ cl.idx Ds⌝ ∗ dataFloorT c cl g x' noRec := by
  unfold dataFloorT
  iintro ⟨Hx, %n, Hn, %hn, Hor⟩
  icases Hor with (Hf | ⟨%x0, %j, %Js, %Dj, Hm, Hk⟩ | Hlv)
  · iexists x
    isplitr; · ipureintro; exact hx
    iframe Hx; iexists n; iframe Hn
    isplitr; · ipureintro; exact hn
    ileft; iexact Hf
  rotate_left
  · iexists x
    isplitr; · ipureintro; exact hx
    iframe Hx; iexists n; iframe Hn
    isplitr; · ipureintro; exact hn
    iright; iright; iexact Hlv
  icases Hk with (⟨Hreg, (Hl | Hr)⟩ | Hd)
  · iexists x
    isplitr; · ipureintro; exact hx
    iframe Hx; iexists n; iframe Hn
    isplitr; · ipureintro; exact hn
    iright; ileft; iexists x0, j, Js, Dj
    isplitl [Hm]; · iexact Hm
    ileft; iframe Hreg; ileft; iexact Hl
  rotate_left
  · iexists x
    isplitr; · ipureintro; exact hx
    iframe Hx; iexists n; iframe Hn
    isplitr; · ipureintro; exact hn
    iright; ileft; iexists x0, j, Js, Dj
    isplitl [Hm]; · iexact Hm
    iright; iexact Hd
  iunfold dataRenRec at Hr
  icases Hr with ⟨-, %hjr, -⟩
  obtain ⟨-, hjD⟩ := hjr
  imod mono_nat_own_update (γ := c.γix) (max x (uint.nat j)) (Nat.le_max_left _ _) $$ Hx with ⟨Hx, -⟩
  imod mono_nat_own_update (γ := c.γrm) (max n (uint.nat j + 1)) (Nat.le_max_left _ _) $$ Hn with ⟨Hn, -⟩
  imodintro
  iexists max x (uint.nat j)
  isplitr; · ipureintro; omega
  iframe Hx; iexists max n (uint.nat j + 1); iframe Hn
  isplitr; · ipureintro; omega
  iright; ileft; iexists x0, j, Js, Dj
  isplitl [Hm]; · iexact Hm
  iright
  isplitl [Hreg]
  · iapply dataLiveReg_done g n (max n (uint.nat j + 1)) j (Nat.le_max_left _ _) (Nat.le_max_right _ _); iexact Hreg
  ipureintro; omega

/-- (Option U, 2026-12-11) **The revival's rename durable, with code's ticket** (`ren j → run false`, `dataRen_done` at
the revival's take `j`): the floor's half of the ticket agrees with code's (a free floor or a live take disagrees), so
the floor is the revival's (lent, committed or done), at the ticket's `j`; with both halves the token is freed at the
new floor `x' = max x j ≤ cl.idx Ds` (the image reaches `j`, `hjD`), the counter raised past `j`, the registry's take
resolved, the lend or record dropped (the rename is durable: the source's name is gone in every crash from here on),
and code's half is free at `x'`: the generation can take again (a later live install). -/
theorem dataFloorT_doneR (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (Rc : w64 → Ino → IProp GF)
    (Ds : backend.Data) (x0 : Nat) (jr : w64) (Js : Ino) (Dj : backend.Data) (hx : x ≤ cl.idx Ds)
    (hjD : uint.nat jr ≤ cl.idx Ds) :
    dataFloorT (GF := GF) c cl g x Rc ∗ dataTakeRev g x0 jr Js Dj ⊢
      |==> ∃ x' : Nat, ⌜x' ≤ cl.idx Ds⌝ ∗ dataFloorT c cl g x' noRec ∗ dataTakeFree g x' := by
  unfold dataFloorT
  iintro ⟨⟨Hx, %n, Hn, %hn, Hor⟩, Ht⟩
  icases Hor with (⟨%x1, Hb, -⟩ | ⟨%x1, %j, %Js', %Dj', Hm, Hk⟩ | ⟨%x1, %j, %Js', %Dj', Hlv, -⟩)
  · unfold dataTakeFree dataTakeRev
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hb Ht with %hag
    simp at hag
  rotate_left
  · unfold dataTakeLive dataTakeRev
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hlv Ht with %hag
    simp at hag
  icases dataTakeRev_agree g x1 x0 j jr Js' Js Dj' Dj $$ [Hm Ht] with ⟨Hm, Ht, %hag⟩
  · iframe Hm Ht
  obtain ⟨-, rfl, -, -⟩ := hag
  -- the registry resolved at the counter past `j`, whichever revival state
  ihave Hreg : iprop(dataLiveReg g (max n (uint.nat j + 1)) none) $$ [Hk]
  · icases Hk with (⟨Hreg, -⟩ | ⟨Hreg, -⟩)
    · iapply dataLiveReg_done g n (max n (uint.nat j + 1)) j (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      iexact Hreg
    · iapply dataLiveReg_mono g n (max n (uint.nat j + 1)) none (Nat.le_max_left _ _); iexact Hreg
  imod mono_nat_own_update (γ := c.γix) (max x (uint.nat j)) (Nat.le_max_left _ _) $$ Hx with ⟨Hx, -⟩
  imod mono_nat_own_update (γ := c.γrm) (max n (uint.nat j + 1)) (Nat.le_max_left _ _) $$ Hn with ⟨Hn, -⟩
  unfold dataTakeRev
  imod dghostVar_update_halves ((none, max x (uint.nat j), none) : DataTk) g.γtk _ _ $$ Hm Ht with ⟨Hm, Ht⟩
  imodintro
  iexists max x (uint.nat j)
  isplitr; · ipureintro; omega
  isplitl [Hx Hn Hm Hreg]
  · iframe Hx; iexists max n (uint.nat j + 1); iframe Hn
    isplitr; · ipureintro; omega
    ileft; iexists max x (uint.nat j)
    isplitl [Hm]; · unfold dataTakeFree; iexact Hm
    isplitr; · ipureintro; exact Nat.le_refl _
    iexact Hreg
  · unfold dataTakeFree; iexact Ht

/-- (liveinst T1, D-T1.4′, 2026-12-10) **The live take's closing of the floor, lent**: the authorities, the floor's half
of the take token at the live take, the registry with `j` in flight and the lend record. -/
theorem dataFloorT_liveLend (c : DataN) (cl : DataCl GF) (g : DataG) (x n x0 : Nat) (Rc : w64 → Ino → IProp GF)
    (j : w64) (Js : Ino) (Dj : backend.Data) (hn : n ≤ x + 1) (hx : x ≤ x0) (hj : x0 < uint.nat j) :
    monoNatAuthOwn (GF := GF) c.γix 1 x ∗ monoNatAuthOwn c.γrm 1 n ∗ dataTakeLive g x0 j Dj ∗ dataLiveReg g n (some j) ∗
      dataLend c cl g j Js Dj ⊢ dataFloorT c cl g x Rc := by
  iintro ⟨Hx, Hn, Hlv, Hreg, Hl⟩
  unfold dataFloorT
  iframe Hx; iexists n; iframe Hn
  isplitr; · ipureintro; exact hn
  iright; iright
  iexists x0, j, Js, Dj
  isplitl [Hlv]; · iexact Hlv
  isplitr; · ipureintro; exact ⟨hx, hj⟩
  isplitl [Hreg]; · iexact Hreg
  iexact Hl

/-- (liveinst T1, D-T1.4′, 2026-12-10) **The live rename's opening of the floor**: with code's ticket, the floor is the
one lent to that take (a free floor or a revival mark disagrees with the ticket; the agreement gives the same `x0` and
`j`; D26 (b) D1: and the image `Dj`). -/
theorem dataFloorT_liveOpen (c : DataN) (cl : DataCl GF) (g : DataG) (x x0 : Nat) (Rc : w64 → Ino → IProp GF)
    (j : w64) (Dj : backend.Data) :
    dataFloorT (GF := GF) c cl g x Rc ∗ dataTakeLive g x0 j Dj ⊢
      monoNatAuthOwn c.γix 1 x ∗ (∃ (n : Nat) (Js : Ino), monoNatAuthOwn c.γrm 1 n ∗
        ⌜n ≤ x + 1 ∧ x ≤ x0 ∧ x0 < uint.nat j⌝ ∗ dataTakeLive g x0 j Dj ∗ dataLiveReg g n (some j) ∗
        dataLend c cl g j Js Dj) ∗ dataTakeLive g x0 j Dj := by
  unfold dataFloorT
  iintro ⟨⟨Hx, %n, Hn, %hn, Hor⟩, Ht⟩
  icases Hor with (⟨%x1, Hb, -⟩ | ⟨%x2, %j', %Js, %Dj', Hm, -⟩ | ⟨%x1, %j', %Js, %Dj', Hlv, %hx, Hreg, Hl⟩)
  · unfold dataTakeFree dataTakeLive
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hb Ht with %hag
    simp at hag
  · unfold dataTakeRev dataTakeLive
    icases dghostVar_agree g.γtk _ _ _ _ $$ Hm Ht with %hag
    simp at hag
  unfold dataTakeLive
  icases dghostVar_agree g.γtk _ _ _ _ $$ Hlv Ht with %hag
  simp at hag
  obtain ⟨rfl, rfl, rfl⟩ := hag
  isplitl [Hx]; · iexact Hx
  isplitr [Ht]
  · iexists n, Js
    isplitl [Hn]; · iexact Hn
    isplitr; · ipureintro; exact ⟨hn, hx.1, hx.2⟩
    isplitl [Hlv]; · iexact Hlv
    isplitl [Hreg]; · iexact Hreg
    iexact Hl
  iexact Ht

/-- (liveinst T1, D-T1.4′, 2026-12-10) **The live rename durable** (`dataLive_dur`): the `live j false` floor with code's
ticket gives the floor at `j` (the counter at `j + 1`, the registry's take resolved, the token free at the ceiling `j`,
both halves updated: `dghostVar_update_halves`) and code's half free at `j`; the record's source claim is dropped (the
name is gone in every crash from here on). -/
theorem dataFloorLR_dur (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (j : w64) (is : Ino) (Ds : backend.Data)
    (xr : Nat) (er : Fs.LogEntry) (x0 : Nat) :
    dataFloorLR (GF := GF) c cl g x j is Ds xr er ∗ dataTakeLive g x0 j Ds ⊢
      |==> (⌜uint.nat j ≤ cl.idx Ds⌝ ∗ dataFloorT c cl g (uint.nat j) noRec ∗ dataTakeFree g (uint.nat j)) := by
  unfold dataFloorLR
  iintro ⟨⟨Hx, %n, %x1, %Js, Hn, %hn, Hlv, Hreg, Hrec⟩, Ht⟩
  iunfold dataRenRec at Hrec
  icases Hrec with ⟨-, %hjr, -⟩
  obtain ⟨-, hjD⟩ := hjr
  unfold dataTakeLive
  icases dghostVar_agree g.γtk _ _ _ _ $$ Hlv Ht with %hag
  simp at hag
  subst hag
  obtain ⟨hn1, hx1, hxj⟩ := hn
  imod mono_nat_own_update (γ := c.γix) (uint.nat j) (by omega) $$ Hx with ⟨Hx, -⟩
  imod mono_nat_own_update (γ := c.γrm) (uint.nat j + 1) (by omega) $$ Hn with ⟨Hn, -⟩
  imod dghostVar_update_halves ((none, uint.nat j, none) : DataTk) g.γtk _ _ $$ Hlv Ht with ⟨Hlv, Ht⟩
  imodintro
  isplitr; · ipureintro; exact hjD
  isplitl [Hx Hn Hlv Hreg]
  · unfold dataFloorT
    iframe Hx; iexists uint.nat j + 1; iframe Hn
    isplitr; · ipureintro; omega
    ileft; iexists uint.nat j
    isplitl [Hlv]; · unfold dataTakeFree; iexact Hlv
    isplitr; · ipureintro; exact Nat.le_refl _
    iapply dataLiveReg_done g n (uint.nat j + 1) j (by omega) (Nat.le_refl _); iexact Hreg
  · unfold dataTakeFree; iexact Ht


/-- (#92 gap 4, `dataFirstLeft`) **The snapshot directory's `db` name at rest, at the body's local context**
(`dataSnapDbIdle` stated at the body's `hG`, with `init`'s leftover as `fileHoldsMDurCI _ ∅`, which is timeless:
`dataSnapDbIdle_H`, `dataSnapDbIdleH_idle` convert): no file, or a file holding `init`'s leftover or the data `o`
holds (settled, at `∅` or the meta bucket alone; at `blank = true` any settled image). -/
def dataSnapDbIdleH (hs : NamesH) (blank : Bool) (o : Option backend.Data) : IProp GF :=
  iprop(⌜hs.cur !! go!"db" = none ∧ o.getD ∅ = ∅⌝ ∨
    ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗
      ((⌜o.getD ∅ = ∅⌝ ∗ bbolt.fileHoldsMDurCI i ∅) ∨
        (bbolt.fileHoldsMDurC i (o.getD ∅) ∗
          ⌜o.getD ∅ = ∅ ∨ o.getD ∅ = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅⌝) ∨
        (⌜blank = true⌝ ∗ bbolt.fileHoldsMDurS i (o.getD ∅))))

/-- (T2, ½ split, the lead 2026-12-11) **The leftover body's half of the claims beside the spine**: the data directory's
`.except [member]` and `member`'s `.except [snap]`, at records whose probe name `.touch` holds nothing or a file and
whose names are the probe and the spine's, after a crash keeping any entries `K` (`valAfter`, as the first arm's
`dataLeftHA`, but unconditional: the records start settled, X4, and the `TouchDirAll`s that lend them write only a file at
`.touch` and remove it): what the body's crash needs to give the next generation `touchLeft` and `namesIn`
(`dataBody_crash_firstLeft`). Code holds the other halves (`dataCodeFS`). -/
def dataLeftHalves (jd : Ino) : IProp GF :=
  iprop(∃ (jm : Ino) (hd hm : NamesH),
    ⌜∀ K : Nat → Prop,
      (touchP (hd.valAfter jd K) ∧ ∀ b, (hd.valAfter jd K b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (touchP (hm.valAfter jm K) ∧ ∀ b, (hm.valAfter jm K b).isSome → b ∈ [go!".touch", go!"snap"])⌝ ∗
    osSpineDur jd [go!"member"] jm ∗ osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
    osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm)

/-- (#92 item 4 gap 4, `dataFirstLeft`: proving-2's approval #92 7577585910 of the design in #92 7577528196) **`first`
at a data directory a crashed first start left with `member/snap` made** (`dataIdleFresh`'s third arm, booted by
`dataBootF_snapLeft`). The crash turned the path's claims (`.only [member]` of the data directory, `.only [snap]` of
`member`) into the durable spine (`dataSnapOpen`'s `osSpineDur`, at `DFrac.discard`) and carved the snapshot directory
raw, so no `DirCl` row of `dataDirs` describes it. (Arm 3, D6 d26b 2026-12-11) The boot allocated the snapshot
directory's invariant from the idle's raw directory (`snapCrash.snapDirRaw_alloc`: its certified leftovers and the map's
authority inside) and set the pin, so the body holds the pin's token (`dataSnapsB … true`; the receipt is
`compX.unborn`'s right arm; until then the raw directory less the authority, `snapDirRawNA`, with the pin unset). The
body holds the arm's other rows as the idle has them (the spine, the claim on `db` and its file; less `dataSnapCall`,
whose share of the call permission is code's, `dataCodeF`'s spine arm), and the rest of `.first`: the lifecycle's half
and tie, the floor and take tokens, `γk`'s and the view's halves, `γdb`/`γdt` whole, and the row state `γdr` whole (so
that code's `dataCodeFx`, which holds half of it, refutes this disjunct: every step from `.first` runs at code's whole
permission, `dataFirstLeft_rowC`). Its crash is the idle's rest crash (`dataIdleFresh_crash3`). (T2, the lead 2026-12-11) The data directory's
and `member`'s other claims (`.except [member]`, `.except [snap]`): half here (`dataLeftHalves`, with their probe names'
shapes, for the crash), half code's (`dataCodeFS`). Nothing steps out of it yet (the snapshot step at a found directory: `bootFirstG.snap.law`'s spine case,
SCAFFOLD). -/
def dataFirstLeft (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop(∃ (blank : Bool) (jd js : Ino) (hs : NamesH) (b : DbFresh),
    ⌜d.pend = none ∧ (c.dd, jd) ∈ c.R ∧ c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧
      namesSettled js hs⌝ ∗
    dataFresh c.γf (1 : Qp).half b ∗ dataFirstLife cl g d b ∗
    (∃ x : Nat, (dataFloorA c x ∗ dataTakeFree g 0 ∗ dataTakeFree g 0 ∗ dataLiveReg g 0 none) ∗
      ⌜x = 0 ∧ ∀ D, (d.db.getD ∅ = D ∨ d.pend = some D) → x ≤ cl.idx D⌝) ∗
    osSpineDur jd [go!"member", go!"snap"] js ∗ dataLeftHalves jd ∗ osNames js (.only [go!"db"]) (DFrac.own 1) hs ∗
    dataSnapDbIdleH hs blank d.db ∗
    (∃ x : Ino × DirCl × DataSub × backend.Data, ghostVar g.γdr 1 x) ∗
    dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ (∃ J i0 : Ino, dataView g (.first, J, i0)) ∗
    dataSnapsB c g true ∗
    ∃ p : backend.Data × backend.Data, ghostVar g.γdb 1 p ∗ ∃ w : Nat × backend.Data, ghostVar g.γdt 1 w ∗ dataLive g.o ∗ dataCoW g)

/-- (#92 gap 4) **Code's row state refutes the leftover body**: `dataFirstLeft` holds `γdr` whole. -/
theorem dataFirstLeft_rowC (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs)
    (x : Ino × DirCl × DataSub × backend.Data) :
    dataFirstLeft c cl g d ∗ ghostVar g.γdr (1 : Qp).half x ⊢ False := by
  unfold dataFirstLeft
  iintro ⟨⟨%blank, %jd, %js, %hs, %b, -, -, -, -, -, -, -, -, ⟨%y, H1⟩, -⟩, H2⟩
  ihave %h := ghostVar_valid_2 g.γdr y 1 x (1 : Qp).half $$ H1 H2
  exfalso
  have h1 := h.1
  rw [Qp.le_iff] at h1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one] at h1
  grind

/-- (#92 gap 4) **The leftover body's half of the view, at `first`**, lent out with a continuation that takes it back
(`dataBody_view`'s `first` case). -/
theorem dataFirstLeft_view (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataFirstLeft c cl g d ⊢
      ∃ v : DataView, ⌜v.1 = .first⌝ ∗ dataView g v ∗ (dataView g v -∗ dataFirstLeft c cl g d) := by
  unfold dataFirstLeft
  iintro ⟨%blank, %jd, %js, %hs, %b, %hp, H1, H2, H3, H4, H4', H5, H6, H7, H8, ⟨%J, %i0, Hv⟩, H11, H12⟩
  iexists (DataPh.first, J, i0)
  iframe Hv
  isplitr; · ipureintro; rfl
  iintro Hv
  iexists blank, jd, js, hs, b
  isplitr; · ipureintro; exact hp
  iframe H1 H2 H3 H4 H4' H5 H6 H7 H8 H11 H12
  iexists J, i0; iexact Hv

/-- (#92 gap 4) **The leftover body holds the lifecycle's fresh half** (so a born certificate refutes it). -/
theorem dataFirstLeft_fresh (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataFirstLeft c cl g d ⊢ ∃ b, dataFresh c.γf (1 : Qp).half b ∗ True := by
  unfold dataFirstLeft
  iintro ⟨%blank, %jd, %js, %hs, %b, -, H1, -⟩
  iexists b; iframe H1

/-- **The component's body at the abstract state `d`, in the sub-state `ph`** (see the file header): today's rows with
every invariant moved to the handles (P4), the lifecycle's half (`dataFresh` while fresh, `dataBorn` once born) and the
index floor's authority. (D10, H7-D10e 2026-12-09, ledger "D10"; was D12') The payload pair `γdb` is whole in `first`
(before any open) and in `ren j` (the old open's payload taken back at the stop before the rename, `cmtKc_take`), and
otherwise whole in the payload (`dataKB`: the open's record or commit invariant, or `run false`'s `dataBkClosed`): the
body holds none of it while an open is current, so the payload's step is the client's (`dataKBStep_holds`). **In the
open arms (`opened`, `moved`, `run`, `ropen`) the pair `(Dl, Dc)` and the abstract state `d` are the ones at the open,
not the backend's current ones** (S2): the body never sees a commit. The tie to the current pair is the payload's
(`dataKBTie`), through the open's constants `γdt`, half here at `(x, Dl)`, half in the payload; a crash at an open arm
leaves the payload's data (`dataAbsCrashP`). `γdt` is whole in `first` and `ren j`. (H7-birth 2026-12-09, (β′) first start, ledger "the
first generation's take token") The pre-birth arms (`first`, `opened`, `moved`) hold the generation's take token
whole at `(none, 0, none)` inside their floor conjunct (`dataTakeFree g 0`, both halves), with the empty live-take
registry (`dataLiveReg g 0 none`, liveinst T1): the `.first` allocator allocates it (`dataTakeFirst_alloc`), a crash
drops it, and the birth `moved → run true` (`DataBirth.lean`) puts one half and the registry in the born floor
`dataFloorT c cl g 0 noRec` and hands the other to code (its live take's ceiling). (liveinst T1, D-T1.4′) The
`live j false` arm's floor is `dataFloorLR`: the live take in flight and the live rename's committed record. -/
def dataBodyAt (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) : DataPh → IProp GF
  | .first => iprop((∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data) (b : DbFresh)
        (w : Bool),
      ⌜dataFirstTie d Dd ∧ dataGoneTie jd cd ms n d ∧
        (w = false → DataSub.snapMade ms = true → dataMkDur jd cd ms n)⌝ ∗ dataFresh c.γf (1 : Qp).half b ∗
      dataFirstLife cl g d b ∗
      (∃ x : Nat, (dataFloorA c x ∗ dataTakeFree g 0 ∗ dataTakeFree g 0 ∗ dataLiveReg g 0 none) ∗
        ⌜x = 0 ∧ ∀ D, (d.db.getD ∅ = D ∨ d.pend = some D) → x ≤ cl.idx D⌝) ∗
      dataDirsF c g w blank jd cd ms n Dd ∗ dataDbFirstF w c g blank jd cd ms n Dd ∗
      dataSnapsW c g w (DataSub.snapMade ms) ∗
      ∃ p : backend.Data × backend.Data, ghostVar g.γdb 1 p ∗ ∃ w : Nat × backend.Data, ghostVar g.γdt 1 w ∗ dataLive g.o ∗ dataCoW g) ∨
      dataFirstLeft c cl g d)
  | .opened => iprop(∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data)
        (i0 : Ino) (Dl Dc : backend.Data) (b : DbFresh) (x : Nat),
      ⌜dataDbTie d Dl Dc ∧ dataGoneTie jd cd ms n d ∧ dataMkDur jd cd ms n ∧ freshTie cl.C d b ∧ x ≤ cl.idx Dl ∧
        x ≤ cl.idx Dc ∧ x = 0⌝ ∗
      dataFresh c.γf (1 : Qp).half b ∗ (dataFloorA c x ∗ dataTakeFree g 0 ∗ dataTakeFree g 0 ∗ dataLiveReg g 0 none) ∗
      dataDirs c g false blank jd cd ms n Dd ∗
      dataDbOpened c g ms n i0 Dd ∗ ghostVar g.γdt (1 : Qp).half (x, Dl) ∗ dataSnapsB c g true ∗ dataLive g.o ∗ dataCoW g)
  | .moved => iprop(∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data)
        (J i0 : Ino) (Dl Dc : backend.Data) (b : DbFresh) (x : Nat),
      ⌜dataDbTie d Dl Dc ∧ freshTie cl.C d b ∧ x ≤ cl.idx Dl ∧ x ≤ cl.idx Dc ∧ x = 0⌝ ∗ dataFresh c.γf (1 : Qp).half b ∗
      (dataFloorA c x ∗ dataTakeFree g 0 ∗ dataTakeFree g 0 ∗ dataLiveReg g 0 none) ∗ dataDirs c g true blank jd cd ms n Dd ∗
      osSpineDur jd [go!"member", go!"snap"] J ∗ dataDbNameV g .moved J i0 ∗ dataBkOpen g g.o i0 ∗
      dghostVar g.γk DFrac.discard (some i0) ∗ ghostVar g.γdt (1 : Qp).half (x, Dl) ∗ dataSnapsB c g true ∗ dataLive g.o ∗ dataCoW g)
  | .run o => iprop(∃ (jd J i0 : Ino) (Dl Dc : backend.Data) (x : Nat) (n : DataO),
      ⌜dataDbTie d Dl Dc ∧ (c.dd, jd) ∈ c.R ∧ (o = false → x ≤ cl.idx Dl) ∧ (o = false → x ≤ cl.idx Dc) ∧
        dbLive Dl ∧ dbLive Dc⌝ ∗ dataBorn c.γf ∗
      dataFloorT c cl g x noRec ∗
      osSpineDur jd [go!"member", go!"snap"] J ∗ dataDbNameV g (.run o) J i0 ∗
      dataBkRun c cl g o n i0 Dl Dc ∗ ghostVar n.γdt (1 : Qp).half (x, Dl) ∗ dataSnapsB c g true ∗ dataLive n ∗ dataCoRun g o n)
  | .ropen γo n => iprop(∃ (jd J i0 : Ino) (Dl Dc : backend.Data) (x : Nat),
      ⌜dataDbTie d Dl Dc ∧ (c.dd, jd) ∈ c.R ∧ x ≤ cl.idx Dl ∧ x ≤ cl.idx Dc ∧ dbLive Dl ∧ dbLive Dc⌝ ∗ dataBorn c.γf ∗
      dataFloorT c cl g x noRec ∗
      osSpineDur jd [go!"member", go!"snap"] J ∗ dataDbNameV g (.ropen γo n) J i0 ∗ dataBkROpen g n i0 γo ∗ ghostVar n.γdt (1 : Qp).half (x, Dl) ∗ dataSnapsB c g true ∗ dataLive n ∗ ghostVar g.γco 1 n)
  | .ren j => iprop(∃ (jd J i0 is : Ino) (Ka Kb Dn Ds : backend.Data) (x xr : Nat) (er : Fs.LogEntry),
      ⌜d.db = some Dn ∧ d.pend = some Ds ∧ (c.dd, jd) ∈ c.R ∧ x ≤ cl.idx Dn ∧ x ≤ cl.idx Ds ∧
        (Dn = Ka ∨ Dn = Kb) ∧ (Ds = Ka ∨ Ds = Kb) ∧ dbLive Dn ∧ dbLive Ds⌝ ∗ dataBorn c.γf ∗
      dataFloorT c cl g x (dataRenRec c cl g j is Ds xr er) ∗
      osSpineDur jd [go!"member", go!"snap"] J ∗ dataRenNameV g j J i0 is xr er ∗ bbolt.fileHoldsMDurC i0 Dn ∗ bbolt.fileHoldsMDurC is Ds ∗
      cl.KBc Ka Kb ∗ dataSnapsB c g true ∗
      (ghostVar g.γdb 1 (Ka, Kb) ∗ ∃ w : Nat × backend.Data, ghostVar g.γdt 1 w ∗ dataLive g.o) ∗ dataCoW g)
  | .live j false m => iprop(∃ (jd J i0 is : Ino) (Dl Dc Ds : backend.Data) (x xs xr : Nat) (er : Fs.LogEntry) (n : DataO),
      ⌜d.db = some Dl ∧ d.pend = some Ds ∧ (c.dd, jd) ∈ c.R ∧ xs ≤ cl.idx Ds ∧
        dbLive Dl ∧ dbLive Dc ∧ dbLive Ds⌝ ∗ dataBorn c.γf ∗
      dataFloorLR c cl g x j is Ds xr er ∗ osSpineDur jd [go!"member", go!"snap"] J ∗
      dataLiveNameV g j m J i0 is xr er ∗
      dataBkOpen g n i0 ∗ ghostVar n.γdt (1 : Qp).half (x, Dl) ∗ dataLive n ∗
      bbolt.fileHoldsMDurC is Ds ∗ dataKB m cl Ds Ds ∗ ghostVar m.γdt (1 : Qp).half (xs, Ds) ∗ dataLive m ∗
      dataSnapsB c g true ∗ ghostVar g.γco (1 : Qp).half n)
  | .live j true m => iprop(∃ (jd J is : Ino) (Ds : backend.Data) (x : Nat),
      ⌜d.db = some Ds ∧ d.pend = none ∧ (c.dd, jd) ∈ c.R ∧ x ≤ cl.idx Ds ∧ dbLive Ds⌝ ∗ dataBorn c.γf ∗
      dataFloorT c cl g x noRec ∗ osSpineDur jd [go!"member", go!"snap"] J ∗ dataDbNameV g (.live j true m) J is ∗
      fileHoldsMDurS is Ds ∗ dataKB m cl Ds Ds ∗ ghostVar m.γdt (1 : Qp).half (x, Ds) ∗ dataLive m ∗
      dataSnapsB c g true ∗ ghostVar g.γco 1 m)

/-- (window) **`first`'s row at the window flag `w`** (`dataBodyAt`'s first disjunct, its `w` fixed). -/
def dataFirstRowAt (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (w : Bool) : IProp GF :=
  iprop(∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data) (b : DbFresh),
      ⌜dataFirstTie d Dd ∧ dataGoneTie jd cd ms n d ∧
        (w = false → DataSub.snapMade ms = true → dataMkDur jd cd ms n)⌝ ∗ dataFresh c.γf (1 : Qp).half b ∗
      dataFirstLife cl g d b ∗
      (∃ x : Nat, (dataFloorA c x ∗ dataTakeFree g 0 ∗ dataTakeFree g 0 ∗ dataLiveReg g 0 none) ∗
        ⌜x = 0 ∧ ∀ D, (d.db.getD ∅ = D ∨ d.pend = some D) → x ≤ cl.idx D⌝) ∗
      dataDirsF c g w blank jd cd ms n Dd ∗ dataDbFirstF w c g blank jd cd ms n Dd ∗
      dataSnapsW c g w (DataSub.snapMade ms) ∗
      ∃ p : backend.Data × backend.Data, ghostVar g.γdb 1 p ∗ ∃ w : Nat × backend.Data, ghostVar g.γdt 1 w ∗
        dataLive g.o ∗ dataCoW g)

theorem dataBodyAt_first_rows (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataBodyAt c cl g d .first ⊣⊢ (∃ w, dataFirstRowAt c cl g d w) ∨ dataFirstLeft c cl g d := by
  simp only [dataBodyAt]
  constructor
  · iintro (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, H⟩ | H)
    · ileft; iexists w; unfold dataFirstRowAt; iexists blank, jd, cd, ms, n, Dd, b; iexact H
    · iright; iexact H
  · iintro (⟨%w, H⟩ | H)
    · ileft; unfold dataFirstRowAt
      icases H with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, H⟩
      iexists blank, jd, cd, ms, n, Dd, b, w; iexact H
    · iright; iexact H

/-- **The component's representation** (private): the abstract state's authoritative half (D6: the client holds the
other, `walStore`'s shape) and the body at that state, at some sub-state. -/
def dataRep (c : DataN) (cl : DataCl GF) (g : DataG) : IProp GF :=
  iprop(∃ d : DataAbs, ghostVar g.γa (1 : Qp).half d ∗ ∃ ph : DataPh, dataBodyAt c cl g d ph)

/-- (D12') **No payload outside the body before the first open**: at `first` the body holds the generation's first
open's `γdb` whole, so a payload's half beside it is refuted. (liveinst T2, 2026-12-10, ledger "D12′ per open": `ren j`
holds its own open's names, `DataO`, no longer the generation's.) -/
theorem dataBody_noPayload (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (p : backend.Data × backend.Data) :
    dataBodyAt c cl g d .first ∗ ghostVar g.γdb (1 : Qp).half p ⊢ False := by
  have hq : ∀ (p1 p2 : backend.Data × backend.Data), ghostVar (GF := GF) g.γdb 1 p1 ∗ ghostVar g.γdb (1 : Qp).half p2 ⊢ False := by
    intro p1 p2
    iintro ⟨H1, H2⟩
    ihave %h := ghostVar_valid_2 g.γdb p1 1 p2 (1 : Qp).half $$ H1 H2
    exfalso
    have h1 := h.1
    rw [Qp.le_iff] at h1
    simp only [Qp.val_add, Qp.val_half, Qp.val_one] at h1
    grind
  simp only [dataBodyAt]
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, -, -, -, -, -, -, -, %p1, H1, -⟩ | HL), H2⟩
  · iapply hq p1 p $$ [$H1 $H2]
  · unfold dataFirstLeft
    icases HL with ⟨%blank, %jd, %js, %hs, %b, -, -, -, -, -, -, -, -, -, -, -, -, %p1, H1, -⟩
    iapply hq p1 p $$ [$H1 $H2]

/-- ((P), H7-d11 2026-12-09) **Code's side at code's row state `x`, at the whole call permission** (`dataCodeF`'s first
arm, its `∃ x` opened), so that the first start's code rows (`btfFx0`'s `R0`) can be stated at the row `γdr` names. -/
def dataCodeFx (c : DataN) (g : DataG) (d : DataAbs) (x : Ino × DirCl × DataSub × backend.Data) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Ino), dataView g (.first, J, i0) ∗ osPathS c.R c.dd (DFrac.own 1) jd ∗
      osCallPerm (callKey c.R c.dd) 1 ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
      ⌜dataJsTouchOnly x ∧ x.1 = jd ∧ DataSub.snapMade x.2.2.1 = false⌝ ∗ ghostVar g.γdr (1 : Qp).half x ∗ dataRowC x)

/-- (#92 item 4 gap 4, proving-2 #92 7577419314 (C), definition only) **Code's side of a data store booted from a
`member/snap` a crashed first start left** (`dataFirstLeft`'s; `dataCodeF`'s second arm): as `dataCodeFx` but, in place
of the whole call permission and the directories' claims, the durable spine `member/snap` (as `compLeft_split`'s spine
arm gives it) and some share of the call permission (`dataSnapCall`'s: the other shares are the raw snapshot
directory's). No `Mkdir` runs there (both directories exist); no step from it is proved yet (`bootFirstG.touchM.law`'s
and `bootFirstG.snap.law`'s spine cases, SCAFFOLD). (D6 arm 3, d26b × bss 2026-12-11, hSS's placement) With the
snapshot directory's prefix handle `snapDirPre` at the data store's images and removal facts, which `dataBootF_snapLeft`
allocates (`snapDirRaw_alloc`): the spine case's `bootstrapSnapshot` takes it (`.restart`'s `snapDirPre ∨ snapDirInvH`).
On code's side, not in the body: it holds an invariant, and the body is timeless. (T2, E #92 7610309490; ½ split by the
lead 2026-12-11, mirroring the first arm's `dataRowC`) Code's half of the data directory's and `member`'s claims beside
the spine (`.except [member]`, `.except [snap]`, as the idle's arm 2 holds them: the two `TouchDirAll`s take them),
with what a crashed start left at their probe names `.touch` (`tmpEnt`) and their name shapes (`namesIn`, what
`dataHalfKA` keeps), the file system's invariants and the first open's token, as `dataCodeFxE` for the first arm; the
leftover body holds the other halves (`dataLeftHalves`). -/
def dataCodeFS (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Ino), dataView g (.first, J, i0) ∗ osPathS c.R c.dd (DFrac.own 1) jd ∗
      (∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js) ∗ (∃ q : Qp, osCallPerm (callKey c.R c.dd) q) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
      snapDirPre (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
      osInv ∗ osAboveInv ∗ token g.γfo ∗
      ∃ (jm : Ino) (hd hm : NamesH), ⌜namesIn hd [go!".touch", go!"member"] ∧ namesIn hm [go!".touch", go!"snap"]⌝ ∗
        osSpineDur jd [go!"member"] jm ∗ osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗ WalFs.tmpEnt (hd.cur !! go!".touch") ∗
        osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗ WalFs.tmpEnt (hm.cur !! go!".touch"))

/-- `member`'s probe name `.touch`, as a row's claims on it have it (a crash keeping every entry); nothing without
`member`. -/
def dataSubTouch : DataSub → Option Node
  | some (jm, cm, _) => cm.val jm (fun _ => True) go!".touch"
  | none => none

/-- (P15 (ii) and P19, #92 7608654309, 7608713869, approved by E) **What code's side at `first` carries besides
`dataCodeFx`**: (P23, approved by E, #92 7609028534) the file system's invariants `osInv ∗ osAboveInv` (what the two
`TouchDirAll`s take; `dataBootF` gets them from the boot's disk), the first open's token and its saved certificate and output predicates at the client's `cl.IC`/`cl.Out`
(`dataBootF` allocates them; the open, `hOpen`, takes them), and whatever a crashed first start left at the probe
names `.touch` of the data directory and of `member` (at the row state `x`; nothing, or a regular file given whole:
`IsDirWriteable`'s `WriteFile` then `Remove`, client/pkg/fileutil/fileutil.go:36-45), which the two `TouchDirAll`s
take (`hTD`, `hTM`). -/
def dataCodeFxE (cl : DataCl GF) (g : DataG) (x : Ino × DirCl × DataSub × backend.Data) : IProp GF :=
  iprop(osInv ∗ osAboveInv ∗ token g.γfo ∗
    WalFs.tmpEnt (x.2.1.val x.1 (fun _ => True) go!".touch") ∗
    WalFs.tmpEnt (dataSubTouch x.2.2.1))

/-- (H7-d11, 2026-12-09; P-C6, for `compK.dir`'s `.fresh` arm) **Code's side of a data store allocated at `first`**
(`dataBootF`'s client output, `memBootFK.law`'s `DcF`): what the first `NewServer`'s data steps take, the halves the
store's body does not hold: the abstract state's half at `d` (`dataStore_nest`'s, D6; at the state the crash left,
a leftover backend included: H7-d11 2026-12-09, `dataBootF` general in `d`, was `DataAbs.empty`), the view's half
at `first` (D9), the data directory's path at the root `jd` and its whole call permission (`compFirstRows`' data rows;
`bootstrap`'s `Mkdir`s of `member` and `member/snap` and the backend's open go through them), half of the backend
file's one-shot `g.γk` unshot (the main tree's `dataDbRow` split: the open's commit joins and shoots it) and half of the
first start's row state `g.γdr` at `jd` (code's half, the lender state of the lent updates on the data directory's
claims, as `bootstrapContractK`'s pre; `dataJsTouchOnly`, as `MemberSlotAlloc`'s), with code's half of the
directories' claims at that state (`dataRowC`, snap-lend R1). (#92 item 4 gap 4, proving-2 #92 7577419314 (C)) Or, at a
boot from a `member/snap` a crashed first start left, `dataCodeFS` (the spine and a share of the permission). The body's `dataDirs` holds the
other half of `γdr`; `dataDbFirst` the other half of `γk` from `dataBootF`'s proof on (today whole: halved with it).
(P15 (ii), P19, approved by E, #92 7608654309, 7608713869) The first arm carries `dataCodeFxE` at the client `cl`: the
first open's token and saved predicates (were `dataBootF`'s separate outputs) and the leftover probe files (were
dropped). -/
def dataCodeF (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop((∃ x : Ino × DirCl × DataSub × backend.Data, dataCodeFx c g d x ∗ dataCodeFxE cl g x) ∨ dataCodeFS c cl g d)

theorem dataCodeF_x (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataCodeF (GF := GF) c cl g d ⊣⊢
      (∃ x : Ino × DirCl × DataSub × backend.Data, dataCodeFx (GF := GF) c g d x ∗ dataCodeFxE cl g x) ∨
        dataCodeFS (GF := GF) c cl g d := by
  unfold dataCodeF; exact .rfl

/-- Code's side at the whole call permission is `dataCodeF`'s first arm. -/
theorem dataCodeF_one (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs)
    (x : Ino × DirCl × DataSub × backend.Data) :
    dataCodeFx (GF := GF) c g d x ∗ dataCodeFxE cl g x ⊢ dataCodeF (GF := GF) c cl g d := by
  unfold dataCodeF
  iintro H; ileft; iexists x; iexact H

end rows2b

/-! ## Masks -/

/-- **The component's invariant's namespace** (the store invariant, on hold): disjoint from the file extension's,
the WAL's, the backend's commit invariant's, the snapshot directory's and the keep slot's (R1's condition). -/
def dataN : Namespace := nroot.@"robustData"

theorem dataN_osN : (↑dataN : CoPset) ## ↑Fs.osN := by
  unfold dataN Fs.osN; exact ndot_ne_disjoint nroot (by decide)

theorem dataN_osShN : (↑dataN : CoPset) ## ↑Fs.osShN := by
  unfold dataN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)

theorem dataN_walN : (↑dataN : CoPset) ## ↑WalFs.walN := by
  unfold dataN WalFs.walN; exact ndot_ne_disjoint nroot (by decide)

theorem dataN_snapDirN : (↑dataN : CoPset) ## ↑snapDirN := by
  unfold dataN snapDirN; exact ndot_ne_disjoint nroot (by decide)

theorem dataN_srvKeepN : (↑dataN : CoPset) ## ↑srvKeepN := by
  unfold dataN srvKeepN; exact ndot_ne_disjoint nroot (by decide)

theorem dataN_walLentN : (↑dataN : CoPset) ## ↑walLentN := by
  unfold dataN walLentN; exact ndot_ne_disjoint nroot (by decide)

theorem dataN_cmtN : (↑dataN : CoPset) ## ↑cmtN := by
  unfold dataN cmtN bN
  exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))

theorem dataN_dataHN : (↑dataN : CoPset) ## ↑dataHN := by
  unfold dataN dataHN; exact ndot_ne_disjoint nroot (by decide)

theorem dataN_dbNs (p : GoString) : (↑dataN : CoPset) ## ↑(dbNs p) := by
  unfold dataN dbNs
  exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))

/-! ## Timelessness (R1's condition on the body) -/

section timeless
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

instance dataFresh_timeless (γf : GName) (q : Qp) (b : DbFresh) : Timeless (dataFresh (GF := GF) γf q b) := by
  unfold dataFresh; infer_instance

instance dataBorn_timeless (γf : GName) : Timeless (dataBorn (GF := GF) γf) := by
  unfold dataBorn; infer_instance

instance dataPin_timeless {A : Type} [Pos.Countable A] (γp : GName) (x : A) : Timeless (dataPin (GF := GF) γp x) := by
  unfold dataPin; infer_instance

instance dataPinNone_timeless (A : Type) [Pos.Countable A] (γp : GName) :
    Timeless (dataPinNone (GF := GF) A γp) := by
  unfold dataPinNone; infer_instance

instance dataDbName_timeless (J i0 : Ino) : Timeless (dataDbName (GF := GF) J i0) := by
  unfold dataDbName nameCrash; infer_instance

instance dataDbNameW_timeless (J i0 : Ino) : Timeless (dataDbNameW (GF := GF) J i0) := by
  unfold dataDbNameW nameCrash; infer_instance

instance dataBkROpen_timeless (g : DataG) (o : DataO) (i0 : Ino) (γo : GName) : Timeless (dataBkROpen (GF := GF) g o i0 γo) := by
  unfold dataBkROpen; infer_instance

instance dataRenName_timeless (J i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) :
    Timeless (dataRenName (GF := GF) J i0 is xr er) := by
  unfold dataRenName nameCrash; infer_instance

instance dataView_timeless (g : DataG) (v : DataView) : Timeless (dataView (GF := GF) g v) := by
  unfold dataView; infer_instance

instance dataDbNameV_timeless (g : DataG) (ph : DataPh) (J i0 : Ino) : Timeless (dataDbNameV (GF := GF) g ph J i0) := by
  unfold dataDbNameV; infer_instance

instance dataRenNameV_timeless (g : DataG) (j : w64) (J i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) :
    Timeless (dataRenNameV (GF := GF) g j J i0 is xr er) := by
  unfold dataRenNameV; infer_instance

instance dataLiveNameV_timeless (g : DataG) (j : w64) (m : DataO) (J i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) :
    Timeless (dataLiveNameV (GF := GF) g j m J i0 is xr er) := by
  unfold dataLiveNameV; infer_instance

instance dataBkOpen_timeless (g : DataG) (o : DataO) (i0 : Ino) : Timeless (dataBkOpen (GF := GF) g o i0) := by
  unfold dataBkOpen; infer_instance

instance dataSnapsB_timeless (c : DataN) (g : DataG) (made : Bool) :
    Timeless (dataSnapsB (GF := GF) c g made) := by
  unfold dataSnapsB; cases made <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance

instance dataSnapsW_timeless (c : DataN) (g : DataG) (w made : Bool) :
    Timeless (dataSnapsW (GF := GF) c g w made) := by
  unfold dataSnapsW dataPinQ; cases w
  · simp only [Bool.false_eq_true, ite_false]; infer_instance
  · simp only [ite_true]; infer_instance

instance dataSubRowA_timeless (e : Bool) (q qs : Qp) (ms : DataSub) : Timeless (dataSubRowA (GF := GF) e q qs ms) := by
  unfold dataSubRowA DirCl.own
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> try cases e
  all_goals (simp only [Bool.false_eq_true, ite_false, ite_true]; infer_instance)

instance dataDirs_timeless (c : DataN) (g : DataG) (e blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : Timeless (dataDirs (GF := GF) c g e blank jd cd ms n Dd) := by
  unfold dataDirs DirCl.own; infer_instance

instance dataDirsF_timeless (c : DataN) (g : DataG) (w blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : Timeless (dataDirsF (GF := GF) c g w blank jd cd ms n Dd) := by
  unfold dataDirsF dataSubRowF
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · unfold DirCl.own; infer_instance
  · rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> unfold dataSubClaims DirCl.own <;> infer_instance

theorem osSpineDur_timeless (j : Ino) (cs : List GoString) (j' : Ino) : Timeless (osSpineDur (GF := GF) j cs j') := by
  induction cs generalizing j with
  | nil => unfold osSpineDur; infer_instance
  | cons x cs ih =>
    unfold osSpineDur nameCrash
    haveI := fun J => ih J
    infer_instance

instance (j : Ino) (cs : List GoString) (j' : Ino) : Timeless (osSpineDur (GF := GF) j cs j') :=
  osSpineDur_timeless j cs j'

instance dataLeftHalves_timeless (jd : Ino) : Timeless (dataLeftHalves (GF := GF) jd) := by
  unfold dataLeftHalves; infer_instance

/-- (D8) A durable spine is a spine at `discard` (the path's rows, without the crash promises). -/
theorem osSpineDur_spine (j : Ino) (cs : List GoString) (j' : Ino) :
    osSpineDur (GF := GF) j cs j' ⊢ osSpine j cs DFrac.discard j' := by
  induction cs generalizing j with
  | nil => simp only [osSpineDur, osSpine]; exact .rfl
  | cons x cs ih =>
    simp only [osSpineDur, osSpine]
    iintro ⟨%h, %J, Hn, %hc, -, Hs⟩
    iexists h, J
    iframe Hn
    isplitr; · ipureintro; exact hc
    iapply ih
    iexact Hs

/-! ### `dbKeepF`'s pieces, by cases on the file state -/

instance dbGoodI_timelessR (blank : Bool) (m : OsMeta) (f : OsFile) :
    Timeless (dbGoodI (G := hG.goose_globalGS) (L := hG.goose_localGS) blank m f) := by
  unfold dbGoodI; infer_instance

instance dbStOk_timelessR (blank : Bool) (s : CState) :
    Timeless (dbStOk (G := hG.goose_globalGS) (L := hG.goose_localGS) blank s) := by
  rcases s with _ | ⟨i, x⟩ <;> unfold dbStOk <;> infer_instance

instance thrResS_timelessR (s : CState) : Timeless (thrResS (L := hG.goose_localGS) s) := by
  rcases s with _ | ⟨i, x⟩
  · unfold thrResS; infer_instance
  · unfold thrResS thrBytes
    rcases x with ⟨m, bs, fz, tk, busy⟩
    cases busy <;> simp only <;> infer_instance

instance dbIdle_timelessR (blank : Bool) (D : bbolt.Data) (s : CState) :
    Timeless (dbIdle (G := hG.goose_globalGS) (L := hG.goose_localGS) blank D s) := by
  rcases s with _ | ⟨i, x⟩ <;> unfold dbIdle <;> infer_instance

instance dbKeepF_timelessR (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) :
    Timeless (dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank D) := by
  unfold dbKeepF; infer_instance

instance dbIdleS_timelessR (blank : Bool) (D : bbolt.Data) (s : CState) :
    Timeless (dbIdleS (G := hG.goose_globalGS) (L := hG.goose_localGS) blank D s) := by
  rcases s with _ | ⟨i, x⟩ <;> unfold dbIdleS <;> infer_instance

instance dbKeepFS_timelessR (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) :
    Timeless (dbKeepFS (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank D) := by
  unfold dbKeepFS; infer_instance

/-- **The `db` row before the open is timeless**: `dbKeepF`'s crash-aware file resources (`invResS`, `thrResS`,
`dbIdle`: ghost state and points-to facts of the file extension). -/
instance dataDbFirst_timeless (c : DataN) (g : DataG) (blank : Bool) (ms : DataSub) (n : Nat) (Dd : backend.Data) :
    Timeless (dataDbFirst (GF := GF) c g blank ms n Dd) := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataDbFirst]
  · infer_instance
  · infer_instance
  · infer_instance

instance dbKeepFSX_timelessR (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) :
    Timeless (dbKeepFSX (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs n blank D) := by
  unfold dbKeepFSX; infer_instance

instance dataDbFirstF_timeless (w : Bool) (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl)
    (ms : DataSub) (n : Nat) (Dd : backend.Data) :
    Timeless (dataDbFirstF (GF := GF) w c g blank jd cd ms n Dd) := by
  rcases w with _ | _
  · exact dataDbFirst_timeless (GF := GF) c g blank ms n Dd
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · exact dataDbFirst_timeless (GF := GF) c g blank none n Dd
  · exact dataDbFirst_timeless (GF := GF) c g blank (some (jm, cm, none)) n Dd
  · unfold dataDbFirstF; infer_instance

instance dataDbOpened_timeless (c : DataN) (g : DataG) (ms : DataSub) (n : Nat) (i0 : Ino) (D : backend.Data) :
    Timeless (dataDbOpened (GF := GF) c g ms n i0 D) := by
  unfold dataDbOpened
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> infer_instance

/-- (M′'s lend) A path's spine is timeless (ghost claims and pure facts). -/
theorem dataSpine_timeless : ∀ (cs : List GoString) (j0 : Ino) (dq : DFrac) (j : Ino),
    Timeless (osSpine (GF := GF) j0 cs dq j)
  | [], j0, dq, j => by rw [osSpine_nil]; infer_instance
  | c :: cs, j0, dq, j => by
    rw [osSpine_cons]
    haveI := fun J => dataSpine_timeless cs J dq j
    infer_instance

instance dataPathS_timeless (R : Roots) (p : GoString) (dq : DFrac) (j : Ino) :
    Timeless (osPathS (GF := GF) R p dq j) := by
  unfold osPathS
  haveI := fun j0 cs => dataSpine_timeless (GF := GF) cs j0 dq j
  infer_instance

instance dataLend_timeless (c : DataN) (cl : DataCl GF) (g : DataG) (j : w64) (Js : Ino) (Dj : backend.Data) :
    Timeless (dataLend (GF := GF) c cl g j Js Dj) := by
  haveI := cl.hImgT
  unfold dataLend nameCrash bbolt.fileHoldsMDurS dataImgG; infer_instance


instance dataRenRec_timeless (c : DataN) (cl : DataCl GF) (g : DataG) (jr : w64) (is : Ino) (Ds : backend.Data)
    (xr : Nat) (er : Fs.LogEntry) (j : w64) (Js : Ino) : Timeless (dataRenRec (GF := GF) c cl g jr is Ds xr er j Js) := by
  haveI := cl.hImgT
  unfold dataRenRec nameCrash dataImgG; infer_instance

instance dataFloorLR_timeless (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (j : w64) (is : Ino)
    (Ds : backend.Data) (xr : Nat) (er : Fs.LogEntry) : Timeless (dataFloorLR (GF := GF) c cl g x j is Ds xr er) := by
  haveI := fun Js => dataRenRec_timeless (GF := GF) c cl g j is Ds xr er j Js
  unfold dataFloorLR; infer_instance

instance noRec_timeless (j : w64) (Js : Ino) : Timeless (noRec (GF := GF) j Js) := by
  unfold noRec; infer_instance

instance dataFloorT_timeless (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (Rc : w64 → Ino → IProp GF)
    [∀ j Js, Timeless (Rc j Js)] : Timeless (dataFloorT (GF := GF) c cl g x Rc) := by
  unfold dataFloorT dataTakeRev dataTakeFree; infer_instance

/-- The closed backend's durable file (`fileHoldsMDur`: the file extension's points-to facts). -/
instance dataBkClosed_timeless (g : DataG) (o : DataO) (cl : DataCl GF) (i0 : Ino) (Dn : backend.Data) :
    Timeless (dataBkClosed (GF := GF) g o cl i0 Dn) := by
  haveI := cl.hKBt Dn Dn
  unfold dataBkClosed bbolt.fileHoldsMDurS; infer_instance

/-- **The body is timeless in every sub-state** (R1's condition for the store invariant's content; P4). -/
instance dataBkRun_timeless (c : DataN) (cl : DataCl GF) (g : DataG) (o : Bool) (n : DataO) (i0 : Ino) (Dl Dc : backend.Data) :
    Timeless (dataBkRun (GF := GF) c cl g o n i0 Dl Dc) := by
  unfold dataBkRun; cases o <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance

instance dataSnapDbIdleH_timeless (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    Timeless (dataSnapDbIdleH (GF := GF) hs blank o) := by
  unfold dataSnapDbIdleH; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dataFirstLeft_timeless (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    Timeless (dataFirstLeft (GF := GF) c cl g d) := by
  haveI := fun made => dataSnapsB_timeless (GF := GF) c g made
  haveI := fun w made => dataSnapsW_timeless (GF := GF) c g w made
  haveI := fun j cs j' => osSpineDur_timeless (GF := GF) j cs j'
  haveI := fun b => dataFirstLife_timeless (GF := GF) cl g d b
  unfold dataFirstLeft; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dataBodyAt_timeless (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : DataPh) :
    Timeless (dataBodyAt (GF := GF) c cl g d ph) := by
  haveI := fun o n i0 Dl Dc => dataBkRun_timeless (GF := GF) c cl g o n i0 Dl Dc
  haveI := fun ms n i0 D => dataDbOpened_timeless (GF := GF) c g ms n i0 D
  haveI := fun o i0 => dataBkOpen_timeless (GF := GF) g o i0
  haveI := fun o i0 γo => dataBkROpen_timeless (GF := GF) g o i0 γo
  haveI := fun J i0 is => dataRenName_timeless (GF := GF) J i0 is
  haveI := cl.hKBt
  haveI := fun J i0 => dataDbName_timeless (GF := GF) J i0
  haveI := fun ph J i0 => dataDbNameV_timeless (GF := GF) g ph J i0
  haveI := fun j J i0 is => dataRenNameV_timeless (GF := GF) g j J i0 is
  haveI := fun j m J i0 is => dataLiveNameV_timeless (GF := GF) g j m J i0 is
  haveI := fun o Dl Dc => dataKB_timeless (GF := GF) o cl Dl Dc
  haveI := fun made => dataSnapsB_timeless (GF := GF) c g made
  haveI := fun w made => dataSnapsW_timeless (GF := GF) c g w made
  haveI := fun e blank jd cd ms n Dd => dataDirs_timeless (GF := GF) c g e blank jd cd ms n Dd
  haveI := fun w blank jd cd ms n Dd => dataDirsF_timeless (GF := GF) c g w blank jd cd ms n Dd
  haveI := fun j cs j' => osSpineDur_timeless (GF := GF) j cs j'
  haveI := fun blank ms n Dd => dataDbFirst_timeless (GF := GF) c g blank ms n Dd
  haveI := fun w blank jd cd ms n Dd => dataDbFirstF_timeless (GF := GF) w c g blank jd cd ms n Dd
  haveI := dataKBLeft_timeless (GF := GF) cl d
  haveI := fun b => dataFirstLife_timeless (GF := GF) cl g d b
  haveI := dataFirstLeft_timeless (GF := GF) c cl g d
  rcases ph with _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ <;> simp only [dataBodyAt] <;> infer_instance

/-- ((C), H7-d11 2026-12-09) **At no backend and nothing pending, the lifecycle is `absent`**: every sub-state but
`first` ties a backend (`dataDbTie`, `ren`'s `d.db = some Dn`), and `first` at rest ties `absent` (`freshTie` at
`db = none`; the removal window has its backend pending). With the body's half, a half of the lifecycle at `b` is at
`absent`: what `wal.Discard`'s payload update reads after the removal (`dataDiscardUpd`). -/
theorem dataBody_absent (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : DataPh) (b : DbFresh)
    (hdb : d.db = none) (hp : d.pend = none) :
    dataBodyAt c cl g d ph ∗ dataFresh c.γf (1 : Qp).half b ⊢ ⌜b = .absent⌝ := by
  cases ph with
  | first =>
    simp only [dataBodyAt]
    iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %b0, %w, -, Hfr, Hl, -⟩ |
      HL), Hf⟩
    rotate_left
    · unfold dataFirstLeft
      icases HL with ⟨%blank, %jd, %js, %hs, %b0, -, Hfr, Hl, -⟩
      unfold dataFresh
      icases dghostVar_agree c.γf _ _ _ _ $$ Hfr Hf with %he
      simp only [Option.some.injEq] at he
      subst he
      unfold dataFirstLife
      icases Hl with (⟨%hf, -⟩ | ⟨%D, %hw, -⟩)
      · ipureintro
        cases b0 with
        | absent => rfl
        | stage D => have := hf.1; simp [hdb] at this
      · ipureintro; exfalso; rw [hw.2.1] at hp; cases hp
    unfold dataFresh
    icases dghostVar_agree c.γf _ _ _ _ $$ Hfr Hf with %he
    simp only [Option.some.injEq] at he
    subst he
    unfold dataFirstLife
    icases Hl with (⟨%hf, -⟩ | ⟨%D, %hw, -⟩)
    · ipureintro
      cases b0 with
      | absent => rfl
      | stage D => have := hf.1; simp [hdb] at this
    · ipureintro; exfalso; rw [hw.2.1] at hp; cases hp
  | opened =>
    simp only [dataBodyAt]
    iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b0, %x, %htie, -⟩, -⟩
    ipureintro; exfalso; have := htie.1.1; rw [hdb] at this; cases this
  | moved =>
    simp only [dataBodyAt]
    iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b0, %x, %htie, -⟩, -⟩
    ipureintro; exfalso; have := htie.1.1; rw [hdb] at this; cases this
  | run o =>
    simp only [dataBodyAt]
    iintro ⟨⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, %htie, -⟩, -⟩
    ipureintro; exfalso; have := htie.1.1; rw [hdb] at this; cases this
  | ropen γo n =>
    simp only [dataBodyAt]
    iintro ⟨⟨%jd, %J, %i0, %Dl, %Dc, %x, %htie, -⟩, -⟩
    ipureintro; exfalso; have := htie.1.1; rw [hdb] at this; cases this
  | ren j =>
    simp only [dataBodyAt]
    iintro ⟨⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, %htie, -⟩, -⟩
    ipureintro; exfalso; have := htie.1; rw [hdb] at this; cases this
  | live j dur m =>
    cases dur
    · simp only [dataBodyAt]
      iintro ⟨⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %n, %htie, -⟩, -⟩
      ipureintro; exfalso; have := htie.1; rw [hdb] at this; cases this
    · simp only [dataBodyAt]
      iintro ⟨⟨%jd, %J, %is, %Ds, %x, %htie, -⟩, -⟩
      ipureintro; exfalso; have := htie.1; rw [hdb] at this; cases this

/-- (hKBnone, E #84 7591413896) **At no backend and nothing pending, the client's owner side lent**: the lifecycle's
`dataKBLeft` at rest holds `cl.KBown` (its empty arm); an update that borrows it and gives it back runs on the body (the
member invariant's tie re-armed at `wal.Discard`, `dataDiscardUpd`). -/
theorem dataFirstLife_own (cl : DataCl GF) (g : DataG) (d : DataAbs) (b : DbFresh) (Q : IProp GF)
    (hdb : d.db = none) (hp : d.pend = none) :
    dataFirstLife cl g d b ∗ (cl.KBown -∗ |==> (Q ∗ cl.KBown)) ⊢ |==> (dataFirstLife cl g d b ∗ Q) := by
  unfold dataFirstLife
  iintro ⟨(⟨%hf, HKL, Ht⟩ | ⟨%D, %hw, -, -⟩), Hu⟩
  · imod dataKBLeftU_own cl g d Q hdb $$ [HKL Hu] with ⟨HKL, HQ⟩
    · iframe HKL Hu
    imodintro
    iframe HQ
    ileft
    iframe Ht HKL
    ipureintro; exact hf
  · iexfalso; ipureintro; rw [hw.2.1] at hp; cases hp

theorem dataBody_absent_own (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : DataPh) (Q : IProp GF)
    (hdb : d.db = none) (hp : d.pend = none) :
    dataBodyAt c cl g d ph ∗ (cl.KBown -∗ |==> (Q ∗ cl.KBown)) ⊢ |==> (dataBodyAt c cl g d ph ∗ Q) := by
  cases ph with
  | first =>
    simp only [dataBodyAt]
    iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %b0, %w, %htie, Hfr, Hl, Hr⟩ | HL), Hu⟩
    · imod dataFirstLife_own cl g d b0 Q hdb hp $$ [Hl Hu] with ⟨Hl, HQ⟩
      · iframe Hl Hu
      imodintro
      iframe HQ
      ileft
      iexists blank, jd, cd, ms, n, Dd, b0, w
      isplitr; · ipureintro; exact htie
      iframe Hfr Hl Hr
    · unfold dataFirstLeft
      icases HL with ⟨%blank, %jd, %js, %hs, %b0, %hpu, Hfr, Hl, Hr⟩
      imod dataFirstLife_own cl g d b0 Q hdb hp $$ [Hl Hu] with ⟨Hl, HQ⟩
      · iframe Hl Hu
      imodintro
      iframe HQ
      iright
      iexists blank, jd, js, hs, b0
      isplitr; · ipureintro; exact hpu
      iframe Hfr Hl Hr
  | opened =>
    simp only [dataBodyAt]
    iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b0, %x, %htie, -⟩, -⟩
    iexfalso; ipureintro; have := htie.1.1; rw [hdb] at this; cases this
  | moved =>
    simp only [dataBodyAt]
    iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b0, %x, %htie, -⟩, -⟩
    iexfalso; ipureintro; have := htie.1.1; rw [hdb] at this; cases this
  | run o =>
    simp only [dataBodyAt]
    iintro ⟨⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, %htie, -⟩, -⟩
    iexfalso; ipureintro; have := htie.1.1; rw [hdb] at this; cases this
  | ropen γo n =>
    simp only [dataBodyAt]
    iintro ⟨⟨%jd, %J, %i0, %Dl, %Dc, %x, %htie, -⟩, -⟩
    iexfalso; ipureintro; have := htie.1.1; rw [hdb] at this; cases this
  | ren j =>
    simp only [dataBodyAt]
    iintro ⟨⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, %htie, -⟩, -⟩
    iexfalso; ipureintro; have := htie.1; rw [hdb] at this; cases this
  | live j dur m =>
    cases dur
    · simp only [dataBodyAt]
      iintro ⟨⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %n, %htie, -⟩, -⟩
      iexfalso; ipureintro; have := htie.1; rw [hdb] at this; cases this
    · simp only [dataBodyAt]
      iintro ⟨⟨%jd, %J, %is, %Ds, %x, %htie, -⟩, -⟩
      iexfalso; ipureintro; have := htie.1; rw [hdb] at this; cases this

end timeless

/-! ## The store (P4) -/

section store
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The data store of a generation** (P4, the H7 lead's decision 2026-12-09): the invariant over the timeless body
(or, after the generation's crash, its token `γt`), and the persistent handles (`dataH`), whose invariants the body
names through pins. -/
def isDataStore (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) : IProp GF :=
  iprop(inv dataN iprop(dataRep c cl g ∨ (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token γt)) ∗
    dataH c cl g)

instance isDataStore_persistent (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) :
    Persistent (isDataStore (GF := GF) c cl g γt) := by
  unfold isDataStore; infer_instance

instance dataRep_timeless (c : DataN) (cl : DataCl GF) (g : DataG) : Timeless (dataRep (GF := GF) c cl g) := by
  unfold dataRep; infer_instance

open Iris.ProgramLogic Iris.Std in
/-- (D6, 2026-12-09) **Nesting at an `os` step** (`walStore_nest` for the data store, R1's shape): the store opened with
the token the `os` step's opening lends, the client's update over the abstract state's half `g.γa` opened inside with
the same token (returned at once), both closed at the step's abort or commit; the body at the client's states `wa x`
(abort) and `wb x o` (commit) is what the `os` step's resources rebuild (`hRep`). -/
theorem dataStore_nest {X Y A : Type} (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (wa : X → DataAbs) (wb : X → A → DataAbs) (Qc : X → A → IProp GF) (Mc M : CoPset)
    (αos : Y → IProp GF) (βos : Y → A → IProp GF)
    (hNc : (↑dataN : CoPset) ⊆ M) (hMc : Mc ⊆ M \ ↑dataN)
    (hRep : ∀ x, (∃ ph : DataPh, dataBodyAt (GF := GF) c cl g (wa x) ph) ⊢
      ∃ y, αos y ∗ ((αos y -∗ ∃ ph : DataPh, dataBodyAt c cl g (wa x) ph) ∧
        (∀ o, βos y o -∗ ∃ ph : DataPh, dataBodyAt c cl g (wb x o) ph))) :
    ⊢ isDataStore c cl g γt -∗
      osAUncX (L := hG.goose_localGS) (fun x => ghostVar g.γa (1 : Qp).half (wa x))
        (fun x o => ghostVar g.γa (1 : Qp).half (wb x o)) Qc Mc -∗
      osAUncX (L := hG.goose_localGS) αos βos (fun _ o => iprop(∃ x, Qc x o)) M := by
  iintro #Hs Hc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, -⟩
  iapply osAUncX_coiter αos βos (fun _ o => iprop(∃ x, Qc x o))
    (osAUncX (L := hG.goose_localGS) (fun x => ghostVar g.γa (1 : Qp).half (wa x))
      (fun x o => ghostVar g.γa (1 : Qp).half (wb x o)) Qc Mc) M $$ [] Hc
  iintro !> Hc
  unfold osAUncXPre
  iintro Hnc
  imod inv_acc hNc $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%c0, Hw, Hrep⟩
  imod (fupd_mask_subseteq hMc) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ Mc $$ Hc
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Hα Hw with %hc
  subst hc
  icases hRep x $$ Hrep with ⟨%y, Hos, Hback⟩
  imodintro
  iexists y
  iframe Hos Hnc
  isplit
  · iintro Hos
    icases Hback with ⟨Hb, -⟩
    ihave Hrep := Hb $$ Hos
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hc
    imod Hmc with -
    imod Hclose $$ [Hw Hrep] with -
    · inext; ileft; iunfold dataRep; iexists (wa x); iframe Hw Hrep
    imodintro
    iexact Hc
  · iintro %o Hβ
    icases Hback with ⟨-, Hf⟩
    ihave Hrep := Hf $$ %o Hβ
    imod ghostVar_update_halves (wb x o) g.γa _ _ $$ Hα Hw with ⟨Hα, Hw⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %o Hα with HQ
    imod Hmc with -
    imod Hclose $$ [Hw Hrep] with -
    · inext; ileft; iunfold dataRep; iexists (wb x o); iframe Hw Hrep
    imodintro
    iexists x
    iexact HQ

end store

/-! ## The `db` row's crash, keeping its data (2(i)) -/

section dbcrash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The backend file `i` left durable at the data `D`**: `dbLeftK`'s second arm at a given `D` (settled, at `∅` or
the meta bucket alone; or, at `blank = true`, any durable image, settled after the crash: D1b, 2026-12-09,
`fileHoldsMDurS`, which `dataBkLeft` holds and a crash leaves, until then `fileHoldsMDur`, which loses it). -/
def dataDbLeftAt (L : GooseLocalGS GF) (i : Ino) (blank : Bool) (D : bbolt.Data) : IProp GF :=
  iprop((bbolt.fileHoldsMDurC (hG := ⟨G, L⟩) i D ∗
      ⌜D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅⌝) ∨
    (⌜blank = true⌝ ∗ bbolt.fileHoldsMDurS (hG := ⟨G, L⟩) i D))

theorem dataDbLeftAt_K (L : GooseLocalGS GF) (i : Ino) (blank : Bool) (D : bbolt.Data) :
    dataDbLeftAt L i blank D ⊢ dbLeftK (hG := ⟨G, L⟩) i blank := by
  unfold dataDbLeftAt dbLeftK
  iintro H
  iright; iexists D
  icases H with (H | ⟨%hb, H⟩)
  · ileft; iexact H
  · iright
    isplitr; · ipureintro; exact hb
    unfold bbolt.fileHoldsMDurS bbolt.fileHoldsMDur
    icases H with ⟨%m, %bs, Hm, Hb, %h, Hr⟩
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := h
    iexists m, bs
    iframe Hm Hb Hr
    ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩

/-- (window) **`dbKeepF_crashD`'s body, at the file `i` the row's state names** (`dbKeepFAt`). -/
theorem dbKeepFAt_crashD (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (js : Ino) (blank : Bool) (Dk : bbolt.Data) (i : Ino)
    (hent : V'.now.entry js go!"db" = some (.file i)) (hi : i ∉ D) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗ dbKeepFAt (L := L) i blank Dk -∗
      ((⌜Dk = ∅⌝ ∗ bbolt.fileInitC (hG := ⟨G, L'⟩) i) ∨ dataDbLeftAt L' i blank Dk) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  iintro Hr Hk
  iunfold dbKeepFAt at Hk
  icases Hk with ⟨%γk, %s, -, Hs, -, %hsi, -, -, -, Hidle⟩
  rcases s with _ | ⟨i', x⟩
  · cases hsi
  cases hsi
  dsimp only [invResS]
  icases Hs with ⟨Hm, Hb⟩
  icases (invBytes_runs (L := L) i x).1 $$ Hb with Hb
  icases metaRes_take Q L L' D tt V' i hi x $$ Hr Hm Hb with ⟨%fo, %hfo, Hf, Hr, -, -⟩
  obtain ⟨hfc, hnm, hseen⟩ := hfo
  obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hnm ⟨js, go!"db", hent⟩)
  iframe Hr
  unfold osFileStartO osFileStart
  icases Hf with ⟨Hm', Hb'⟩
  have hfs : f.size = f.contents.length := by simp [OsFile.contents]
  dsimp only [dbIdle]
  icases Hidle with ⟨%m, %bs, %hx, (%hini | ⟨%hm, Hrc, %hst⟩)⟩
  · -- `dbIdle`'s `init` arm: `init`'s leftover again
    subst hx
    obtain ⟨-, -, hlo, hhi⟩ := bbolt.initImgC_size hini.1
    have hcon : f.contents = bs := durSt_crashed hlo hhi hfc
    subst hcon
    have hvm : (durSt m f.contents).vmeta = m := by simp [CSt.vmeta, durSt]
    rw [hvm] at hseen
    ileft
    isplitr; · ipureintro; exact hini.2
    iapply (bbolt.fileInitC_iff (hG := ⟨G, L'⟩) i).2
    iexists initMeta f, f.contents
    iframe Hm' Hb'
    ipureintro; exact bbolt.initImgC_crash hini.1 hseen
  · -- `dbIdle`'s image arm: the crash keeps the bytes `bs`, at `Dk`
    iright
    subst hx
    obtain ⟨-, -, hlo, hhi, himg, hlen⟩ := hm
    have hcon : f.contents = bs := durSt_crashed hlo hhi hfc
    subst hcon
    unfold dataDbLeftAt
    rcases hst with ⟨hpos, -, -, hD⟩ | hbl
    · ileft
      isplitl [Hm' Hb' Hrc]
      · unfold bbolt.fileHoldsMDurC
        iexists initMeta f, f.contents
        iframe Hm' Hb'
        isplitr
        · ipureintro
          exact ⟨rfl, hfs, hfs, hfs, hpos, rfl, ⟨[f.size], rfl, fun x hx => by
            rw [List.mem_singleton] at hx; rw [hx]; exact hfs⟩, himg, hlen⟩
        iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc
      ipureintro; exact hD
    · iright
      isplitr; · ipureintro; exact hbl
      unfold bbolt.fileHoldsMDurS
      iexists initMeta f, f.contents
      iframe Hm' Hb'
      isplitr
      · ipureintro
        exact ⟨rfl, hfs, hfs, hfs, rfl, ⟨[f.size], rfl, fun x hx => by
          rw [List.mem_singleton] at hx; rw [hx]; exact hfs⟩, himg, hlen⟩
      iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc

end dbcrash

/-! ## The crash law (statement) -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (2(i), decided 2026-12-09) **`dbKeepF_crash` keeping the row's data**: the file is durable and its size cannot move
(both arms of `dbIdle`), so the crash keeps its bytes (`durSt_crashed`): in `dbIdle`'s `init` arm (`Dk = ∅`) `init`'s
leftover again (`bbolt.fileInitC`, by `initImgC_crash`), in its image arm the file at `Dk` (`dataDbLeftAt`). The
same steps as `dbKeepF_crash`'s, the file's content read from `dbIdle` instead of `dbStOk`. -/
theorem dbKeepF_crashD (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (Dk : bbolt.Data) (K : Nat → Prop) (i : Ino)
    (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hent : V'.now.entry js go!"db" = some (.file i)) (hf : hs.valAfter js K go!"db" = some (.file i))
    (hi : i ∉ D) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗ dbKeepF (L := L) js hs n blank Dk -∗
      ((⌜Dk = ∅⌝ ∗ bbolt.fileInitC (hG := ⟨G, L'⟩) i) ∨ dataDbLeftAt L' i blank Dk) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  iintro Hr Hk
  iunfold dbKeepF at Hk
  icases Hk with ⟨%γk, %s, H1, Hs, H2, %htie, H3, H4, %hwf, Hidle⟩
  iapply dbKeepFAt_crashD Q L L' D tt V' js blank Dk i hent hi $$ Hr
  iunfold dbKeepFAt
  iexists γk, s
  isplitl [H1]; · iexact H1
  isplitl [Hs]; · iexact Hs
  isplitl [H2]; · iexact H2
  isplitr; · ipureintro; exact htie K hK i hf
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitr; · ipureintro; exact hwf
  iexact Hidle

/-- A generation's local state at the program's local context (`etcd_dist.atCtx`'s). -/
abbrev atCtxD (L : GooseLocalGS GF) : GooseLocalGS GF := { L with goose_go_local_context := lctx }

/-! ### The next generation's inputs (2(a), decided 2026-12-09) -/

/-- **The snapshot directory's `db` name at the abstract `db` `o`** (the next generation's `snapLeft0` `db` row, tied to
the data): no file, or a file holding `init`'s leftover (at `∅`) or the data `o` holds (`dataDbLeftAt`, `dbLeftK`'s
second arm at a given data, `none` read as `∅` as `dataFirstTie` reads it; at `blank = true` unsettled, 2(ii)). -/
def dataSnapDbIdle (L : GooseLocalGS GF) (hs : NamesH) (blank : Bool) (o : Option backend.Data) : IProp GF :=
  iprop(⌜hs.cur !! go!"db" = none ∧ o.getD ∅ = ∅⌝ ∨
    ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗
      ((⌜o.getD ∅ = ∅⌝ ∗ bbolt.fileInitC (hG := ⟨G, atCtxD L⟩) i) ∨
        dataDbLeftAt (atCtxD L) i blank (o.getD ∅)))

/-- (#92 gap 4) `dataSnapDbIdle` in the body's form (`dataFirstLeft`'s, at the boot). -/
theorem dataSnapDbIdle_H (L : GooseLocalGS GF) (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    dataSnapDbIdle L hs blank o ⊢ dataSnapDbIdleH (hG := ⟨G, atCtxD L⟩) hs blank o := by
  unfold dataSnapDbIdle dataSnapDbIdleH dataDbLeftAt
  iintro (%h | ⟨%i, %hi, ((⟨%ho, Hf⟩) | (Hf | Hf))⟩)
  · ileft; ipureintro; exact h
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    ileft; isplitr; · ipureintro; exact ho
    unfold bbolt.fileHoldsMDurCI; iright; isplitr; · ipureintro; rfl
    iexact Hf
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    iright; ileft; iexact Hf
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    iright; iright; iexact Hf

/-- (#92 gap 4) The body's form of `dataSnapDbIdle` back (`dataFirstLeft`'s crash). -/
theorem dataSnapDbIdleH_idle (L : GooseLocalGS GF) (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    dataSnapDbIdleH (hG := ⟨G, atCtxD L⟩) hs blank o ⊢ dataSnapDbIdle L hs blank o := by
  unfold dataSnapDbIdle dataSnapDbIdleH dataDbLeftAt
  iintro (%h | ⟨%i, %hi, ((⟨%ho, Hf⟩) | (Hf | Hf))⟩)
  · ileft; ipureintro; exact h
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    unfold bbolt.fileHoldsMDurCI
    icases Hf with (Hf | ⟨-, Hf⟩)
    · iright; ileft
      isplitl [Hf]
      · have e : o.getD ∅ = (∅ : bbolt.Data) := ho
        rw [e]; iexact Hf
      ipureintro; exact .inl ho
    · ileft; iframe Hf; ipureintro; exact ho
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    iright; ileft; iexact Hf
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    iright; iright; iexact Hf

/-- (D8, 2026-12-09) **The snapshot directory's path rights at rest** (beside the idle's whole claim on `db`, for code's
share of it at a boot, `nameAtFQJ`): the file system's invariant, a share of the call permission at the snapshot
directory's key (the crash handler's whole one split by `dataSnapOpen`, the other share the snapshot directory's
invariant's), and the path's facts (the roots well formed, the backend path's length, the snapshot directory's path
`dd/member/snap`). -/
def dataSnapCall (L : GooseLocalGS GF) (c : DataN) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(⌜RootsOk c.R ∧ PathFits (config.backendPathOf c.dd) ∧
      config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"]⌝ ∗
    osInv (L := atCtxD L) ∗ ∃ qc : Qp, osCallPerm (L := atCtxD L) (callKey c.R (config.snapDirOf c.dd)) qc)

/-- **The member directory at rest for a fresh member** (`dataIdleFresh`'s `member` arm): the probe, and `member/snap`
absent, with the whole claims on the data and member directories (`jd` at `h`, `jm` at `hm`), or present at `js`: the
two directories' claims but on the path (`.except [member]`, `.except [snap]`: the path's claims are the snapshot
directory's invariant's, the reshape of 2026-12-09), the path durable, the claim on `db` and the snapshot directory
held raw at the roots with the snapshot map's authority (`snapCrash.snapDirRaw` at the bare certificate `cl.imgC`, D6
d26b 2026-12-11: the files a peer's snapshot left before the birth, certified; no saved index without its file, the
removal facts `False`, since no `ReleaseSnapDBs` runs before the birth; (a′) H7-d11's `snapDirRawNA` before, its
authority in `compX.unborn`; its invariant `snapDirKeep`, which a crash at rest cannot open without a second later
credit). Without `member/snap` the authority alone (D6: the member invariant's not-born map, through the crash).
(T1, E #92 7610309490; X1, E 7613606960; X4, the records settled, pending E) At `member/snap` the two claims beside the spine carry what is left at their probe
names `.touch` (`touchLeft`, which the next start's `TouchDirAll`s take through `dataCodeFS`) and their name shapes
(`namesIn`); the producers put the arm's top-level records `h`/`hm` at the spine's names only. -/
def dataMemberIdle (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (jd : Ino) (h : NamesH) (jm : Ino)
    (hm : NamesH) (blank : Bool) (o : Option backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(⌜namesIn hm [go!".touch", go!"snap"]⌝ ∗ touchLeft hm ∗
    ((osNames (L := atCtxD L) jd (.except []) (DFrac.own 1) h ∗ osNames (L := atCtxD L) jm (.except []) (DFrac.own 1) hm ∗
      ⌜hm.cur !! go!"snap" = none ∧ blank = false ∧ o.getD ∅ = ∅⌝ ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit)) ∨
     ∃ (js : Ino) (hs : NamesH), ⌜hm.cur !! go!"snap" = some (.dir js) ∧ namesSettled js hs⌝ ∗
       (∃ hd' hm' : NamesH, ⌜namesSettled jd hd' ∧ namesSettled jm hm' ∧
           namesIn hd' [go!".touch", go!"member"] ∧ namesIn hm' [go!".touch", go!"snap"]⌝ ∗
         osNames (L := atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd' ∗ touchLeft hd' ∗
         osNames (L := atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm' ∗ touchLeft hm') ∗
       osSpineDur jd [go!"member", go!"snap"] js ∗ osSpineDur jd [go!"member"] jm ∗ dataSnapCall L c ∗
       osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ dataSnapDbIdle L hs blank o ∗
       snapCrash.snapDirRaw c.R (config.snapDirOf c.dd) c.γd cl.imgC (fun _ : w64 => iprop(False))))

/-- **The data directory at rest for a fresh member** (the next generation's first-start input, `dataLeft0` at the
whole claim on the data directory `jd`, route (A)), at the abstract `db` `o`; the claims in the arms (`dataMemberIdle`). -/
def dataIdleFresh (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (o : Option backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (jd : Ino) (h : NamesH) (blank : Bool), ⌜(c.dd, jd) ∈ c.R ∧ namesSettled jd h⌝ ∗
    ⌜namesIn h [go!".touch", go!"member"]⌝ ∗ touchLeft h ∗
    ((osNames (L := atCtxD L) jd (.except []) (DFrac.own 1) h ∗
      ⌜h.cur !! go!"member" = none ∧ blank = false ∧ o.getD ∅ = ∅⌝ ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit)) ∨
     ∃ (jm : Ino) (hm : NamesH), ⌜h.cur !! go!"member" = some (.dir jm) ∧ namesSettled jm hm⌝ ∗
       dataMemberIdle L c cl jd h jm hm blank o))

/-- **The backend file left by a born member's crash**: settled (`fileHoldsMDurS`, a closed file's crash,
`fileHoldsMDurS_crash`), or what bbolt's crash leaves of an open one (`fileHoldsMDurCI`, `backend.dbCrash`: settled, or
at `D = ∅` a torn `init`; M2, 2026-12-09: until then `fileHoldsMDurC`, which the open backend's crash does not give, the
component's payload having no fact refuting the torn arm). -/
def dataBkLeft (L : GooseLocalGS GF) (i0 : Ino) (D : backend.Data) : IProp GF :=
  iprop(bbolt.fileHoldsMDurS (hG := ⟨G, atCtxD L⟩) i0 D ∨ bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L⟩) i0 D)

/-- **The data directory at rest for a born member** (`srvCrashImageAt`'s data rows): the spine `member/snap` durable,
its name `db` at the backend file `i0`, the file at the abstract `db`, the snapshot directory raw at the roots
(`snapCrash.snapDirRaw`, restcrash option 1; the next generation's boot allocates its invariant, `snapDirRaw_alloc`). -/
def dataIdleBorn (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (o : Option backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (jd J i0 : Ino) (D : backend.Data), ⌜(c.dd, jd) ∈ c.R ∧ o = some D⌝ ∗
    osSpineDur jd [go!"member", go!"snap"] J ∗ dataDbNameW J i0 ∗ dataSnapCall L c ∗ dataBkLeft L i0 D ∗
    snapCrash.snapDirRaw c.R (config.snapDirOf c.dd) c.γd cl.imgC (fun i : w64 => monoNatLbOwn c.γrm (uint.nat i + 1)))

/-- **The data directory at rest after a crash, at the abstract state `d`** (2(a), the next generation's inputs):
nothing pending; a fresh member's first-start leftovers, or a born member's image rows. -/
def dataIdle (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (born : Bool) (d : DataAbs) : IProp GF :=
  iprop(⌜d.pend = none⌝ ∗ if born then dataIdleBorn L c cl d.db else dataIdleFresh L c cl d.db)

/-- **What a crash carries to the next generation's component, outside the file system**: the lifecycle's half
(fresh, with a stage `b'` tied to the crash outcome `d'` that keeps every phase the half's stage `b` kept, which the
member, holding the other half, moves the lifecycle to (M2: the component cannot move it alone); or born, as
`dataIdle`'s arm, with the client's payload at the backend the crash left (D1, 2026-12-09: `cl.KBc D D` at `d'.db =
some D`, what a restart's `run false` body and `imageOk_of_certs` read)), the index floor's authority below
every backend `d'` holds (and below `∅`'s while `d'` has no backend, the database a first start's open creates:
H7-d11 2026-12-09, `first`'s floor; kept since a crash never drops a backend, `dataAbsCrash`), and before the birth at
`0` ((iii), H7-d11 2026-12-09, ledger "the floor before the birth": the floor is not raised before the birth). (D26 (b)
D4, 2026-12-11: the received images' registry `γs` it carried is deleted.) (D10, H7-D10e 2026-12-09, ledger "D10") The not-born clause keeps the phase
`.none` only behind its guard, the backend left a pre-`wal.Create` stage, which the member discharges from the payload
left and its witness (`dataKBLeft_preNone`: the client's `KBpre`, `dataPreNone`): after an open, the backend left is the
payload's. -/
def dataCarry (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (born : Bool) (d' : DataAbs) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop((if born then iprop(dataBorn c.γf ∗ ∃ D, ⌜d'.db = some D ∧ dbLive D⌝ ∗ cl.KBc0 D D) else
      iprop((∃ b, dataFresh c.γf (1 : Qp).half b ∗
        ⌜∃ b', freshTie cl.C d' b' ∧
          ∀ k, phaseOk cl.C k b → (k ≠ .none ∨ ∀ D, d'.db = some D → D ≠ ∅ → cl.C.preCreate D) →
            phaseOk cl.C k b'⌝) ∗ dataKBLeft cl d')) ∗
    (∃ x : Nat, dataFloorA c x ∗
      ⌜(∀ D, d'.db = some D → x ≤ cl.idx D) ∧ (d'.db = none → x ≤ cl.idx ∅) ∧ (born = false → x = 0)⌝))

/-- (W1, H7-d11 2026-12-09) **What a crash in `removeBackendDurably`'s window carries** (the `.first` arm's window
disjunct, from the unlink to the return): `dataCarry`'s not-born arm with the phase clause for the not-pending phases
only, and the lent half of the generation's not-written mark `walNoPendH g.γpn`, with which the comp crash refutes the
pending phase (`walPendG_noPendH` against the WAL store's `compPendK`) and moves the lifecycle to `b'` with the
member's half (`dataCarryWin_norm`), giving `dataCarry`. -/
def dataCarryWin (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) (d' : DataAbs) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop((∃ b, dataFresh c.γf (1 : Qp).half b ∗
        ⌜∃ b', freshTie cl.C d' b' ∧ ∀ k, phaseOk cl.C k b → (∀ md, k ≠ .pending md) → phaseOk cl.C k b'⌝) ∗
    walNoPendH g.γpn ∗ dataKBLeft cl d' ∗
    (∃ x : Nat, dataFloorA c x ∗
      ⌜(∀ D, d'.db = some D → x ≤ cl.idx D) ∧ (d'.db = none → x ≤ cl.idx ∅) ∧ x = 0⌝))

/-- (W1) **The body's crash carry at the sub-state `ph`**: `dataCarry`, and at `first` also a crash in the removal
window (`dataCarryWin`, not born). -/
def dataCarryAt (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) (ph : DataPh) (born : Bool)
    (d' : DataAbs) : IProp GF :=
  match ph with
  | .first => iprop(dataCarry L c cl born d' ∨ (⌜born = false⌝ ∗ dataCarryWin L c cl g d'))
  | _ => dataCarry L c cl born d'

theorem dataCarryAt_ne_first (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) (ph : DataPh)
    (born : Bool) (d' : DataAbs) (h : ph ≠ .first) :
    dataCarryAt L c cl g ph born d' ⊢ dataCarry L c cl born d' := by
  cases ph <;> first | exact absurd rfl h | exact .rfl

/-- (reshape, 2026-12-09) **The new generation's file-system rights for the snapshot directory**: the file system's
invariant and the whole call permission at its path's key. -/
def dataSnapOwnJ (L' : GooseLocalGS GF) (c : DataN) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  iprop(osInv (L := atCtxD L') ∗ osCallPerm (L := atCtxD L') (callKey c.R (config.snapDirOf c.dd)) 1)

/-- **The new generation's claims on the snapshot directory** (M2, the lead's interface call, 2026-12-09: inputs of the
component's crash law from the crash handler): when the crashed tree resolves the snapshot directory to `J`, the
directory's whole claim at the crashed history and the rights `dataSnapOwnJ`. (Reshape, 2026-12-09, with the crashbody
helper: until then the snapshot directory's invariant's claims, `snapDirOwnRaw` with its path, the slots and the claim on
`db`; the path's claims are `Js`'s, which no caller can give twice (`NamesCoh.disj`): the body's crash law splits them
out, `dataSnapOpen`.) -/
def dataSnapNew (L' : GooseLocalGS GF) (c : DataN) (V' : Hist) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  iprop(⌜∀ J, lookupH c.R V' (config.snapDirOf c.dd) ≠ some (.dir J)⌝ ∨
    ∃ J, ⌜lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J)⌝ ∗ dataSnapOwnJ L' c ∗
      osNames (L := atCtxD L') J (.except []) (DFrac.own 1) (namesOf V' J (.except [])))

/-- ((A), 2026-12-09, approved by the H7 lead) **The returned idle's tie to the snapshot directory**: when the crashed tree
resolves the snapshot directory, either the member is born (its idle row is the born one) or the new generation holds
the data directory's durable spine to it, `member/snap` (the row `compLeftRows` gives restcrash's `compCrash_dataLeft`). -/
def dataSnapIdleTie (L' : GooseLocalGS GF) (c : DataN) (V' : Hist) (born : Bool) : IProp GF :=
  iprop(⌜∀ J, lookupH c.R V' (config.snapDirOf c.dd) ≠ some (.dir J)⌝ ∨ ⌜born = true⌝ ∨
    ∃ jd js, ⌜(c.dd, jd) ∈ c.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js)

instance dataSnapIdleTie_persistent (L' : GooseLocalGS GF) (c : DataN) (V' : Hist) (born : Bool) :
    Persistent (dataSnapIdleTie L' c V' born) := by
  unfold dataSnapIdleTie; infer_instance

/-- **The body's crash law at the sub-state `ph`** (the statement `dataBody_crash` collects, `DataCrash.lean`): a crash
of the generation `L` leaves, at the next `L'`, the data directory at rest at some crash outcome `d'` of `d`
(`dataAbsCrash`), the lifecycle, floor and images carried (`dataCarry`), the file system's crash frame extended by the
files it took (D10: at an open arm, `dataAbsCrashP`: an outcome at the payload's backend). The crash's facts (2(a), as `snapDir_crash.law`'s and `memberBackendF.law`'s): bbolt's crash premise,
the file system's context, no pending history, the tree well formed at the roots, the snapshot directory's path
resolving to the directory the tree names `member/snap` under the data directory, the files `D` already taken none
under the data directory; the new generation's whole claims on the data and member directories (`Js`, as
`dataLeft0_crash`'s `bootRest`), and on the snapshot directory (`dataSnapNew`), with `snapDirKept` (D11, 2026-12-09:
only past the backend's move, `¬ ph.preMove`: before it the body holds no durable spine, and its own claims give the
snapshot directory's identity, `dataKeptOnce`) and the new generation's shared invariant (a born member's durable spine is made again from the new claims, M2). -/
abbrev dataBodyCrashAt (ph : DataPh) : Prop :=
  ∀ (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool) (V' : Hist)
    (Js : List Ino) (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs),
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    (∃ cx, theFs GF = some cx) → V'.2 = [] → TreeWf c.R V'.now →
    (∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js) →
    (∀ jd jm J, (c.dd, jd) ∈ c.R → V'.now.entry jd go!"member" = some (.dir jm) →
      V'.now.entry jm go!"snap" = some (.dir J) → lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J)) →
    config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] →
    (∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i)) →
    (∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) →
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') c.R -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      (if ph.preMove then iprop(True) else snapCrash.snapDirKept (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd)) -∗
      dataSnapNew L' c V' -∗
      dataH (hG := ⟨G, atCtxD L⟩) c cl g -∗ dataBodyAt (hG := ⟨G, atCtxD L⟩) c cl g d ph -∗
      dataUnbornIn (hG := ⟨G, atCtxD L⟩) c g ph ={⊤}=∗
      ∃ (d' : DataAbs) (born : Bool) (D' : List Ino), ⌜dataAbsCrashP ph d d'⌝ ∗
        dataUnbornOut (hG := ⟨G, atCtxD L⟩) c g ph ∗
        dataIdle L' c cl born d' ∗ dataCarryAt L' c cl g ph born d' ∗ dataSnapIdleTie L' c V' born ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V'

end crash

end Robust
end EtcdGrove
end Perennial
