/- Lean-first (no Rocq counterpart).

**K1, the pure abstract model of an etcd member's durable state (skeleton, d4 hSC, 2026-12-11)**: the abstract
states of `notes/crash-dev/design.md` §1-§2 (on `d4-crashdesign/2026-12-11`), over an abstract key-value model. Go line
numbers are at the etcd fork `ffcd2bf6` and raft `d2c16c5`.

**Faithful abstraction, not raft's types** (the skeleton's point is the developer's argument, cheaply): entries,
the key-value model, ConfStates and the WAL's metadata are parameters (`Params`); the WAL's read-back state is the
record `RS` of what a restart reads (`StorContents` in the real proof: `NodeApiVocabCore.lean:27`), the backend a
record `Data` of its consistent index, its key-value image and its stored ConfState (`backend.Data` in the real
proof). `WalAbsG Md RS` is `R/Abs.lean`'s `WalAbs` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/robust/Abs.lean:47`)
with `StorContents` abstracted to `RS`, and `walAbsCrashG` its `walAbsCrash`, constructor for constructor;
`DataAbs` is `R/Abs.lean`'s `DataAbs` (`:78`) with the received images `snaps` restored (design §1) and the
in-flight rename `ren` of `OpenSnapshotBackend` (`server/storage/backend.go:66-79`: rename, then directory fsync).
-/
module

@[expose] public section

set_option autoImplicit false

namespace Perennial.EtcdGrove.Skel.Model

/-- **The parameters of the abstract model.** Every field is a fact of the Go code's key-value model or of
raft, used by the invariants I-B/I-L (design §2, "Img"); each law's docstring says what it is.

- `Ent`, `KV`, `Conf`, `Md`: raft entries, the backend's key-value state as apply sees it, raft ConfStates, the
  WAL's metadata (`wal.Create`'s bytes). `KV` is **log-derived** and **compaction-free** (kveq, 2026-12-11,
  `notes/crash-dev/kveq.md`, option (A), approved by the coordinator): what the apply of the next entry depends on and
  what it changes (the current key-value state and revision, the leases, auth, the lease-primary claim) and the
  **compaction revision** (the meta bucket's `scheduledCompactRev`/`finishedCompactRev`, which apply reads:
  `txn/range.go` `checkRange`, `kvstore.go:197-208`); not the history below it, nor the rest of the meta bucket
  (consistent index, term, ConfState: `Data`'s other fields).
- `applyE`: the effect of applying one committed entry (`server.go:1935-1991` → `apply.Apply`), in full.
- `kvEq`: the image equivalence ≈ of design §2 "Img" (a). Compaction freedom (`kvstore_compaction.go:50-96`) is in
  the abstraction of a backend to `KV` (how far the compaction goroutine got is not part of `KV`), so the realization
  takes ≈ to be the equality (the parameters `Params.ofEq`, deleted with the R1 retirement, 2026-12-12). An ≈ blind to the compaction revision is not a
  congruence for apply (`notes/crash-dev/kveq.md`, counterexample 1).
- `confAt A`: the membership `cl.Recover` reads back after the prefix `A` (the `members`, `members_removed` and
  `cluster` buckets, `cluster.go:256-260`; I-M). The realization keeps it `Unit` (ledger 2026-12-12, "R1 (B1/B8
  amendment)", superseding the 2026-12-11 plan to instantiate it by `skel/MemConf.lean`'s `memConfAt boot`): K1
  selects by the stored index only, and the membership a restart reads is the chosen file's certificate's
  (`restModelAt`/`confRowW`), applied in Iris; raft's ConfState stays separate.
- `sessions e`: the number of batch-lock sessions applying `e` takes (I-L, `batch_tx.go:111-121`): 0 for an entry that
  writes nothing (CI moved outside the lock, `server.go:1985-1991, 2054-2057`), 1 for every single-session entry,
  one per checkpoint for `LeaseCheckpoint` (`apply/backend.go:99-107`, `lessor.go:367-375`).
- `compactStep`: one batch of the compaction goroutine (E1).
- `createMeta`: `CreateMetaBucket` (E2, `bootstrap.go:341`). -/
structure Params where
  Ent : Type
  KV : Type
  Conf : Type
  Md : Type
  kv0 : KV
  applyE : KV → Ent → KV
  kvEq : KV → KV → Prop
  /-- ≈ is an equivalence (design §2 "Img": "equivalent"). -/
  kvEq_refl : ∀ a, kvEq a a
  kvEq_symm : ∀ a b, kvEq a b → kvEq b a
  kvEq_trans : ∀ a b c, kvEq a b → kvEq b c → kvEq a c
  /-- **≈ is a congruence for apply** (I-B is read by replay, `server.go:1945-1952`): an entry applied to two
  ≈ images gives ≈ images (with ≈ the equality, `congrArg`; the content is the realization's: the real apply on a
  backend abstracted to `kv` gives one abstracted to `applyE kv e`, which needs the compaction revision in `KV`: a `Range` at a revision below it fails the whole txn,
  `notes/crash-dev/kveq.md`). Faithful after a restart only if no committed `Compaction` is at revision 0, or with the
  fork's `issues/etcd-restore-scheduled-compact-zero/fix.patch` (pending E's ruling, #92). -/
  kvEq_apply : ∀ a b e, kvEq a b → kvEq (applyE a e) (applyE b e)
  confAt : List Ent → Conf
  sessions : Ent → Nat
  /-- An entry that takes no lock session writes nothing (`server.go:1985-1991`: the no-op CI move). -/
  sessions_zero : ∀ kv e, sessions e = 0 → kvEq (applyE kv e) kv
  compactStep : KV → KV → Prop
  /-- E1 (design §2 I-L): a compaction batch stays inside ≈ by compaction freedom (a): it changes how far the
  compaction got, which `KV` does not record. -/
  compactStep_eq : ∀ a b, compactStep a b → kvEq b a
  createMeta : KV → KV
  /-- E2 (design §2 I-L): `CreateMetaBucket` writes only the meta bucket, which ≈ ignores
  (`schema/bucket.go`, `CreateMetaBucket`: `UnsafeCreateBucket(Meta)`). -/
  createMeta_eq : ∀ a, kvEq (createMeta a) a
  /-- **I-F's pre-`Create` class of key-value data** (design §2 I-F, D3-13, 2026-12-11): the data a backend may hold
  while no WAL exists, `bootstrapBackend`'s open and `CreateMetaBucket` only (`bootstrap.go:322-345`); every other boot
  writer (`Finalize`'s `MustCreateBackendBuckets`, `bootstrap.go:126` → `schema/membership.go:171-178`; `NewServer`'s
  constructors, `server/auth/store.go:998-1020`) runs after `wal.Create` (`bootstrap.go:118`), and a restart that
  finds the WAL unsaved removes the backend first (`bootstrap.go:75-96`). -/
  preKV : KV → Prop
  /-- The pre-`Create` data is ≈ the empty image (only the meta bucket, which ≈ ignores: E2). -/
  preKV_eq : ∀ a, preKV a → kvEq a kv0

variable (P : Params)

/-! ## The backend: `Data` and `Img` -/

/-- **A backend's durable content as the developer sees it** (I-B): its consistent index (`cindex.go:92-99`: the
meta bucket's `consistent_index`), its key-value data and its stored ConfState (`hooks.go:45-61`).

**The consistent index's term is left out of K1's `Data`** (coordinator's ruling, 2026-12-11; ledger "K1's `Data`
drops what the restart reads back from the backend", corrected by the ledger's `dbCert` entry, 2026-12-11). The restart
**does** read it and branch on it: `catchUpWithBackend` (`bootstrap.go:782-839`) refuses `ciTerm == 0` (:788), decides
whether `ci` is in the WAL's log by comparing terms (:798), raises the hard state's term to the larger of `ciTerm` and
the stored raft term (:791-802), and writes the WAL snapshot record `(ci, ciTerm)` (:826). K1 abstracts that step by
`walOk C σ'` (`bootWalWrite`), so the model needs no field for it; the fact travels in Iris instead: the durable
backend's image certificate `dbCert` (skel `DataStoreKB`: `srvCIPair` of the stored pair and the raft-term row `dsRt`)
is what discharges that `walOk`. -/
structure Data where
  ci : Nat
  kv : P.KV
  conf : P.Conf

/-- The key-value model folded over a prefix of the committed log (design §2 "Img": "the image of `A[..ci D]`"). -/
def img (A : List P.Ent) : P.KV := A.foldl P.applyE P.kv0

/-- **`Img C D`** (design §2 "Img", I-B): `D` is ≈ the image of the committed log `C` up to `D`'s consistent
index; its membership is the one at `ci`, or (an optional arm, kept because it only weakens `Img`) at `ci+1`. The
membership buckets never need the second arm: every membership write is a `LockInsideApply` session, whose post-lock
hook moves `ci` with it (`schema/membership.go:50-61`); the arm was the meta ConfState's ((b): `server.go:2068` sets it
before the session that moves CI; `nonissues/etcd-confstate-ahead-of-consistent-index.md`), which `Conf` no longer
holds (2026-12-11, ledger "K1's `Params.confAt` is the membership `cl.Recover` reads back"). At `ci = 0` (c) the
membership is not constrained (the boot stages: `bootstrap.go:130, 588`). `C` is the cluster's committed log so far
(`isCommittedLogLb`). -/
def Img (C : List P.Ent) (D : Data P) : Prop :=
  D.ci ≤ C.length ∧ P.kvEq D.kv (img P (C.take D.ci)) ∧
    (0 < D.ci → D.conf = P.confAt (C.take D.ci) ∨ (D.ci < C.length ∧ D.conf = P.confAt (C.take (D.ci + 1))))

/-- **A boot-construction stage** (design §2 "Img" (c), I-F): index 0, data ≈ the empty image (the pre-`Create`
stages and the index-0 boot data that `Finalize` and the constructors write, `bootstrap.go:130, 588`,
`mvcc.New`'s `ForceCommit`). -/
def bootStage (D : Data P) : Prop := D.ci = 0 ∧ P.kvEq D.kv P.kv0

/-- **A pre-`Create` backend** (I-F, D3-13: "while no WAL exists, the durable backend is a pre-`Create` image";
`bootstrap.go:322-345` writes it, `:118` `wal.Create` precedes every other boot writer, `:75-96` resets it on restart):
index 0 and pre-`Create` data (`Params.preKV`). -/
def preCreate (D : Data P) : Prop := D.ci = 0 ∧ P.preKV D.kv

/-! ## The WAL: `RS` and `WalAbsG` -/

/-- **A snapshot's configuration as raft restores it** (raftpb's `ConfState`: voters, learners, outgoing voters,
learners to add, auto-leave; raft `raft.go:472-479`, `confchange.Restore` of `Storage.InitialState()`'s `cs`). -/
structure RSConf where
  voters : List Nat
  learners : List Nat
  votersOut : List Nat
  learnersNext : List Nat
  autoLeave : Bool

/-- **What a restart reads back from the WAL** (I-R/I-W; `StorContents` in the real proof): the snapshot record
the WAL is opened at (`snapIdx`: the newest valid record, `bootstrap.go:513-554`, `newestSnapshotEntry`; 0 when there
is none), its term (`snapTerm`) and the snapshot's configuration (`snapConf`; `none`: no snapshot), every snapshot
record it holds (`recs`, valid or not: `wal.go:1031-1140`), **the hard state** (`term`, `vote`, `commit`: the stored
`HardState`, `wal.go` `ReadAll`, which the restart hands to raft, `bootstrap.go:918-927` `SetHardState`; raft's
`loadState`, `raft.go:2069-2076`) and the entries after the snapshot (`ent k`: the entry at index `k`, `ReadAll`).
(2026-12-11, coordinator's ruling 2, ledger "the skeleton's `diskI`/`RecRel` (K2, B11)": the hard state and the
snapshot's term and configuration were dropped until then. I-R exists so that a vote survives a crash; a model that
drops the vote cannot say that the state a restart reads back is the one raft saved.) -/
structure RS where
  snapIdx : Nat
  snapTerm : Nat
  snapConf : Option RSConf
  recs : List Nat
  term : Nat
  vote : Nat
  commit : Nat
  ent : Nat → Option P.Ent

/-- **I-W for one read-back state**: committed up to its commit index (`bootstrap.go:847-886` reads it; raft's
`rnDurInvK` keeps it): the commit is in the cluster's committed log, the snapshot it is opened at is a valid record
(at most the commit), and every entry between them is the cluster's. -/
def walOk (C : List P.Ent) (σ : RS P) : Prop :=
  σ.commit ≤ C.length ∧ σ.snapIdx ≤ σ.commit ∧ (σ.snapIdx = 0 ∨ σ.snapIdx ∈ σ.recs) ∧
    ∀ k, σ.snapIdx < k → k ≤ σ.commit → σ.ent k = C[k - 1]?

/-- **No record written** (ledger 2026-12-11, "option 4 amended (A)"; I-W): the abstract history is over the WAL's
operations that write a record (the real WAL's abstraction leaves out a `Save` of the empty hard state and no entries,
`walNzH`, which `wal.go`'s `Save` writes nothing for), so a WAL `Unsaved` calls unsaved (`unsaved.go:36-94`: every
record `Create`'s or a snapshot record at index 0, which the server never saves, `SnapPos`) is one whose abstract history
is empty. `bootstrap` then discards it (`bootstrap.go:89-94`). (Option 4 read "every read-back state blank" here, which
is false of Go: a lone snapshot record above index 0 reads as the blank state, and `Unsaved` keeps it.) -/
def allBlank (H : List (RS P)) : Prop := H = []

/-- **The WAL directory's abstract state**: `R/Abs.lean`'s `WalAbs` (`:47`) with `StorContents` abstracted. `none`: no
WAL a restart reads (`Exist` false, `util.go:36-42`). `made md H m`: created with metadata `md`; `H[j-1]` is what a
restart reads at prefix `j` of the `Save`/`SaveSnapshot` writes; `m ≤ |H|` the sync mark. `H = []`: unsaved
(`unsaved.go:30-97`). -/
inductive WalAbsG (Md σ : Type) where
  | none
  | made (md : Md) (H : List σ) (m : Nat)

/-- **What a crash does to the WAL** (`R/Abs.lean`'s `walAbsCrash`, I-W): a prefix at least the synced one survives,
synced (`wal.go:1521-1533`: an interrupted write reads back as none; `Repair`, `repair.go:32`). -/
def walAbsCrashG {Md σ : Type} : WalAbsG Md σ → WalAbsG Md σ → Prop
  | .none, w' => w' = .none
  | .made md H m, w' => ∃ j, m ≤ j ∧ j ≤ H.length ∧ w' = .made md (H.take j) j

/-! ## The data directory: `DataAbs` -/

/-- **The data directory's abstract state** (design §1 `d`; `R/Abs.lean:78` with `snaps` restored): the durable
backend `db`; a commit written and not yet synced `pend` (`tx.go:615-624`); the received images `snaps j`
(`<j>.snap.db`, written durably by `SaveDBFrom`, `snap/db.go:39-80`); `ren = some j`: `OpenSnapshotBackend`'s rename of
`<j>.snap.db` over `db` done and its directory fsync not (`backend.go:70-76`): a crash keeps either. `prov` is the
provenance of `db` (I-S; ledger 2026-12-11, "route (i)", 7eba5dbb8d): `some j` when `db` is the received image `j`
renamed into place and not committed over since (D13/D14), `none` otherwise; set by the steps that set `db`. -/
structure DataAbs where
  db : Option (Data P)
  pend : Option (Data P)
  snaps : Nat → Option (Data P)
  ren : Option Nat
  prov : Option Nat

/-- The empty data directory. -/
def DataAbs.empty : DataAbs P := ⟨none, none, fun _ => none, none, none⟩

/-- The backends the directory holds by name (`db`, or the pending commit's). -/
def durOut (d : DataAbs P) (D : Data P) : Prop := d.db = some D ∨ d.pend = some D

/-- `snaps` with `j` removed (the rename moved it, or `Release` deleted it). -/
def eraseSnap (s : Nat → Option (Data P)) (j : Nat) : Nat → Option (Data P) :=
  fun k => if k = j then none else s k

/-- **What a crash does to the data directory** (`R/Abs.lean`'s `dataAbsCrash`, extended): the pending commit is
kept or lost (bbolt's atomic commit); an in-flight rename is kept or lost (`backend.go:70-76`, ext4's rename). The
provenance follows `db`: kept with it, `none` for the pending commit's data, `some j` for the renamed image. -/
def dataAbsCrash (d d' : DataAbs P) : Prop :=
  d' = { d with pend := none, ren := none } ∨
  (∃ D, d.pend = some D ∧ d' = { d with db := some D, pend := none, ren := none, prov := none }) ∨
  (∃ j D, d.ren = some j ∧ d.snaps j = some D ∧
    d' = { db := some D, pend := none, snaps := eraseSnap P d.snaps j, ren := none, prov := some j })

/-! ## The invariants on the durable state -/

/-- **I-S for one snapshot record `j`** (design §1 I-S, read by `RecoverSnapshotBackend`, `backend.go:109-125`): every
backend the directory holds is at least `j`, or the received image `<j>.snap.db` is there. -/
def dbOK (d : DataAbs P) (j : Nat) : Prop :=
  (∀ D, durOut P d D → j ≤ D.ci) ∨ ∃ D, d.snaps j = some D

/-- **I-F, revised** (design §2's table, with the hSC lead's revision (1) of 2026-12-11, K1's finding F1 and D3-13): no
WAL: every backend held is pre-`Create` (`preCreate`; `bootstrap.go:118` before `:126`, reset at `:75-96`); an unsaved WAL: every backend held is an `Img` (any index: K1 finding F1,
the design's `ci ≤ |bootLog|` is false, see `Node.lean`); a WAL with a `Save` that wrote something: nothing beyond I-B.
Unsaved is no record written (`allBlank`, as `Unsaved` decides; ledger 2026-12-11, "option 4 amended (A)"). -/
def IF (C : List P.Ent) : WalAbsG P.Md (RS P) → DataAbs P → Prop
  | .none, d => ∀ D, durOut P d D → preCreate P D
  | .made _ H _, d => allBlank P H → ∀ D, durOut P d D → Img P C D

/-! ## Pure lemmas -/

section lemmas
variable {P}

theorem allBlank_nil : allBlank P [] := rfl

theorem allBlank_iff {H : List (RS P)} : allBlank P H ↔ H = [] := Iff.rfl

theorem allBlank_take {H : List (RS P)} (h : allBlank P H) (j : Nat) : allBlank P (H.take j) := by
  unfold allBlank at h ⊢; rw [h]; exact List.take_nil

theorem allBlank_append {H : List (RS P)} {σ : RS P} (h : allBlank P (H ++ [σ])) : allBlank P H := by
  unfold allBlank at h; simp at h

/-- A history all of whose states are among an empty history's is empty. -/
theorem allBlank_of_sub {H H' : List (RS P)} (hsub : ∀ σ ∈ H', σ ∈ H) (h : allBlank P H) : allBlank P H' := by
  unfold allBlank at h ⊢; subst h
  exact List.eq_nil_iff_forall_not_mem.2 fun σ hσ => by have := hsub σ hσ; cases this

theorem img_append (A : List P.Ent) (e : P.Ent) : img P (A ++ [e]) = P.applyE (img P A) e := by
  simp [img, List.foldl_append]

theorem take_succ_of_get {C : List P.Ent} {i : Nat} {e : P.Ent} (h : C[i]? = some e) :
    C.take (i + 1) = C.take i ++ [e] := by
  rw [List.take_add_one, h]; rfl

/-- A pre-`Create` backend is a boot stage (I-F ⊆ design §2 (c)). -/
theorem preCreate_bootStage {D : Data P} (h : preCreate P D) : bootStage P D :=
  ⟨h.1, P.preKV_eq _ h.2⟩

/-- `bootStage` is an image: the boot data is ≈ the empty image (design §2 (c)). -/
theorem bootStage_img (C : List P.Ent) {D : Data P} (h : bootStage P D) : Img P C D := by
  obtain ⟨h0, hkv⟩ := h
  refine ⟨by omega, ?_, by omega⟩
  rw [h0]; simpa [img] using hkv

/-- **Img is stable as the cluster commits more** (`isCommittedLogLb` is monotone). -/
theorem Img_mono {C : List P.Ent} (es : List P.Ent) {D : Data P} (h : Img P C D) : Img P (C ++ es) D := by
  obtain ⟨hl, hkv, hc⟩ := h
  refine ⟨by simp; omega, ?_, ?_⟩
  · rwa [List.take_append_of_le_length hl]
  · intro hp
    rcases hc hp with h | ⟨hlt, h⟩
    · left; rwa [List.take_append_of_le_length hl]
    · right; refine ⟨by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length (by omega)]

theorem walOk_mono {C : List P.Ent} (es : List P.Ent) {σ : RS P} (h : walOk P C σ) : walOk P (C ++ es) σ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp; omega, h2, h3, fun k hk hk' => ?_⟩
  rw [h4 k hk hk', List.getElem?_append_left (by omega)]

/-- **K2-restart's E2 at restart** (hSC lead, 2026-12-11): `CreateMetaBucket` on an image is an image. -/
theorem Img_createMeta {C : List P.Ent} {D : Data P} (h : Img P C D) :
    Img P C { D with kv := P.createMeta D.kv } := by
  obtain ⟨hl, hkv, hc⟩ := h
  exact ⟨hl, P.kvEq_trans _ _ _ (P.createMeta_eq _) hkv, hc⟩

/-- **Apply keeps I-L's view an image** (I-L, `batch_tx.go:111-121`): applying the committed entry `ci+1` to an
image at `ci` gives the image at `ci+1`, its ConfState the one after the entry (`server.go:2068`). -/
theorem Img_apply {C : List P.Ent} {D : Data P} {e : P.Ent} (h : Img P C D) (he : C[D.ci]? = some e) :
    Img P C ⟨D.ci + 1, P.applyE D.kv e, P.confAt (C.take (D.ci + 1))⟩ := by
  obtain ⟨hl, hkv, -⟩ := h
  have hlt : D.ci < C.length := by
    rcases Nat.lt_or_ge D.ci C.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; cases he
  refine ⟨hlt, ?_, fun _ => .inl rfl⟩
  rw [take_succ_of_get he, img_append]
  exact P.kvEq_apply _ _ _ hkv

/-- E1: a compaction batch keeps the view an image. -/
theorem Img_compact {C : List P.Ent} {D : Data P} {kv' : P.KV} (h : Img P C D) (hc : P.compactStep D.kv kv') :
    Img P C { D with kv := kv' } := by
  obtain ⟨hl, hkv, hcf⟩ := h
  exact ⟨hl, P.kvEq_trans _ _ _ (P.compactStep_eq _ _ hc) hkv, hcf⟩

/-- (b): setting the ConfState of the entry being applied before its session (`server.go:2068`) keeps an image. -/
theorem Img_confAhead {C : List P.Ent} {D : Data P} (h : Img P C D) (hlt : D.ci < C.length) :
    Img P C { D with conf := P.confAt (C.take (D.ci + 1)) } := by
  obtain ⟨hl, hkv, -⟩ := h
  exact ⟨hl, hkv, fun _ => .inr ⟨hlt, rfl⟩⟩

/-- A no-session entry (`sessions e = 0`) moves CI over an unchanged image (`server.go:1985-1991, 2054-2057`). -/
theorem Img_noop {C : List P.Ent} {D : Data P} {e : P.Ent} (h : Img P C D) (he : C[D.ci]? = some e)
    (h0 : P.sessions e = 0) : Img P C ⟨D.ci + 1, D.kv, P.confAt (C.take (D.ci + 1))⟩ := by
  have := Img_apply h he
  obtain ⟨hl, hkv, hc⟩ := this
  exact ⟨hl, P.kvEq_trans _ _ _ (P.kvEq_symm _ _ (P.sessions_zero D.kv e h0)) hkv, hc⟩

/-! ### The WAL's crash -/

theorem walAbsCrashG_none {Md σ : Type} {w' : WalAbsG Md σ} : walAbsCrashG .none w' ↔ w' = .none := Iff.rfl

/-! ### The data directory's crash -/

theorem durOut_crash {d d' : DataAbs P} (h : dataAbsCrash P d d') {D : Data P} (hD : durOut P d' D) :
    durOut P d D ∨ ∃ j, d.ren = some j ∧ d.snaps j = some D := by
  rcases h with rfl | ⟨D', hp, rfl⟩ | ⟨j, D', hr, hs, rfl⟩
  · rcases hD with h | h
    · exact .inl (.inl h)
    · cases h
  · rcases hD with h | h
    · cases h; exact .inl (.inr hp)
    · cases h
  · rcases hD with h | h
    · cases h; exact .inr ⟨j, hr, hs⟩
    · cases h

theorem snaps_crash {d d' : DataAbs P} (h : dataAbsCrash P d d') {j : Nat} {D : Data P}
    (hD : d'.snaps j = some D) : d.snaps j = some D := by
  rcases h with rfl | ⟨D', -, rfl⟩ | ⟨k, D', -, -, rfl⟩
  · exact hD
  · exact hD
  · simp only [eraseSnap] at hD; split at hD
    · cases hD
    · exact hD

/-! ### I-F's laws (the hSC lead's requests (2)-(5) for K2-boot, 2026-12-11) -/

/-- (2) `wal.Create` (`none → unsaved`, `wal.go:269`), and a re-`Create` over an unsaved WAL: I-F carries. -/
theorem IF_create {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P} (md : P.Md)
    (hw : w = .none ∨ ∃ md0 m0, w = .made md0 [] m0) (h : IF P C w d) : IF P C (.made md [] 0) d := by
  rcases hw with rfl | ⟨md0, m0, rfl⟩
  · intro _ D hD; exact bootStage_img C (preCreate_bootStage (h D hD))
  · intro _ D hD; exact h allBlank_nil D hD

/-- (3) The empty data directory meets I-F at every WAL state. -/
theorem IF_empty (C : List P.Ent) (w : WalAbsG P.Md (RS P)) : IF P C w (DataAbs.empty P) := by
  rcases w with _ | ⟨md, H, m⟩
  · intro D hD; rcases hD with h | h <;> cases h
  · intro _ D hD; rcases hD with h | h <;> cases h

/-- I-F from I-B, at a created WAL. -/
theorem IF_made {C : List P.Ent} {d : DataAbs P} (md : P.Md) (H : List (RS P)) (m : Nat)
    (hB : ∀ D, durOut P d D → Img P C D) : IF P C (.made md H m) d := fun _ => hB

/-- I-F from I-B, and I-F's pre-`Create` arm when there is no WAL. -/
theorem IF_of_iB {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P} (hB : ∀ D, durOut P d D → Img P C D)
    (hnone : w = .none → ∀ D, durOut P d D → preCreate P D) : IF P C w d := by
  rcases w with _ | ⟨md, H, m⟩
  · exact hnone rfl
  · exact IF_made md H m hB

/-- (5) `wal.Discard` (`unsaved.go:105-122`) after `removeBackendDurably` (`bootstrap.go:302-320`). -/
theorem IF_discard (C : List P.Ent) : IF P C .none (DataAbs.empty P) := IF_empty C _

end lemmas

end Perennial.EtcdGrove.Skel.Model
