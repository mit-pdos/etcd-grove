/- Lean-first (no Rocq counterpart).

**K1: the node as a pure state machine and `NodeInv` (skeleton, d4 hSC, 2026-12-11).** The steps are the developer's
events (design §1-§2, `notes/crash-dev/design.md` on `d4-crashdesign/2026-12-11`), each with its Go file:line (etcd
fork `ffcd2bf6`, raft `d2c16c5`); `NodeInv` is I-R … I-N as one predicate; `step_inv` is theorem (1).

**Concurrency, only as far as the invariants need it.** Every step is atomic. The apply thread's session for one
entry is one step (`applyNew`): it holds the batch lock (`batch_tx.go:111-121`) and a commit takes the lock
(`batch_tx.go:381-384`), so no commit sees inside it. That is sound only for entries of at most one session: the
named premise `hLC` (the LeaseCheckpoint premise, design §2/§5; `issues/etcd-lease-checkpoint-entry-half-applied.md`).
The apply runs before `Save` (`raft.go:251-276`): the apply and WAL steps are independent and interleave freely.
The raft side is abstract: `C` is the cluster's committed log (environment step `clusterCommit`), `rc` raft's
in-memory commit index; a WAL write's read-back state is any `σ` with `walOk C σ` (I-W: raft's `rnDurInvK` keeps it).

**Out of the model** (with why): defrag (E4: a file-level swap inside the data component, "`dataAbs.db` unchanged as
data": the identity on `DataAbs`); `UpdateStorageVersion` (E3: monitors off, deployment premise); the old backend's
`Close` after a live install (E5: deployment admits no membership change with live installs); the v2 store; the WAL's
file-level and torn-tail behaviour (inside `walAbsCrashG`); bbolt's file layout (inside `dataAbsCrash`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalDurCommit

@[expose] public section

set_option autoImplicit false

namespace Perennial.EtcdGrove.Skel.Model

variable (P : Params)

/-- **The member's volatile state while it runs** (design §1 `ci_mem` and the batch view, I-L): the in-memory
consistent index and the batch view's data and ConfState (`cindex.go`, `batch_tx.go`'s buffer); the applied index
(`server.go:1955-1966`); raft's commit index (`raft.go` `raftLog.committed`, I-R); the snapshots raft accepted and the
apply thread has not installed, in order (`raft.go:240-297` → `server.go:1040-1124`); the last installed one
(`server.go:1119-1124`'s `Release` point). -/
structure Run where
  ciMem : Nat
  view : P.KV
  vconf : P.Conf
  appliedi : Nat
  rc : Nat
  pend : List Nat
  lastInst : Nat

/-- The batch view as a backend (I-L): what a commit writes (`hooks.go:45-54` writes `ciMem` with it). -/
def Run.data {P : Params} (r : Run P) : Data P := ⟨r.ciMem, r.view, r.vconf⟩

/-- **A node**: the cluster's committed log, the WAL's and data directory's abstract states, and the run (none:
stopped, crashed or booting). -/
structure Node where
  C : List P.Ent
  w : WalAbsG P.Md (RS P)
  d : DataAbs P
  run : Option (Run P)

/-- The WAL's history (empty if no WAL). -/
def hist {P : Params} : WalAbsG P.Md (RS P) → List (RS P)
  | .none => []
  | .made _ H _ => H

/-- The snapshot records of the WAL's latest read-back state (`SaveSnapshot` appends to them). -/
def lastRecs {P : Params} (H : List (RS P)) : List Nat :=
  match H.getLast? with
  | some σ => σ.recs
  | none => []

/-- `<j>.snap.db` is there (I-S). -/
def snapsHas {P : Params} (d : DataAbs P) (j : Nat) : Prop := ∃ D, d.snaps j = some D

/-- **SnapAvail** (the hSC lead's (e), I-S): snapshot `j` is available in `d`. -/
abbrev SnapAvail {P : Params} (d : DataAbs P) (j : Nat) : Prop := dbOK P d j

/-- Release (`snap/db.go` `ReleaseSnapDBs`, `server.go:1119-1124`): delete every `<k>.snap.db` with `k < j`. -/
def releaseSnaps {P : Params} (s : Nat → Option (Data P)) (j : Nat) : Nat → Option (Data P) :=
  fun k => if k < j then none else s k

/-- `snaps` with `j` set (`SaveDBFrom`'s rename, `snap/db.go:39-80`). -/
def setSnap {P : Params} (s : Nat → Option (Data P)) (j : Nat) (D : Data P) : Nat → Option (Data P) :=
  fun k => if k = j then some D else s k

/-- **The rename of `<j>.snap.db` over `db` made durable** (`backend.go:66-79`, `syncDir`): the directory after it.
Also a crash's third outcome (`dataAbsCrash`). `db` is now the received image `j` (`prov := some j`). -/
def renamed {P : Params} (d : DataAbs P) (j : Nat) (D : Data P) : DataAbs P :=
  { db := some D, pend := none, snaps := eraseSnap P d.snaps j, ren := none, prov := some j }

section joint
variable {P}

/-- **The WAL has a synced record** (I-W; ledger 2026-12-11, route (i), 7eba5dbb8d): its sync mark is at least 1. D13
renames after the durable read (`bootstrap.go:527`), D14 after `notifyc` (raft's Ready synced, `raft.go:291`). -/
def walSyncedPos (w : WalAbsG P.Md (RS P)) : Prop := ∃ md H m, w = .made md H m ∧ 1 ≤ m

/-- **The data/WAL joint slice** (I-S; ledgers 2026-12-11 "K1 joint slice `WDOk`", its route (i) amendment 7eba5dbb8d,
amendment 3's G2 417e3883d6, amendment 5 ebc08f33148): a received image is renamed into place only once the WAL's
durable commit covers it. At a restart, `RecoverSnapshotBackend` renames the WAL's snapshot `k`, chosen by
`wal.ValidSnapshotEntries` among those at most the last durable hard state's commit (`bootstrap.go:527`,
`wal.go:1122-1130`); at a live install, `applySnapshot` renames only after `<-apply.notifyc`, once raft's Ready carrying
the snapshot and a commit `≥ k` is synced (`raft.go:291`). So, for a rename in flight (`ren = some k`) and for the
provenance of `db` (`prov = some j`: the received image renamed at `j`), the index is at most the WAL's durable commit,
and the WAL has a synced record if it is positive (a commit lower bound `j > 0` is issued only after a `Sync`; at `0`
`walDurCommitGe` is trivial).

Only the WAL's facts (amendment 5): the restart (C12, `bootstrap.go:782-842`) reads the backend's index tied to `j`
off the backend's own certificate (`dsRt`'s `r = some (metaIdx D)`), and the backend's index may pass `j` while the
provenance is kept (the opened backend's commits before a crash). Nothing is said of a `db` the payload committed
(`prov = none`): etcd's apply runs concurrently with the WAL's `Save`, so its index can exceed the durable commit; the
restart reads the raft-term key for it. -/
def WDOk (w : WalAbsG P.Md (RS P)) (d : DataAbs P) : Prop :=
  (∀ k, d.ren = some k → walDurCommitGe w k ∧ (0 < k → walSyncedPos w)) ∧
  ∀ j, d.prov = some j → walDurCommitGe w j ∧ (0 < j → walSyncedPos w)

end joint

/-- **The node's steps: the developer's events.** -/
inductive Step : Node P → Node P → Prop
  /-- The cluster commits more entries (environment; raft's safety: `isCommittedLogLb` grows). -/
  | clusterCommit (n : Node P) (es : List P.Ent) : Step n { n with C := n.C ++ es }
  /-- raft learns a higher commit (`raft.go`, `raftLog.commitTo`): a committed index. -/
  | raftLearn (n : Node P) (r : Run P) (rc' : Nat) (hr : n.run = some r) (h1 : r.rc ≤ rc') (h2 : rc' ≤ n.C.length) :
      Step n { n with run := some { r with rc := rc' } }
  /-- **Receive snapshot**: `SaveDBFrom` writes `<j>.snap.db` durably (`http.go:279`, `snap/db.go:39-80`), the leader's
  merged image (`createMergedSnapshotMessage`: an `Img` by the leader's I-B, at a consistent index ≥ `j`). -/
  | receiveSnap (n : Node P) (r : Run P) (j : Nat) (D : Data P) (hr : n.run = some r) (hI : Img P n.C D)
      (hj : j ≤ D.ci) (hren : n.d.ren ≠ some j) :
      Step n { n with d := { n.d with snaps := setSnap n.d.snaps j D } }
  /-- **raft accepts a received snapshot** (`http.go:307` `Process` → raft `restore`, which refuses one at or below
  its commit index, raft `raft.go` `restore`); its `.snap.db` is on disk already (`http.go:279` before `:307`). -/
  | accept (n : Node P) (r : Run P) (j : Nat) (hr : n.run = some r) (hj : r.rc < j) (hjC : j ≤ n.C.length)
      (hs : snapsHas n.d j) :
      Step n { n with run := some { r with rc := j, pend := r.pend ++ [j] } }
  /-- **Ready save** (`raft.go:276`, `storage.Save` → `wal.Save`): a write the WAL reads back as `σ` (I-W). -/
  | saveReady (n : Node P) (r : Run P) (md : P.Md) (H : List (RS P)) (m : Nat) (σ : RS P) (hr : n.run = some r)
      (hw : n.w = .made md H m) (hσ : walOk P n.C σ) (hrecs : σ.recs = lastRecs H)
      (hmono : ∀ τ, H.getLast? = some τ → τ.commit ≤ σ.commit) :
      Step n { n with w := .made md (H ++ [σ]) m }
  /-- **Own snapshot's record** (`server.go:2134-2160`: `KV().Commit()` first, so every backend held is at least `j`,
  then `SaveSnap` at the applied index). -/
  | saveSnapOwn (n : Node P) (r : Run P) (md : P.Md) (H : List (RS P)) (m : Nat) (σ : RS P) (j : Nat)
      (hr : n.run = some r) (hw : n.w = .made md H m) (hσ : walOk P n.C σ) (hrecs : σ.recs = lastRecs H ++ [j])
      (hja : j ≤ r.appliedi) (hjd : ∀ D, durOut P n.d D → j ≤ D.ci)
      (hmono : ∀ τ, H.getLast? = some τ → τ.commit ≤ σ.commit) :
      Step n { n with w := .made md (H ++ [σ]) m }
  /-- **Received snapshot's record** (`raft.go:267-273`, `storage.SaveSnap`), for a snapshot raft accepted. -/
  | saveSnapRecv (n : Node P) (r : Run P) (md : P.Md) (H : List (RS P)) (m : Nat) (σ : RS P) (j : Nat)
      (hr : n.run = some r) (hw : n.w = .made md H m) (hσ : walOk P n.C σ) (hrecs : σ.recs = lastRecs H ++ [j])
      (hj : j ∈ r.pend) (hmono : ∀ τ, H.getLast? = some τ → τ.commit ≤ σ.commit) :
      Step n { n with w := .made md (H ++ [σ]) m }
  /-- **Sync** (`wal.Sync`, `raft.go:284-297`; `Save`'s own `MustSync` sync, `wal.go:1539-1546`). -/
  | walSync (n : Node P) (md : P.Md) (H : List (RS P)) (m : Nat) (hw : n.w = .made md H m) :
      Step n { n with w := .made md H H.length }
  /-- **Apply session of a new entry** (`server.go:1945-1991`; the post-lock hook sets `ciMem`, `server.go:2491-2496`):
  the next committed entry (`i = appliedi + 1 > ciMem`), handed out by raft (`i ≤ rc`) before any accepted snapshot
  (`raft.go:240-255`'s order). **`hLC`: the LeaseCheckpoint premise** (design §2, "at most one checkpoint per
  `LeaseCheckpoint` entry"; `issues/etcd-lease-checkpoint-entry-half-applied.md`): the entry takes at most one
  batch-lock session, so no commit lands inside it. -/
  | applyNew (n : Node P) (r : Run P) (e : P.Ent) (hr : n.run = some r) (he : n.C[r.appliedi]? = some e)
      (hnew : r.ciMem < r.appliedi + 1) (hrc : r.appliedi + 1 ≤ r.rc) (hpend : ∀ j ∈ r.pend, r.appliedi + 1 < j)
      (hLC : P.sessions e ≤ 1) :
      Step n { n with
        run := some { r with
          ciMem := r.appliedi + 1, view := P.applyE r.view e,
          vconf := P.confAt (n.C.take (r.appliedi + 1)), appliedi := r.appliedi + 1 } }
  /-- **Replay of an entry at or below CI**: v2 only (`server.go:1946-1952`, `shouldApplyV3` false). -/
  | applySkip (n : Node P) (r : Run P) (hr : n.run = some r) (hle : r.appliedi + 1 ≤ r.ciMem)
      (hrc : r.appliedi + 1 ≤ r.rc) (hpend : ∀ j ∈ r.pend, r.appliedi + 1 < j) :
      Step n { n with run := some { r with appliedi := r.appliedi + 1 } }
  /-- **ConfState set ahead** (`server.go:2068` `SetConfState` before the membership session moves CI; Img (b)). -/
  | confAhead (n : Node P) (r : Run P) (hr : n.run = some r) (heq : r.ciMem = r.appliedi)
      (hrc : r.ciMem + 1 ≤ r.rc) :
      Step n { n with run := some { r with vconf := P.confAt (n.C.take (r.ciMem + 1)) } }
  /-- **E1: one compaction batch** (`kvstore_compaction.go:50-96`). -/
  | compact (n : Node P) (r : Run P) (kv' : P.KV) (hr : n.run = some r) (hc : P.compactStep r.view kv') :
      Step n { n with run := some { r with view := kv' } }
  /-- **E2: `CreateMetaBucket`** on the running view (`bootstrap.go:341`; at restart the bucket exists). -/
  | metaWrite (n : Node P) (r : Run P) (hr : n.run = some r) :
      Step n { n with run := some { r with view := P.createMeta r.view } }
  /-- **A backend commit's write** (`batch_tx.go:381-384`, under the lock; `hooks.go:45-54` writes `ciMem`;
  `tx.go:615-624` write before its fdatasync). -/
  | commitWrite (n : Node P) (r : Run P) (hr : n.run = some r) :
      Step n { n with d := { n.d with pend := some r.data } }
  /-- **A backend commit's sync** (`tx.go:615-624`): bbolt's atomic commit lands; `db` is the payload's (`prov := none`). -/
  | commitSync (n : Node P) (D : Data P) (hp : n.d.pend = some D) :
      Step n { n with d := { n.d with db := some D, pend := none, prov := none } }
  /-- **Install, the rename** (`server.go:1068-1078` → `OpenSnapshotBackend`, `backend.go:70`), of the next accepted
  snapshot, after `notifyc` (`server.go:1069`); `server.go:1058` panics unless `j > appliedi`. -/
  | installStart (n : Node P) (r : Run P) (j : Nat) (rest : List Nat) (hr : n.run = some r) (hp : r.pend = j :: rest)
      (hren : n.d.ren = none) (hs : snapsHas n.d j) (hj : r.appliedi < j)
      (hwd : walDurCommitGe n.w j) (hsy : 0 < j → walSyncedPos n.w) :
      Step n { n with d := { n.d with ren := some j } }
  /-- **Install, the directory fsync and the switch** (`backend.go:74-77`; `server.go:1083-1110`: `SetBackend`,
  `kv.Restore`, `s.be = newbe`). -/
  | installDone (n : Node P) (r : Run P) (j : Nat) (rest : List Nat) (D : Data P) (hr : n.run = some r)
      (hp : r.pend = j :: rest) (hren : n.d.ren = some j) (hD : n.d.snaps j = some D) :
      Step n { n with
        d := renamed n.d j D,
        run := some { r with
          ciMem := D.ci, view := D.kv, vconf := D.conf, appliedi := j, pend := rest,
          lastInst := j } }
  /-- **Release** (`server.go:1119-1124` → `ReleaseSnapDBs`): the `.snap.db` files below the installed snapshot. -/
  | release (n : Node P) (r : Run P) (hr : n.run = some r) :
      Step n { n with d := { n.d with snaps := releaseSnaps n.d.snaps r.lastInst } }
  /-- **Boot: `bootstrapBackend` creates the backend** (`bootstrap.go:323-340`), with no saved WAL: a boot stage, and
  pre-`Create` with no WAL (I-F, D3-13: the open writes only the meta bucket, `bootstrap.go:341`). -/
  | bootOpen (n : Node P) (D : Data P) (hrun : n.run = none) (hH : hist n.w = []) (hdb : n.d.db = none)
      (hD : bootStage P D) (hpre : n.w = .none → preCreate P D) :
      Step n { n with d := { n.d with db := some D } }
  /-- **Boot: a constructor's `ForceCommit` of index-0 boot data** (`mvcc.New`, the auth store; `bootstrap.go:588`).
  With no WAL only pre-`Create` data is committed (I-F, D3-13: `Finalize` and the constructors run after `wal.Create`,
  `bootstrap.go:118` before `:126`; `server/auth/store.go:998-1020`). -/
  | bootCommit (n : Node P) (D : Data P) (hrun : n.run = none) (hH : hist n.w = []) (hD : bootStage P D)
      (hpre : n.w = .none → preCreate P D) :
      Step n { n with d := { n.d with pend := some D } }
  /-- **Boot: `removeBackendDurably`** of an unsaved WAL's backend (`bootstrap.go:89-90, 302-320`). -/
  | removeBackend (n : Node P) (md : P.Md) (H : List (RS P)) (m : Nat) (hrun : n.run = none) (hw : n.w = .made md H m)
      (hb : allBlank P H) :
      Step n { n with d := { n.d with db := none, pend := none, prov := none } }
  /-- **Boot: `wal.Discard`** after the removal (`bootstrap.go:92-94`, `unsaved.go:105-122`). -/
  | discard (n : Node P) (md : P.Md) (H : List (RS P)) (m : Nat) (hrun : n.run = none) (hw : n.w = .made md H m)
      (hb : allBlank P H)
      (hdb : n.d.db = none) (hp : n.d.pend = none) :
      Step n { n with w := .none }
  /-- **Boot: `wal.Create`** (`wal.go:131-287`, durable at `:269`). -/
  | create (n : Node P) (md : P.Md) (hrun : n.run = none) (hH : hist n.w = []) :
      Step n { n with w := .made md [] 0 }
  /-- **Boot: the fresh start** (`bootstrapRaftFromCluster` → `StartNode`, `bootstrap.go:620-677`; raft's bootstrap
  log is committed, raft `bootstrap.go:77`: a cluster premise, `rc0 ≤ |C|`). -/
  | startFresh (n : Node P) (md : P.Md) (m : Nat) (D : Data P) (rc0 : Nat) (hrun : n.run = none)
      (hw : n.w = .made md [] m) (hdb : n.d.db = some D) (hall : ∀ D', durOut P n.d D' → bootStage P D')
      (hrc : rc0 ≤ n.C.length) :
      Step n { n with run := some ⟨D.ci, D.kv, D.conf, 0, rc0, [], 0⟩ }
  /-- **Boot: `RecoverSnapshotBackend`'s rename** (`backend.go:109-125`, at `bootstrap.go:513-554`'s newest valid
  record), when the backend is below it. Go panics if `<j>.snap.db` is missing: `snapsHas` is I-S's content
  (`recover_ok` proves it holds). -/
  | bootRecoverSnap (n : Node P) (md : P.Md) (H : List (RS P)) (m : Nat) (σ : RS P) (D : Data P)
      (hrun : n.run = none) (hw : n.w = .made md H m) (hσ : H.getLast? = some σ) (hdb : n.d.db = some D)
      (hp : n.d.pend = none) (hren : n.d.ren = none) (hlt : D.ci < σ.snapIdx) (hs : snapsHas n.d σ.snapIdx)
      (hm : 1 ≤ m) (hc : walDurCommitGe n.w σ.snapIdx) :
      Step n { n with d := { n.d with ren := some σ.snapIdx } }
  /-- **Boot: the rename's directory fsync** (`backend.go:74-77`). -/
  | bootRenameDone (n : Node P) (j : Nat) (D : Data P) (hrun : n.run = none) (hren : n.d.ren = some j)
      (hD : n.d.snaps j = some D) :
      Step n { n with d := renamed n.d j D }
  /-- **Boot: a WAL write at restart, synced**: `catchUpWithBackend` (`bootstrap.go:751-842`: a snapshot record at
  `ci`, a hard state at `ci`) and `RecordSnapshotDrop` (`bootstrap.go:880`, records above the commit dropped). Its
  records are the old ones or at most the backend's `ci`; its read-back state is raft's (I-W, I-CU). -/
  | bootWalWrite (n : Node P) (md : P.Md) (H : List (RS P)) (m : Nat) (σ σ' : RS P) (D : Data P)
      (hrun : n.run = none) (hw : n.w = .made md H m) (hσ : H.getLast? = some σ) (hdb : n.d.db = some D)
      (hp : n.d.pend = none) (hren : n.d.ren = none) (hσ' : walOk P n.C σ')
      (hrecs : ∀ j ∈ σ'.recs, j ∈ σ.recs ∨ j ≤ D.ci) (hmono : σ.commit ≤ σ'.commit) :
      Step n { n with w := .made md (H ++ [σ']) (H.length + 1) }
  /-- **Boot: the restart** (`RestartNode`; the apply loop from the WAL's snapshot, `server.go`'s `etcdProgress`):
  after catch-up the backend is at most the WAL's commit. -/
  | startRestart (n : Node P) (md : P.Md) (H : List (RS P)) (σ : RS P) (D : Data P) (hrun : n.run = none)
      (hw : n.w = .made md H H.length) (hσ : H.getLast? = some σ) (hdb : n.d.db = some D) (hp : n.d.pend = none)
      (hren : n.d.ren = none) (hsi : σ.snapIdx ≤ D.ci) (hci : D.ci ≤ σ.commit) :
      Step n { n with run := some ⟨D.ci, D.kv, D.conf, σ.snapIdx, σ.commit, [], 0⟩ }
  /-- **Crash**: the volatile state is lost; the WAL and the data directory crash (`walAbsCrashG`, `dataAbsCrash`). -/
  | crash (n : Node P) (w' : WalAbsG P.Md (RS P)) (d' : DataAbs P) (hw : walAbsCrashG n.w w')
      (hd : dataAbsCrash P n.d d') :
      Step n { n with w := w', d := d', run := none }

/-- **The run's invariants** (I-L and the bookkeeping that keeps I-S through installs). -/
structure RunInv (C : List P.Ent) (w : WalAbsG P.Md (RS P)) (d : DataAbs P) (r : Run P) : Prop where
  wnn : w ≠ .none
  dbs : d.db ≠ none
  /-- **I-L** (design §2, per session; atomic sessions under `hLC`): the batch view is an image at `ciMem`. -/
  iL : Img P C r.data
  rcC : r.rc ≤ C.length
  apC : r.appliedi ≤ r.ciMem
  apR : r.appliedi ≤ r.rc
  /-- The durable backends are at most `ciMem` (every commit writes `ciMem`, which only grows between installs). -/
  dle : ∀ D, durOut P d D → D.ci ≤ r.ciMem
  liC : r.lastInst ≤ r.ciMem
  liR : r.lastInst ≤ r.rc
  lid : ∀ D, durOut P d D → r.lastInst ≤ D.ci
  pSort : r.pend.Pairwise (· < ·)
  pOK : ∀ j ∈ r.pend, snapsHas d j ∧ r.appliedi < j ∧ j ≤ r.rc ∧ r.lastInst < j
  /-- Every snapshot record is at most raft's commit, or its image is on disk. -/
  rRec : ∀ σ ∈ hist w, ∀ j ∈ σ.recs, j ≤ r.rc ∨ snapsHas d j
  /-- Every snapshot record above an accepted snapshot has its image on disk. -/
  rPend : ∀ j ∈ r.pend, ∀ σ ∈ hist w, ∀ j' ∈ σ.recs, j' ≤ j ∨ snapsHas d j'
  renP : ∀ k, d.ren = some k → k ∈ r.pend

/-- **`NodeInv`: I-R … I-N as one predicate.** I-R/I-W: `wf`, `iW`; I-B: `iB`, `iBs`; I-S: `iS`; I-F: `iF`;
the rename's own: `renI`, `renBoot`; the run: `RunInv` (I-L). (I-CU is `bootWalWrite`'s `walOk` premise; I-M is `Img`'s
ConfState clause; I-N is not needed by these invariants once I-F's unsaved arm is any `Img`: K1 finding F1.) -/
structure NodeInv (n : Node P) : Prop where
  wf : ∀ md H m, n.w = .made md H m → m ≤ H.length
  /-- I-W: every read-back state is committed up to its commit index. -/
  iW : ∀ σ ∈ hist n.w, walOk P n.C σ
  /-- I-B: every backend held is an image. -/
  iB : ∀ D, durOut P n.d D → Img P n.C D
  /-- I-B for received images, at least their name's index (`createMergedSnapshotMessage`). -/
  iBs : ∀ j D, n.d.snaps j = some D → Img P n.C D ∧ j ≤ D.ci
  /-- I-S: every snapshot record's backend is available. -/
  iS : ∀ σ ∈ hist n.w, ∀ j ∈ σ.recs, dbOK P n.d j
  /-- I-F, revised. -/
  iF : IF P n.C n.w n.d
  /-- A WAL with a `Save` that wrote something has a backend. -/
  born : ¬ allBlank P (hist n.w) → n.d.db ≠ none
  renI : ∀ k, n.d.ren = some k → snapsHas n.d k ∧ ∀ σ ∈ hist n.w, ∀ j' ∈ σ.recs, j' ≤ k ∨ snapsHas n.d j'
  renBoot : n.run = none → ∀ k, n.d.ren = some k → ¬ allBlank P (hist n.w)
  runI : ∀ r, n.run = some r → RunInv P n.C n.w n.d r
  /-- **I-S, the joint data/WAL slice** (`WDOk`; ledgers 7eba5dbb8d, amendment 3 417e3883d6): a rename in flight and the
  provenance of `db` are below the WAL's durable commit. -/
  wdok : WDOk n.w n.d

/-! ## Lemmas -/

section lemmas
variable {P}

theorem mem_lastRecs {H : List (RS P)} {j : Nat} (h : j ∈ lastRecs H) : ∃ σ ∈ H, j ∈ σ.recs := by
  unfold lastRecs at h
  split at h
  · rename_i σ hσ; exact ⟨σ, List.mem_of_getLast? hσ, h⟩
  · cases h

theorem mem_hist_append {H : List (RS P)} {σ τ : RS P} (h : τ ∈ H ++ [σ]) : τ ∈ H ∨ τ = σ := by
  simpa using h

theorem durOut_set {d : DataAbs P} {D D' : Data P} (h : durOut P { d with pend := some D' } D) :
    durOut P d D ∨ D = D' := by
  rcases h with h | h
  · exact .inl (.inl h)
  · cases h; exact .inr rfl

theorem durOut_sync {d : DataAbs P} {D D' : Data P} (hp : d.pend = some D')
    (h : durOut P { d with db := some D', pend := none } D) : durOut P d D := by
  rcases h with h | h
  · cases h; exact .inr hp
  · cases h

theorem durOut_renamed {d : DataAbs P} {j : Nat} {D D' : Data P} (h : durOut P (renamed d j D') D) : D = D' := by
  rcases h with h | h
  · cases h; rfl
  · cases h

/-- **SnapAvail through the rename** (the hSC lead's (e); `backend.go:66-79`): after `<j>.snap.db` is renamed over
`db`, a record `j'` is available if it is at most `j` or its own image is there (whatever was available before). -/
theorem dbOK_renamed {d : DataAbs P} {j j' : Nat} {D : Data P} (hD : d.snaps j = some D) (hj : j ≤ D.ci)
    (hrec : j' ≤ j ∨ snapsHas d j') : dbOK P (renamed d j D) j' := by
  by_cases hjj : j' = j
  · subst hjj; left; intro D' hD'; rw [durOut_renamed hD']; exact hj
  · rcases hrec with hle | ⟨D', hs⟩
    · left; intro D' hD'; rw [durOut_renamed hD']; omega
    · right; exact ⟨D', by simp [renamed, eraseSnap, hjj, hs]⟩

theorem snapsHas_renamed {d : DataAbs P} {j j' : Nat} {D : Data P} (hne : j' ≠ j) (h : snapsHas d j') :
    snapsHas (renamed d j D) j' := by
  obtain ⟨D', hs⟩ := h; exact ⟨D', by simp [renamed, eraseSnap, hne, hs]⟩

theorem snaps_renamed {d : DataAbs P} {j k : Nat} {D D' : Data P} (h : (renamed d j D).snaps k = some D') :
    d.snaps k = some D' := by
  simp only [renamed, eraseSnap] at h; split at h
  · cases h
  · exact h

/-- **SnapAvail at 0** (the hSC lead's `IF_snap0.law`: `wal.Create`'s snapshot record at index 0, `wal.go:181`): always
available. -/
theorem dbOK_zero (d : DataAbs P) : dbOK P d 0 := .inl fun _ _ => Nat.zero_le _

/-- **SnapAvail through a crash** (the hSC lead's (e)). -/
theorem dbOK_crash {d d' : DataAbs P} (hc : dataAbsCrash P d d') {j' : Nat}
    (hsn : ∀ j D, d.snaps j = some D → j ≤ D.ci)
    (hren : ∀ k, d.ren = some k → j' ≤ k ∨ snapsHas d j') (h : dbOK P d j') : dbOK P d' j' := by
  rcases hc with rfl | ⟨D', hp, rfl⟩ | ⟨k, D', hr, hs, rfl⟩
  · rcases h with h | h
    · left; intro D hD; rcases hD with h' | h'
      · exact h D (.inl h')
      · cases h'
    · exact .inr h
  · rcases h with h | h
    · left; intro D hD; rcases hD with h' | h'
      · cases h'; exact h _ (.inr hp)
      · cases h'
    · exact .inr h
  · exact dbOK_renamed hs (hsn k D' hs) (hren k hr)

/-- **SnapAvail through Release** (the hSC lead's (e), `server.go:1119-1124`): premise, every backend held is at least
the released index. -/
theorem dbOK_release {d : DataAbs P} {j0 j : Nat} (hge : ∀ D, durOut P d D → j0 ≤ D.ci) (h : dbOK P d j) :
    dbOK P { d with snaps := releaseSnaps d.snaps j0 } j := by
  rcases h with h | ⟨D, hs⟩
  · exact .inl h
  · by_cases hj : j < j0
    · left; intro D' hD'; have := hge D' hD'; omega
    · right; exact ⟨D, by simp [releaseSnaps, hj, hs]⟩

/-- **`DataOk`** (design §4 "Definitions"): every backend and received image held is an image. -/
def DataOk (C : List P.Ent) (d : DataAbs P) : Prop :=
  (∀ D, durOut P d D → Img P C D) ∧ ∀ j D, d.snaps j = some D → Img P C D

/-- **(b) for K2-boot: after `Create`, I-F at the unsaved WAL with the received images' I-B gives `DataOk`.** -/
theorem IF_unsaved_dataOk {C : List P.Ent} {md : P.Md} {m : Nat} {d : DataAbs P} (h : IF P C (.made md [] m) d)
    (hs : ∀ j D, d.snaps j = some D → Img P C D) : DataOk C d := ⟨h allBlank_nil, hs⟩

/-- **`IF_unborn`** (K2-restart's law, same as K1 finding F1): at an unsaved WAL, I-F is `DataOk`'s first half. -/
theorem IF_unborn {C : List P.Ent} (md : P.Md) (m : Nat) {d : DataAbs P} (h : DataOk C d) :
    IF P C (.made md [] m) d := fun _ => h.1

/-- **(4) I-F through a crash** (the hSC lead's request for K2-boot): with no rename in flight at a WAL with no
`Save`, and I-B, I-F holds after any crash of the two components. -/
theorem IF_crash {C : List P.Ent} {w w' : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (hw : walAbsCrashG w w')
    (hd : dataAbsCrash P d d') (hI : IF P C w d) (hB : ∀ D, durOut P d D → Img P C D)
    (hBs : ∀ j D, d.snaps j = some D → Img P C D) (hnone : w = .none → d.ren = none) : IF P C w' d' := by
  cases w with
  | none =>
    cases hw
    intro D hD
    rcases durOut_crash hd hD with h | ⟨j, hj, -⟩
    · exact hI D h
    · rw [hnone rfl] at hj; cases hj
  | made md H m =>
    obtain ⟨j, -, -, rfl⟩ := hw
    intro _ D hD
    rcases durOut_crash hd hD with h | ⟨k, -, hk⟩
    · exact hB D h
    · exact hBs k D hk

theorem IF_mono {C : List P.Ent} (es : List P.Ent) {w : WalAbsG P.Md (RS P)} {d : DataAbs P} (h : IF P C w d) :
    IF P (C ++ es) w d := by
  rcases w with _ | ⟨md, H, m⟩
  · exact h
  · intro hb D hD; exact Img_mono es (h hb D hD)

/-- I-F is about the backends held only. -/
theorem IF_congr {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (hsub : ∀ D, durOut P d' D → durOut P d D)
    (h : IF P C w d) : IF P C w d' := by
  rcases w with _ | ⟨md, H, m⟩
  · intro D hD; exact h D (hsub D hD)
  · intro hb D hD; exact h hb D (hsub D hD)

end lemmas

/-! ## Theorem (1): every step preserves `NodeInv` -/

section jointLemmas
variable {P}

/-! ## The joint data/WAL slice's steps (`step_inv`'s `wdok` field) -/

/-- A crash keeps the WAL's durable commit lower bounds (a prefix at least the synced one survives). -/
theorem walDurCommitGe_crashK {w w' : WalAbsG P.Md (RS P)} {j : Nat} (h : walDurCommitGe w j)
    (hw : walAbsCrashG w w') : walDurCommitGe w' j := by
  rcases w with _ | ⟨md, H, m⟩
  · cases hw; intro md H m h; cases h
  · obtain ⟨n, hmn, hn, rfl⟩ := hw
    intro md' H' m' he i hi hle
    cases he
    have hi' : i < H.length := by simp at hi; omega
    have := h md H m rfl i hi' (by omega)
    simpa [List.getElem_take] using this

/-- A crash keeps a synced record (the kept prefix is at least the synced one, and synced). -/
theorem walSyncedPos_crash {w w' : WalAbsG P.Md (RS P)} (h : walSyncedPos w) (hw : walAbsCrashG w w') :
    walSyncedPos w' := by
  obtain ⟨md, H, m, rfl, hm⟩ := h
  obtain ⟨n, hmn, -, rfl⟩ := hw
  exact ⟨md, _, n, rfl, by omega⟩

/-- No synced record in a WAL with no record (`NodeInv.wf`'s `m ≤ |H|`). -/
theorem not_walSyncedPos_of_nil {w : WalAbsG P.Md (RS P)} (hwf : ∀ md H m, w = .made md H m → m ≤ H.length)
    (hH : hist w = []) : ¬ walSyncedPos w := by
  rintro ⟨md, H, m, rfl, hm⟩
  have := hwf md H m rfl
  simp [hist] at hH; subst hH; simp at this; omega

/-- **An append after the last read keeps the durable commit's lower bounds** (amendment 3's G1: the appended read's
commit is at least the last one's; raft never lowers its commit), at a synced mark `m ≥ 1` within the history when
`j > 0`. -/
theorem walDurCommitGe_append {md : P.Md} {H : List (RS P)} {m m' : Nat} {σ : RS P} {j : Nat}
    (h : walDurCommitGe (.made md H m) j) (h1 : 0 < j → 1 ≤ m) (hmH : m ≤ H.length) (hm' : m ≤ m')
    (hmono : ∀ τ, H.getLast? = some τ → τ.commit ≤ σ.commit) : walDurCommitGe (.made md (H ++ [σ]) m') j := by
  intro md' H' m'' he i hi hle
  cases he
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Nat.zero_le _
  have h1 := h1 hj0
  by_cases hiH : i < H.length
  · rw [List.getElem_append_left hiH]; exact h md H m rfl i hiH (by omega)
  · have hi' : i = H.length := by simp at hi; omega
    subst hi'
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have hlt : H.length - 1 < H.length := by omega
    have hj := h md H m rfl (H.length - 1) hlt (by omega)
    have hl : H.getLast? = some (H[H.length - 1]'hlt) := by
      rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem hlt
    exact Nat.le_trans hj (hmono _ hl)

/-- `wal.Sync` keeps the durable commit's lower bounds (only the last read is constrained now, and it was). -/
theorem walDurCommitGe_sync {md : P.Md} {H : List (RS P)} {m : Nat} {j : Nat}
    (h : walDurCommitGe (.made md H m) j) (hmH : m ≤ H.length) : walDurCommitGe (.made md H H.length) j := by
  intro md' H' m' he i hi hle
  cases he
  exact h md H m rfl i hi (by omega)

/-- **Crash, the joint slice** (`step_inv`'s `crash` case): the provenance is the crash's own choice
(`dataAbsCrash`): kept with `db`, `none` for the pending commit's data, `some k` for the renamed image. -/
theorem WDOk_crash {w w' : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (h : WDOk w d)
    (hw : walAbsCrashG w w') (hd : dataAbsCrash P d d') : WDOk w' d' := by
  obtain ⟨hR, hr⟩ := h
  rcases hd with rfl | ⟨D, -, rfl⟩ | ⟨k, D, hk, hD, rfl⟩
  · refine ⟨fun k hk => by simp at hk, fun j hj => ?_⟩
    obtain ⟨a, b⟩ := hr j hj
    exact ⟨walDurCommitGe_crashK a hw, fun h0 => walSyncedPos_crash (b h0) hw⟩
  · exact ⟨fun k hk => by simp at hk, fun j hj => by simp at hj⟩
  · refine ⟨fun k' hk' => by simp at hk', fun j hj => ?_⟩
    simp only [Option.some.injEq] at hj; subst hj
    obtain ⟨a, b⟩ := hR k hk
    exact ⟨walDurCommitGe_crashK a hw, fun h0 => walSyncedPos_crash (b h0) hw⟩

/-- **Install, the rename** (`step_inv`'s `installStart` and `bootRecoverSnap` cases): the WAL's durable commit covers
the renamed index and the WAL has a synced record (D14: the Ready synced at `notifyc`; D13: `ValidSnapshotEntries`;
amendments 2 and 3). -/
theorem WDOk_renameStart {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {k : Nat} (h : WDOk w d)
    (hk : walDurCommitGe w k) (hsy : 0 < k → walSyncedPos w) :
    WDOk w { d with ren := some k } :=
  ⟨fun k' hk' => by cases hk'; exact ⟨hk, hsy⟩, h.2⟩

/-- **Install, the directory fsync** (`step_inv`'s `installDone` and `bootRenameDone` cases): `db` is now the received
image renamed at `j` (`renamed`'s `prov := some j`). -/
theorem WDOk_renameDone {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {j : Nat} {D : Data P}
    (h : WDOk w d) (hren : d.ren = some j) : WDOk w (renamed d j D) := by
  refine ⟨fun k hk => by simp [renamed] at hk, fun j' hj' => ?_⟩
  simp only [renamed, Option.some.injEq] at hj'; subst hj'
  exact h.1 _ hren

/-- **A step that replaces `db` by the payload's or removes it** (`step_inv`'s `commitSync` and `removeBackend` cases):
`prov := none`; the rename's row is kept with `ren`. -/
theorem WDOk_payload {w : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (h : WDOk w d)
    (hren : d'.ren = d.ren) (hp : d'.prov = none) : WDOk w d' :=
  ⟨fun k hk => by rw [hren] at hk; exact h.1 k hk, fun j hj => by rw [hp] at hj; cases hj⟩

/-- **A step that leaves the provenance and `ren` alone** (`step_inv`'s `commitWrite`, `bootOpen`, `bootCommit`,
`receiveSnap`, `release`, the WAL's steps), with the WAL's lower bounds and its synced record kept. -/
theorem WDOk_frame {w w' : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (h : WDOk w d)
    (hwk : ∀ j, walDurCommitGe w j → (0 < j → walSyncedPos w) → walDurCommitGe w' j)
    (hws : walSyncedPos w → walSyncedPos w') (hp : d'.prov = d.prov) (hren : d'.ren = d.ren) : WDOk w' d' := by
  refine ⟨fun k hk => ?_, fun j hj => ?_⟩
  · rw [hren] at hk
    obtain ⟨a, b⟩ := h.1 k hk
    exact ⟨hwk k a b, fun h0 => hws (b h0)⟩
  · rw [hp] at hj
    obtain ⟨a, b⟩ := h.2 j hj
    exact ⟨hwk j a b, fun h0 => hws (b h0)⟩

theorem walDurCommitGe_zero (w : WalAbsG P.Md (RS P)) : walDurCommitGe w 0 :=
  fun _ _ _ _ _ _ _ => Nat.zero_le _

theorem walSyncedPos_made {md : P.Md} {H : List (RS P)} {m : Nat} (h : walSyncedPos (.made md H m)) : 1 ≤ m := by
  obtain ⟨md', H', m', he, hm⟩ := h; cases he; exact hm

/-- **A WAL append keeps the slice** (`step_inv`'s `saveReady`, `saveSnapOwn`, `saveSnapRecv` cases; amendment 3's
G1: the appended read's commit is at least the last one's). -/
theorem WDOk_append {md : P.Md} {H : List (RS P)} {m : Nat} {σ : RS P} {d : DataAbs P}
    (h : WDOk (.made md H m) d) (hmH : m ≤ H.length) (hmono : ∀ τ, H.getLast? = some τ → τ.commit ≤ σ.commit) :
    WDOk (.made md (H ++ [σ]) m) d :=
  WDOk_frame h (fun _ a b => walDurCommitGe_append a (fun h0 => walSyncedPos_made (b h0)) hmH (Nat.le_refl _) hmono)
    (fun hs => ⟨md, _, m, rfl, walSyncedPos_made hs⟩) rfl rfl

/-- **A synced WAL write at boot keeps the slice** (`step_inv`'s `bootWalWrite` case; G1). -/
theorem WDOk_bootWrite {md : P.Md} {H : List (RS P)} {m : Nat} {σ' : RS P} {d : DataAbs P}
    (h : WDOk (.made md H m) d) (hmH : m ≤ H.length) (hmono : ∀ τ, H.getLast? = some τ → τ.commit ≤ σ'.commit) :
    WDOk (.made md (H ++ [σ']) (H.length + 1)) d :=
  WDOk_frame h (fun _ a b => walDurCommitGe_append a (fun h0 => walSyncedPos_made (b h0)) hmH (by omega) hmono)
    (fun _ => ⟨md, _, _, rfl, by omega⟩) rfl rfl

/-- **`wal.Sync` keeps the slice** (`step_inv`'s `walSync` case). -/
theorem WDOk_sync {md : P.Md} {H : List (RS P)} {m : Nat} {d : DataAbs P}
    (h : WDOk (.made md H m) d) (hmH : m ≤ H.length) : WDOk (.made md H H.length) d :=
  WDOk_frame h (fun _ a _ => walDurCommitGe_sync a hmH)
    (fun hs => ⟨md, _, _, rfl, by have := walSyncedPos_made hs; omega⟩) rfl rfl

/-- **A WAL with no synced record** (`step_inv`'s `create` and `discard` cases, with no rename in flight): the
provenance is at most `0`, where any WAL's durable commit covers it. -/
theorem WDOk_unsynced {w w' : WalAbsG P.Md (RS P)} {d : DataAbs P} (h : WDOk w d) (hns : ¬ walSyncedPos w)
    (hren : d.ren = none) : WDOk w' d := by
  refine ⟨fun k hk => by simp [hren] at hk, fun j hj => ?_⟩
  obtain ⟨-, b⟩ := h.2 j hj
  have hj0 : j = 0 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact h0
    · exact absurd (b h0) hns
  subst hj0
  exact ⟨walDurCommitGe_zero w', fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩

/-- **No rename and no provenance** (arm `U`'s laws, G4: `DA.fresh`, `DA.removed`, the fresh path's crashes,
amendment 4): the slice holds at any WAL. -/
theorem WDOk_of_none {w : WalAbsG P.Md (RS P)} {d : DataAbs P} (hren : d.ren = none) (hp : d.prov = none) :
    WDOk w d :=
  ⟨fun k hk => by simp [hren] at hk, fun j hj => by simp [hp] at hj⟩

/-- **The slice reads only `ren` and `prov`** of the data (arm `U`'s `IF_open`, G4). -/
theorem WDOk_congr {w : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (h : WDOk w d) (hp : d'.prov = d.prov)
    (hren : d'.ren = d.ren) : WDOk w d' :=
  WDOk_frame h (fun _ a _ => a) id hp hren

/-- **An unborn WAL has no synced record** (arm `U`, G4: none, or created with an empty history, `allBlank`, its sync
mark within it). -/
theorem not_walSyncedPos_unborn {w : WalAbsG P.Md (RS P)}
    (hw : w = .none ∨ ∃ md H m, w = .made md H m ∧ m ≤ H.length ∧ allBlank P H) : ¬ walSyncedPos w := by
  rintro ⟨md, H, m, rfl, hm⟩
  rcases hw with h | ⟨md', H', m', h, hle, hb⟩
  · cases h
  · cases h; rw [allBlank_iff] at hb; subst hb; simp at hle; omega

end jointLemmas

section step
variable {P}

theorem run_none_of_w_none {n : Node P} (h : NodeInv P n) (hw : n.w = .none) : n.run = none := by
  cases hr : n.run with
  | none => rfl
  | some r => exact absurd hw (h.runI r hr).wnn

theorem ren_none_of_allBlank {n : Node P} (h : NodeInv P n) (hrun : n.run = none) (hH : allBlank P (hist n.w)) :
    n.d.ren = none := by
  cases hr : n.d.ren with
  | none => rfl
  | some k => exact absurd hH (h.renBoot hrun k hr)

theorem ren_none_of_hist_nil {n : Node P} (h : NodeInv P n) (hrun : n.run = none) (hH : hist n.w = []) :
    n.d.ren = none := ren_none_of_allBlank h hrun (by rw [hH]; exact allBlank_nil)

/-- The common case of a step that changes only the run. -/
theorem inv_run_only {n : Node P} (r' : Run P) (h : NodeInv P n)
    (hR : RunInv P n.C n.w n.d r') : NodeInv P { n with run := some r' } where
  wf := h.wf
  iW := h.iW
  iB := h.iB
  iBs := h.iBs
  iS := h.iS
  iF := h.iF
  born := h.born
  renI := h.renI
  renBoot := fun h' => by cases h'
  runI := fun r'' hr'' => by cases hr''; exact hR
  wdok := h.wdok

theorem step_clusterCommit {n : Node P} (es : List P.Ent) (h : NodeInv P n) :
    NodeInv P { n with C := n.C ++ es } where
  wf := h.wf
  iW := fun σ hσ => walOk_mono es (h.iW σ hσ)
  iB := fun D hD => Img_mono es (h.iB D hD)
  iBs := fun j D hD => ⟨Img_mono es (h.iBs j D hD).1, (h.iBs j D hD).2⟩
  iS := h.iS
  iF := IF_mono es h.iF
  born := h.born
  renI := h.renI
  renBoot := h.renBoot
  wdok := h.wdok
  runI := fun r hr => by
    have R := h.runI r hr
    exact { R with
      iL := Img_mono es R.iL
      rcC := by simp; have := R.rcC; omega }

/-- **Theorem (1)**: every step of the node preserves `NodeInv`. -/
theorem step_inv {n n' : Node P} (h : NodeInv P n) (hs : Step P n n') : NodeInv P n' := by
  cases hs with
  | clusterCommit es => exact step_clusterCommit es h
  | raftLearn r rc' hr h1 h2 =>
    have R := h.runI r hr
    refine inv_run_only _ h { R with
      rcC := h2
      apR := by have := R.apR; simp; omega
      liR := by have := R.liR; simp; omega
      pOK := ?_
      rRec := ?_ }
    · intro j hj; obtain ⟨a, b, c, d⟩ := R.pOK j hj; exact ⟨a, b, by simp; omega, d⟩
    · intro σ hσ j hj; rcases R.rRec σ hσ j hj with h' | h'
      · left; simp; omega
      · exact .inr h'
  | receiveSnap r j D hr hI hj hren =>
    have R := h.runI r hr
    have hmono : ∀ k, snapsHas n.d k → snapsHas { n.d with snaps := setSnap n.d.snaps j D } k := by
      intro k ⟨D', hD'⟩
      by_cases hk : k = j
      · exact ⟨D, by simp [setSnap, hk]⟩
      · exact ⟨D', by simp [setSnap, hk, hD']⟩
    have hdur : ∀ D', durOut P { n.d with snaps := setSnap n.d.snaps j D } D' ↔ durOut P n.d D' := fun _ => Iff.rfl
    have hdb : ∀ k, dbOK P n.d k → dbOK P { n.d with snaps := setSnap n.d.snaps j D } k := by
      intro k hk; rcases hk with hk | hk
      · exact .inl hk
      · exact .inr (hmono k hk)
    exact {
      wf := h.wf, iW := h.iW, iB := h.iB
      iBs := by
        intro k D' hD'; simp only [setSnap] at hD'; split at hD'
        · cases hD'; subst_vars; exact ⟨hI, hj⟩
        · exact h.iBs k D' hD'
      iS := fun σ hσ k hk => hdb k (h.iS σ hσ k hk)
      iF := IF_congr (d := n.d) (fun D' hD' => hD') h.iF
      born := h.born
      renI := fun k hk => by
        obtain ⟨a, b⟩ := h.renI k hk
        exact ⟨hmono k a, fun σ hσ j' hj' => (b σ hσ j' hj').imp id (hmono j')⟩
      renBoot := h.renBoot
      wdok := WDOk_frame h.wdok (fun _ a _ => a) id rfl rfl
      runI := fun r' hr' => by
        rw [hr] at hr'; cases hr'
        exact { R with
          pOK := fun k hk => by obtain ⟨a, b⟩ := R.pOK k hk; exact ⟨hmono k a, b⟩
          rRec := fun σ hσ k hk => (R.rRec σ hσ k hk).imp id (hmono k)
          rPend := fun k hk σ hσ j' hj' => (R.rPend k hk σ hσ j' hj').imp id (hmono j') } }
  | accept r j hr hj hjC hs =>
    have R := h.runI r hr
    refine inv_run_only _ h { R with
      rcC := hjC
      apR := by have := R.apR; simp; omega
      liR := by have := R.liR; simp; omega
      pSort := ?_
      pOK := ?_
      rRec := ?_
      rPend := ?_
      renP := ?_ }
    · simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton, true_and]
      refine ⟨R.pSort, fun a ha b hb => ?_⟩
      subst hb; have := (R.pOK a ha).2.2.1; omega
    · intro k hk
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · obtain ⟨a, b, c, d⟩ := R.pOK k hk; exact ⟨a, b, by simp; omega, d⟩
      · exact ⟨hs, by have := R.apR; simp; omega, by simp, by have := R.liR; simp; omega⟩
    · intro σ hσ k hk; rcases R.rRec σ hσ k hk with h' | h'
      · left; simp; omega
      · exact .inr h'
    · intro k hk σ hσ j' hj'
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact R.rPend k hk σ hσ j' hj'
      · rcases R.rRec σ hσ j' hj' with h' | h'
        · left; omega
        · exact .inr h'
    · intro k hk; simp [R.renP k hk]
  | saveReady r md H m σ hr hw hσ hrecs hmono =>
    have R := h.runI r hr
    have hH : hist n.w = H := by rw [hw]; rfl
    have hmem : ∀ τ ∈ H ++ [σ], ∀ k ∈ τ.recs, ∃ τ' ∈ H, k ∈ τ'.recs := by
      intro τ hτ k hk
      rcases mem_hist_append hτ with hτ | rfl
      · exact ⟨τ, hτ, hk⟩
      · rw [hrecs] at hk; exact mem_lastRecs hk
    exact {
      wf := fun md' H' m' h' => by
        cases h'; have := h.wf md H m hw; simp; omega
      iW := fun τ hτ => by
        rcases mem_hist_append hτ with hτ | rfl
        · exact h.iW τ (hH ▸ hτ)
        · exact hσ
      iB := h.iB, iBs := h.iBs
      iS := fun τ hτ k hk => by
        obtain ⟨τ', h1, h2⟩ := hmem τ hτ k hk; exact h.iS τ' (hH ▸ h1) k h2
      iF := IF_made _ _ _ h.iB
      born := fun _ => R.dbs
      renI := fun k hk => by
        obtain ⟨a, b⟩ := h.renI k hk
        exact ⟨a, fun τ hτ j' hj' => by obtain ⟨τ', h1, h2⟩ := hmem τ hτ j' hj'; exact b τ' (hH ▸ h1) j' h2⟩
      renBoot := fun h' => by rw [hr] at h'; cases h'
      wdok := by show WDOk (.made md (H ++ [σ]) m) n.d; exact WDOk_append (by have := h.wdok; rwa [hw] at this) (h.wf md H m hw) hmono
      runI := fun r' hr' => by
        rw [hr] at hr'; cases hr'
        exact { R with
          wnn := by simp
          rRec := fun τ hτ k hk => by obtain ⟨τ', h1, h2⟩ := hmem τ hτ k hk; exact R.rRec τ' (hH ▸ h1) k h2
          rPend := fun j hj τ hτ k hk => by
            obtain ⟨τ', h1, h2⟩ := hmem τ hτ k hk; exact R.rPend j hj τ' (hH ▸ h1) k h2 } }
  | saveSnapOwn r md H m σ j hr hw hσ hrecs hja hjd hmono =>
    have R := h.runI r hr
    have hH : hist n.w = H := by rw [hw]; rfl
    have hmem : ∀ τ ∈ H ++ [σ], ∀ k ∈ τ.recs, (∃ τ' ∈ H, k ∈ τ'.recs) ∨ k = j := by
      intro τ hτ k hk
      rcases mem_hist_append hτ with hτ | rfl
      · exact .inl ⟨τ, hτ, hk⟩
      · rw [hrecs] at hk; simp only [List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact .inl (mem_lastRecs hk)
        · exact .inr rfl
    exact {
      wf := fun md' H' m' h' => by
        cases h'; have := h.wf md H m hw; simp; omega
      iW := fun τ hτ => by
        rcases mem_hist_append hτ with hτ | rfl
        · exact h.iW τ (hH ▸ hτ)
        · exact hσ
      iB := h.iB, iBs := h.iBs
      iS := fun τ hτ k hk => by
        rcases hmem τ hτ k hk with ⟨τ', h1, h2⟩ | rfl
        · exact h.iS τ' (hH ▸ h1) k h2
        · exact .inl hjd
      iF := IF_made _ _ _ h.iB
      born := fun _ => R.dbs
      renI := fun k hk => by
        obtain ⟨a, b⟩ := h.renI k hk
        refine ⟨a, fun τ hτ j' hj' => ?_⟩
        rcases hmem τ hτ j' hj' with ⟨τ', h1, h2⟩ | rfl
        · exact b τ' (hH ▸ h1) j' h2
        · left; have := (R.pOK k (R.renP k hk)).2.1; omega
      renBoot := fun h' => by rw [hr] at h'; cases h'
      wdok := by show WDOk (.made md (H ++ [σ]) m) n.d; exact WDOk_append (by have := h.wdok; rwa [hw] at this) (h.wf md H m hw) hmono
      runI := fun r' hr' => by
        rw [hr] at hr'; cases hr'
        exact { R with
          wnn := by simp
          rRec := fun τ hτ k hk => by
            rcases hmem τ hτ k hk with ⟨τ', h1, h2⟩ | rfl
            · exact R.rRec τ' (hH ▸ h1) k h2
            · left; have := R.apR; omega
          rPend := fun j2 hj2 τ hτ k hk => by
            rcases hmem τ hτ k hk with ⟨τ', h1, h2⟩ | rfl
            · exact R.rPend j2 hj2 τ' (hH ▸ h1) k h2
            · left; have := (R.pOK j2 hj2).2.1; omega } }
  | saveSnapRecv r md H m σ j hr hw hσ hrecs hj hmono =>
    have R := h.runI r hr
    have hH : hist n.w = H := by rw [hw]; rfl
    have hsj : snapsHas n.d j := (R.pOK j hj).1
    have hmem : ∀ τ ∈ H ++ [σ], ∀ k ∈ τ.recs, (∃ τ' ∈ H, k ∈ τ'.recs) ∨ k = j := by
      intro τ hτ k hk
      rcases mem_hist_append hτ with hτ | rfl
      · exact .inl ⟨τ, hτ, hk⟩
      · rw [hrecs] at hk; simp only [List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact .inl (mem_lastRecs hk)
        · exact .inr rfl
    exact {
      wf := fun md' H' m' h' => by
        cases h'; have := h.wf md H m hw; simp; omega
      iW := fun τ hτ => by
        rcases mem_hist_append hτ with hτ | rfl
        · exact h.iW τ (hH ▸ hτ)
        · exact hσ
      iB := h.iB, iBs := h.iBs
      iS := fun τ hτ k hk => by
        rcases hmem τ hτ k hk with ⟨τ', h1, h2⟩ | rfl
        · exact h.iS τ' (hH ▸ h1) k h2
        · exact .inr hsj
      iF := IF_made _ _ _ h.iB
      born := fun _ => R.dbs
      renI := fun k hk => by
        obtain ⟨a, b⟩ := h.renI k hk
        refine ⟨a, fun τ hτ j' hj' => ?_⟩
        rcases hmem τ hτ j' hj' with ⟨τ', h1, h2⟩ | rfl
        · exact b τ' (hH ▸ h1) j' h2
        · exact .inr hsj
      renBoot := fun h' => by rw [hr] at h'; cases h'
      wdok := by show WDOk (.made md (H ++ [σ]) m) n.d; exact WDOk_append (by have := h.wdok; rwa [hw] at this) (h.wf md H m hw) hmono
      runI := fun r' hr' => by
        rw [hr] at hr'; cases hr'
        exact { R with
          wnn := by simp
          rRec := fun τ hτ k hk => by
            rcases hmem τ hτ k hk with ⟨τ', h1, h2⟩ | rfl
            · exact R.rRec τ' (hH ▸ h1) k h2
            · exact .inr hsj
          rPend := fun j2 hj2 τ hτ k hk => by
            rcases hmem τ hτ k hk with ⟨τ', h1, h2⟩ | rfl
            · exact R.rPend j2 hj2 τ' (hH ▸ h1) k h2
            · exact .inr hsj } }
  | walSync md H m hw =>
    have hH : hist n.w = H := by rw [hw]; rfl
    have hH' : hist (WalAbsG.made md H H.length : WalAbsG P.Md (RS P)) = hist n.w := by rw [hH]; rfl
    have hIF : IF P n.C (.made md H H.length) n.d := by
      have := h.iF; rw [hw] at this; exact this
    exact {
      wf := fun md' H' m' h' => by cases h'; exact Nat.le_refl _
      iW := hH' ▸ h.iW, iB := h.iB, iBs := h.iBs, iS := hH' ▸ h.iS, iF := hIF
      born := hH' ▸ h.born, renI := hH' ▸ h.renI, renBoot := hH' ▸ h.renBoot
      wdok := WDOk_sync (by have := h.wdok; rwa [hw] at this) (h.wf md H m hw)
      runI := fun r hr => by
        have R := h.runI r hr
        exact { R with wnn := by simp, rRec := hH' ▸ R.rRec, rPend := hH' ▸ R.rPend } }
  | applyNew r e hr he hnew hrc hpend hLC =>
    have R := h.runI r hr
    have heq : r.ciMem = r.appliedi := by have := R.apC; omega
    have hI : Img P n.C ⟨r.ciMem + 1, P.applyE r.view e, P.confAt (n.C.take (r.ciMem + 1))⟩ :=
      Img_apply (D := r.data) R.iL (by simpa [Run.data, heq] using he)
    refine inv_run_only _ h { R with
      iL := by simpa [Run.data, heq] using hI
      apC := by simp
      apR := by simp; omega
      dle := fun D hD => by have := R.dle D hD; simp; omega
      liC := by have := R.liC; simp; omega
      pOK := fun j hj => by obtain ⟨a, b, c, d⟩ := R.pOK j hj; exact ⟨a, hpend j hj, c, d⟩ }
  | applySkip r hr hle hrc hpend =>
    have R := h.runI r hr
    refine inv_run_only _ h { R with
      apC := by simp; omega
      apR := by simp; omega
      pOK := fun j hj => by obtain ⟨a, b, c, d⟩ := R.pOK j hj; exact ⟨a, hpend j hj, c, d⟩ }
  | confAhead r hr heq hrc =>
    have R := h.runI r hr
    refine inv_run_only _ h { R with
      iL := Img_confAhead (D := r.data) R.iL (by have := R.rcC; simp [Run.data]; omega) }
  | compact r kv' hr hc =>
    have R := h.runI r hr
    exact inv_run_only _ h { R with iL := Img_compact (D := r.data) R.iL hc }
  | metaWrite r hr =>
    have R := h.runI r hr
    exact inv_run_only _ h { R with iL := Img_createMeta (D := r.data) R.iL }
  | commitWrite r hr =>
    have R := h.runI r hr
    have hdb := R.dbs
    obtain ⟨D0, hD0⟩ := Option.ne_none_iff_exists'.mp hdb
    have hsub : ∀ D, durOut P { n.d with pend := some r.data } D → durOut P n.d D ∨ D = r.data :=
      fun D hD => durOut_set hD
    exact {
      wf := h.wf, iW := h.iW
      iB := fun D hD => by rcases hsub D hD with h' | rfl <;> first | exact h.iB D h' | exact R.iL
      iBs := h.iBs
      iS := fun σ hσ k hk => by
        rcases h.iS σ hσ k hk with h' | h'
        · left; intro D hD; rcases hsub D hD with h'' | rfl
          · exact h' D h''
          · have := h' D0 (.inl hD0); have := R.dle D0 (.inl hD0); simp [Run.data]; omega
        · exact .inr h'
      iF := IF_of_iB (fun D hD => by rcases hsub D hD with h' | rfl <;> first | exact h.iB D h' | exact R.iL)
        (fun hw => absurd hw R.wnn)
      born := fun _ => by simpa using hdb
      renI := h.renI, renBoot := fun h' => by rw [hr] at h'; cases h'
      wdok := WDOk_frame h.wdok (fun _ a _ => a) id rfl rfl
      runI := fun r' hr' => by
        rw [hr] at hr'; cases hr'
        exact { R with
          dbs := by simpa using hdb
          dle := fun D hD => by rcases hsub D hD with h' | rfl <;> first | exact R.dle D h' | exact Nat.le_refl _
          lid := fun D hD => by rcases hsub D hD with h' | rfl <;> first | exact R.lid D h' | exact R.liC } }
  | commitSync D hp =>
    have hsub : ∀ D', durOut P { n.d with db := some D, pend := none, prov := none } D' → durOut P n.d D' :=
      fun D' hD' => durOut_sync hp hD'
    exact {
      wf := h.wf, iW := h.iW
      iB := fun D' hD' => h.iB D' (hsub D' hD')
      iBs := h.iBs
      iS := fun σ hσ k hk => by
        rcases h.iS σ hσ k hk with h' | h'
        · exact .inl fun D' hD' => h' D' (hsub D' hD')
        · exact .inr h'
      iF := IF_congr hsub h.iF
      born := fun _ => by simp
      renI := h.renI, renBoot := h.renBoot
      wdok := WDOk_payload h.wdok rfl rfl
      runI := fun r hr => by
        have R := h.runI r hr
        exact { R with
          dbs := by simp
          dle := fun D' hD' => R.dle D' (hsub D' hD')
          lid := fun D' hD' => R.lid D' (hsub D' hD') } }
  | installStart r j rest hr hp hren hs hj hwd hsy =>
    have R := h.runI r hr
    have hjp : j ∈ r.pend := by rw [hp]; simp
    exact {
      wf := h.wf, iW := h.iW, iB := h.iB, iBs := h.iBs, iS := h.iS
      iF := IF_congr (d := n.d) (fun D hD => hD) h.iF
      born := h.born
      renI := fun k hk => by
        cases hk; exact ⟨hs, fun σ hσ j' hj' => R.rPend j hjp σ hσ j' hj'⟩
      renBoot := fun h' => by rw [hr] at h'; cases h'
      wdok := WDOk_renameStart h.wdok hwd hsy
      runI := fun r' hr' => by
        rw [hr] at hr'; cases hr'
        exact { R with renP := fun k hk => by cases hk; exact hjp } }
  | installDone r j rest D hr hp hren hD =>
    have R := h.runI r hr
    have hjp : j ∈ r.pend := by rw [hp]; simp
    obtain ⟨hDI, hjD⟩ := h.iBs j D hD
    obtain ⟨-, -, hjrc, -⟩ := R.pOK j hjp
    have hsort : ∀ k ∈ rest, j < k := by
      have := R.pSort; rw [hp] at this; exact (List.pairwise_cons.mp this).1
    have hrest : rest.Pairwise (· < ·) := by
      have := R.pSort; rw [hp] at this; exact (List.pairwise_cons.mp this).2
    have hrec : ∀ σ ∈ hist n.w, ∀ j' ∈ σ.recs, j' ≤ j ∨ snapsHas n.d j' := (h.renI j hren).2
    exact {
      wf := h.wf, iW := h.iW
      iB := fun D' hD' => by rw [durOut_renamed hD']; exact hDI
      iBs := fun k D' hD' => h.iBs k D' (snaps_renamed hD')
      iS := fun σ hσ k hk => dbOK_renamed hD hjD (hrec σ hσ k hk)
      iF := IF_of_iB (fun D' hD' => by rw [durOut_renamed hD']; exact hDI) (fun hw => absurd hw R.wnn)
      born := fun _ => by simp [renamed]
      renI := fun k hk => by simp [renamed] at hk
      renBoot := fun h' => by cases h'
      wdok := WDOk_renameDone h.wdok hren
      runI := fun r' hr' => by
        cases hr'
        exact {
          wnn := R.wnn, dbs := by simp [renamed]
          iL := hDI
          rcC := R.rcC
          apC := hjD
          apR := hjrc
          dle := fun D' hD' => by rw [durOut_renamed hD']; exact Nat.le_refl _
          liC := hjD
          liR := hjrc
          lid := fun D' hD' => by rw [durOut_renamed hD']; exact hjD
          pSort := hrest
          pOK := fun k hk => by
            have hkp : k ∈ r.pend := by rw [hp]; simp [hk]
            obtain ⟨a, -, c, -⟩ := R.pOK k hkp
            have := hsort k hk
            exact ⟨snapsHas_renamed (by omega) a, this, c, this⟩
          rRec := fun σ hσ k hk => by
            by_cases hkj : k = j
            · left; dsimp only; omega
            · exact (R.rRec σ hσ k hk).imp id (snapsHas_renamed hkj)
          rPend := fun k hk σ hσ j' hj' => by
            have hkp : k ∈ r.pend := by rw [hp]; simp [hk]
            by_cases hj'j : j' = j
            · left; have := hsort k hk; omega
            · exact (R.rPend k hkp σ hσ j' hj').imp id (snapsHas_renamed hj'j)
          renP := fun k hk => by simp [renamed] at hk } }
  | release r hr =>
    have R := h.runI r hr
    have hkeep : ∀ k, r.lastInst ≤ k → snapsHas n.d k →
        snapsHas { n.d with snaps := releaseSnaps n.d.snaps r.lastInst } k := by
      intro k hk ⟨D, hD⟩; have hk' : ¬ k < r.lastInst := by omega
      exact ⟨D, by simp [releaseSnaps, hk', hD]⟩
    have hdur : ∀ D, durOut P { n.d with snaps := releaseSnaps n.d.snaps r.lastInst } D ↔ durOut P n.d D :=
      fun _ => Iff.rfl
    have hsn : ∀ k D, (releaseSnaps n.d.snaps r.lastInst) k = some D → n.d.snaps k = some D := by
      intro k D hD; simp only [releaseSnaps] at hD; split at hD
      · cases hD
      · exact hD
    have hrel : ∀ k, k ≤ r.rc ∨ snapsHas n.d k → k ≤ r.rc ∨
        snapsHas { n.d with snaps := releaseSnaps n.d.snaps r.lastInst } k := by
      intro k hk; rcases hk with hk | hk
      · exact .inl hk
      · by_cases hlt : k < r.lastInst
        · left; have := R.liR; omega
        · exact .inr (hkeep k (by omega) hk)
    exact {
      wf := h.wf, iW := h.iW, iB := h.iB
      iBs := fun k D hD => h.iBs k D (hsn k D hD)
      iS := fun σ hσ k hk => dbOK_release R.lid (h.iS σ hσ k hk)
      iF := IF_congr (d := n.d) (fun D hD => hD) h.iF
      born := h.born
      renI := fun k hk => by
        obtain ⟨a, b⟩ := h.renI k hk
        have hkp := (R.pOK k (R.renP k hk)).2.2.2
        refine ⟨hkeep k (by omega) a, fun σ hσ j' hj' => ?_⟩
        rcases b σ hσ j' hj' with h' | h'
        · exact .inl h'
        · by_cases hlt : j' < r.lastInst
          · left; omega
          · exact .inr (hkeep j' (by omega) h')
      renBoot := fun h' => by rw [hr] at h'; cases h'
      wdok := WDOk_frame h.wdok (fun _ a _ => a) id rfl rfl
      runI := fun r' hr' => by
        rw [hr] at hr'; cases hr'
        exact { R with
          pOK := fun k hk => by
            obtain ⟨a, b, c, d⟩ := R.pOK k hk; exact ⟨hkeep k (by omega) a, b, c, d⟩
          rRec := fun σ hσ k hk => hrel k (R.rRec σ hσ k hk)
          rPend := fun k hk σ hσ j' hj' => by
            rcases R.rPend k hk σ hσ j' hj' with h' | h'
            · exact .inl h'
            · by_cases hlt : j' < r.lastInst
              · left; have := (R.pOK k hk).2.2.2; omega
              · exact .inr (hkeep j' (by omega) h') } }
  | bootOpen D hrun hH hdb hD hpre =>
    have hren := ren_none_of_hist_nil h hrun hH
    have hsub : ∀ D', durOut P { n.d with db := some D } D' → durOut P n.d D' ∨ D' = D := by
      intro D' hD'; rcases hD' with h' | h'
      · cases h'; exact .inr rfl
      · exact .inl (.inr h')
    exact {
      wf := h.wf, iW := h.iW
      iB := fun D' hD' => by rcases hsub D' hD' with h' | rfl <;> first | exact h.iB D' h' | exact bootStage_img _ hD
      iBs := h.iBs
      iS := fun σ hσ => by rw [hH] at hσ; cases hσ
      iF := by
        have := h.iF
        rcases hw : n.w with _ | ⟨md, _ | ⟨σ, H⟩, m⟩
        · rw [hw] at this; intro D' hD'; rcases hsub D' hD' with h' | rfl <;> first | exact this D' h' | exact hpre hw
        · rw [hw] at this; intro _ D' hD'; rcases hsub D' hD' with h' | rfl
            <;> first | exact this allBlank_nil D' h' | exact bootStage_img _ hD
        · rw [hw] at hH; cases hH
      born := fun _ => by simp
      renI := fun k hk => by simp [hren] at hk
      renBoot := fun _ k hk => by simp [hren] at hk
      wdok := WDOk_frame h.wdok (fun _ a _ => a) id rfl rfl
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | bootCommit D hrun hH hD hpre =>
    have hren := ren_none_of_hist_nil h hrun hH
    exact {
      wf := h.wf, iW := h.iW
      iB := fun D' hD' => by rcases durOut_set hD' with h' | rfl <;> first | exact h.iB D' h' | exact bootStage_img _ hD
      iBs := h.iBs
      iS := fun σ hσ => by rw [hH] at hσ; cases hσ
      iF := by
        have := h.iF
        rcases hw : n.w with _ | ⟨md, _ | ⟨σ, H⟩, m⟩
        · rw [hw] at this; intro D' hD'; rcases durOut_set hD' with h' | rfl <;> first | exact this D' h' | exact hpre hw
        · rw [hw] at this; intro _ D' hD'; rcases durOut_set hD' with h' | rfl
            <;> first | exact this allBlank_nil D' h' | exact bootStage_img _ hD
        · rw [hw] at hH; cases hH
      born := fun h' => absurd (by rw [hH]; exact allBlank_nil) h'
      renI := fun k hk => by simp [hren] at hk
      renBoot := fun _ k hk => by simp [hren] at hk
      wdok := WDOk_frame h.wdok (fun _ a _ => a) id rfl rfl
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | removeBackend md H m hrun hw hb =>
    have hH : hist n.w = H := by rw [hw]; rfl
    have hren := ren_none_of_allBlank h hrun (hH ▸ hb)
    have hnil : ∀ D, ¬ durOut P { n.d with db := none, pend := none, prov := none } D := by
      intro D hD; rcases hD with h' | h' <;> cases h'
    exact {
      wf := h.wf, iW := h.iW
      iB := fun D hD => absurd hD (hnil D)
      iBs := h.iBs
      iS := fun σ hσ j _ => .inl fun D hD => absurd hD (hnil D)
      iF := IF_congr (fun D hD => absurd hD (hnil D)) h.iF
      born := fun h' => absurd (hH ▸ hb) h'
      renI := fun k hk => by simp [hren] at hk
      renBoot := fun _ k hk => by simp [hren] at hk
      wdok := WDOk_payload h.wdok rfl rfl
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | discard md H m hrun hw hb hdb hp =>
    have hH : hist n.w = H := by rw [hw]; rfl
    have hren := ren_none_of_allBlank h hrun (hH ▸ hb)
    have hnil : ∀ D, ¬ durOut P n.d D := by
      intro D hD; rcases hD with h' | h'
      · rw [hdb] at h'; cases h'
      · rw [hp] at h'; cases h'
    exact {
      wf := fun _ _ _ h' => by cases h'
      iW := fun σ hσ => by cases hσ
      iB := h.iB, iBs := h.iBs
      iS := fun σ hσ => by cases hσ
      iF := fun D hD => absurd hD (hnil D)
      born := fun h' => absurd allBlank_nil h'
      renI := fun k hk => by simp [hren] at hk
      renBoot := fun _ k hk => by simp [hren] at hk
      wdok := WDOk_unsynced h.wdok (not_walSyncedPos_of_nil h.wf (by rw [hH]; exact hb)) hren
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | create md hrun hH =>
    have hren := ren_none_of_hist_nil h hrun hH
    have hw : n.w = .none ∨ ∃ md0 m0, n.w = .made md0 [] m0 := by
      rcases hw : n.w with _ | ⟨md0, _ | ⟨σ, H⟩, m0⟩
      · exact .inl rfl
      · exact .inr ⟨md0, m0, rfl⟩
      · rw [hw] at hH; cases hH
    exact {
      wf := fun _ _ _ h' => by cases h'; simp
      iW := fun σ hσ => by cases hσ
      iB := h.iB, iBs := h.iBs
      iS := fun σ hσ => by cases hσ
      iF := IF_create md hw h.iF
      born := fun h' => absurd allBlank_nil h'
      renI := fun k hk => by simp [hren] at hk
      renBoot := fun _ k hk => by simp [hren] at hk
      wdok := WDOk_unsynced h.wdok (not_walSyncedPos_of_nil h.wf hH) hren
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | startFresh md m D rc0 hrun hw hdb hall hrc =>
    have hH : hist n.w = [] := by rw [hw]; rfl
    have hren := ren_none_of_hist_nil h hrun hH
    have hD0 := (hall D (.inl hdb)).1
    refine {
      wf := h.wf, iW := h.iW, iB := h.iB, iBs := h.iBs, iS := h.iS, iF := h.iF, born := h.born
      renI := h.renI
      renBoot := fun h' => by cases h'
      wdok := h.wdok
      runI := fun r hr => ?_ }
    cases hr
    exact {
      wnn := by rw [hw]; simp
      dbs := by rw [hdb]; simp
      iL := h.iB D (.inl hdb)
      rcC := hrc
      apC := Nat.zero_le _
      apR := Nat.zero_le _
      dle := fun D' hD' => by have := (hall D' hD').1; simp; omega
      liC := Nat.zero_le _
      liR := Nat.zero_le _
      lid := fun _ _ => Nat.zero_le _
      pSort := List.Pairwise.nil
      pOK := fun _ h' => by cases h'
      rRec := fun σ hσ => by rw [hH] at hσ; cases hσ
      rPend := fun _ h' => by cases h'
      renP := fun k hk => by simp [hren] at hk }
  | bootRecoverSnap md H m σ D hrun hw hσ hdb hp hren hlt hs hm hc =>
    have hH : hist n.w = H := by rw [hw]; rfl
    have hdur : ∀ D', durOut P { n.d with ren := some σ.snapIdx } D' ↔ durOut P n.d D' := fun _ => Iff.rfl
    exact {
      wf := h.wf, iW := h.iW, iB := h.iB, iBs := h.iBs, iS := h.iS
      iF := IF_congr (d := n.d) (fun D hD => hD) h.iF
      born := h.born
      renI := fun k hk => by
        cases hk
        refine ⟨hs, fun τ hτ j' hj' => ?_⟩
        rcases h.iS τ hτ j' hj' with h' | h'
        · left; have := h' D (.inl hdb); omega
        · exact .inr h'
      renBoot := fun _ k _ hb => by
        have h0 : hist n.w = [] := hb
        rw [hH] at h0; rw [h0] at hσ; cases hσ
      wdok := WDOk_renameStart h.wdok hc (fun _ => ⟨md, H, m, hw, hm⟩)
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | bootRenameDone j D hrun hren hD =>
    obtain ⟨hDI, hjD⟩ := h.iBs j D hD
    have hHne := h.renBoot hrun j hren
    have hrec := (h.renI j hren).2
    exact {
      wf := h.wf, iW := h.iW
      iB := fun D' hD' => by rw [durOut_renamed hD']; exact hDI
      iBs := fun k D' hD' => h.iBs k D' (snaps_renamed hD')
      iS := fun σ hσ k hk => dbOK_renamed hD hjD (hrec σ hσ k hk)
      iF := IF_of_iB (fun D' hD' => by rw [durOut_renamed hD']; exact hDI)
        (fun hw => by rw [hw] at hHne; exact absurd allBlank_nil hHne)
      born := fun _ => by simp [renamed]
      renI := fun k hk => by simp [renamed] at hk
      renBoot := fun _ k hk => by simp [renamed] at hk
      wdok := WDOk_renameDone h.wdok hren
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | bootWalWrite md H m σ σ' D hrun hw hσ hdb hp hren hσ' hrecs hmono =>
    have hH : hist n.w = H := by rw [hw]; rfl
    have hσH : σ ∈ H := List.mem_of_getLast? hσ
    have hdur : ∀ D', durOut P n.d D' → D' = D := by
      intro D' hD'; rcases hD' with h' | h'
      · rw [hdb] at h'; cases h'; rfl
      · rw [hp] at h'; cases h'
    exact {
      wf := fun md' H' m' h' => by cases h'; simp
      iW := fun τ hτ => by
        rcases mem_hist_append hτ with hτ | rfl
        · exact h.iW τ (hH ▸ hτ)
        · exact hσ'
      iB := h.iB, iBs := h.iBs
      iS := fun τ hτ k hk => by
        rcases mem_hist_append hτ with hτ | rfl
        · exact h.iS τ (hH ▸ hτ) k hk
        · rcases hrecs k hk with h' | h'
          · exact h.iS σ (hH ▸ hσH) k h'
          · left; intro D' hD'; rw [hdur D' hD']; exact h'
      iF := IF_made _ _ _ h.iB
      born := fun _ => by rw [hdb]; simp
      renI := fun k hk => by simp [hren] at hk
      renBoot := fun _ k hk => by simp [hren] at hk
      wdok := by
        show WDOk (.made md (H ++ [σ']) (H.length + 1)) n.d; exact WDOk_bootWrite (by have := h.wdok; rwa [hw] at this) (h.wf md H m hw)
          (fun τ hτ => by rw [hσ] at hτ; cases hτ; exact hmono)
      runI := fun r hr => by rw [hrun] at hr; cases hr }
  | startRestart md H σ D hrun hw hσ hdb hp hren hsi hci =>
    have hH : hist n.w = H := by rw [hw]; rfl
    have hσH : σ ∈ H := List.mem_of_getLast? hσ
    have hwσ := h.iW σ (hH ▸ hσH)
    have hdur : ∀ D', durOut P n.d D' → D' = D := by
      intro D' hD'; rcases hD' with h' | h'
      · rw [hdb] at h'; cases h'; rfl
      · rw [hp] at h'; cases h'
    refine {
      wf := h.wf, iW := h.iW, iB := h.iB, iBs := h.iBs, iS := h.iS, iF := h.iF, born := h.born
      renI := h.renI
      renBoot := fun h' => by cases h'
      wdok := h.wdok
      runI := fun r hr => ?_ }
    cases hr
    exact {
      wnn := by rw [hw]; simp
      dbs := by rw [hdb]; simp
      iL := h.iB D (.inl hdb)
      rcC := hwσ.1
      apC := hsi
      apR := hwσ.2.1
      dle := fun D' hD' => by rw [hdur D' hD']; exact Nat.le_refl _
      liC := Nat.zero_le _
      liR := Nat.zero_le _
      lid := fun _ _ => Nat.zero_le _
      pSort := List.Pairwise.nil
      pOK := fun _ h' => by cases h'
      rRec := fun τ hτ k hk => by
        rcases h.iS τ hτ k hk with h' | h'
        · left; have := h' D (.inl hdb); dsimp only; omega
        · exact .inr h'
      rPend := fun _ h' => by cases h'
      renP := fun k hk => by simp [hren] at hk }
  | crash w' d' hw hd =>
    have hsub : ∀ σ ∈ hist w', σ ∈ hist n.w := by
      intro σ hσ
      rcases hnw : n.w with _ | ⟨md, H, m⟩
      · rw [hnw] at hw; cases hw; exact hσ
      · rw [hnw] at hw; obtain ⟨j, -, -, rfl⟩ := hw; exact List.mem_of_mem_take hσ
    have hsn : ∀ j D, n.d.snaps j = some D → j ≤ D.ci := fun j D hD => (h.iBs j D hD).2
    have hdurc : ∀ D, durOut P d' D → Img P n.C D := by
      intro D hD; rcases durOut_crash hd hD with h' | ⟨k, -, hk⟩
      · exact h.iB D h'
      · exact (h.iBs k D hk).1
    have hren' : d'.ren = none := by
      rcases hd with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    exact {
      wf := fun md H m h' => by
        rcases hnw : n.w with _ | ⟨md0, H0, m0⟩
        · rw [hnw] at hw; cases hw; cases h'
        · rw [hnw] at hw; obtain ⟨j, -, hj, rfl⟩ := hw; cases h'; simp; omega
      iW := fun σ hσ => h.iW σ (hsub σ hσ)
      iB := hdurc
      iBs := fun j D hD => h.iBs j D (snaps_crash hd hD)
      iS := fun σ hσ k hk => dbOK_crash hd hsn
        (fun j hj => by
          have := (h.renI j hj).2 σ (hsub σ hσ) k hk; exact this)
        (h.iS σ (hsub σ hσ) k hk)
      iF := IF_crash hw hd h.iF h.iB (fun j D hD => (h.iBs j D hD).1)
        (fun hnw => ren_none_of_hist_nil h (run_none_of_w_none h hnw) (by rw [hnw]; rfl))
      born := fun hne => by
        have hne0 : ¬ allBlank P (hist n.w) := fun h0 => hne (allBlank_of_sub hsub h0)
        have hdb := h.born hne0
        obtain ⟨D0, hD0⟩ := Option.ne_none_iff_exists'.mp hdb
        rcases hd with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [hD0]
      renI := fun k hk => by rw [hren'] at hk; cases hk
      renBoot := fun _ k hk => by rw [hren'] at hk; cases hk
      wdok := WDOk_crash h.wdok hw hd
      runI := fun r hr => by cases hr }

end step

end Perennial.EtcdGrove.Skel.Model
