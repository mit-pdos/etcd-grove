/-
The backend's locks and what they hold (`batch_tx.go`, `read_tx.go`, `backend.go`). Lean-first
(no Rocq counterpart); see `Model2.lean` and `notes/decisions.md`, "The backend: the buffers,
bbolt as a key-value contract, the locks and the views".

**Ghost state.**
- `γ.view` (`ghostVar RView`): the readers' state, the committed data of the batch interval and
  the read buffer; half the clients' (`bView γ q rv`, at `q/2`), a quarter the batch lock's, a
  quarter `readTx.mu`'s (fractional). Readers agree with the clients' share; changing it needs
  all of it: an `Unlock` after a session that wrote takes the clients' whole half.
- `γ.rd` (`ghostVar RdSt`): the read side's physical layout, all of it `readTx.mu`'s (so that
  readers' fractions agree on it).
- `γ.hist` (a ghost map from `(version, index)` to `RView`, persistent elements): every state of
  the read side, recorded by the batch lock's holder when it changes it; `γ.cached` (persistent
  marks): the states a `ConcurrentReadTx` copied into the cache. `cacheInv` lets a reader mark
  only the current state, and only while no `Unlock` is in progress (the writer deposits the
  clients' half of the view there for the window): so the cache's copy at the current version
  reads as the current state off the hook's buckets (`rtRes`'s `cacheValid`).
- `γ.hook` (`dghostVar GoFunc`): the post-lock hook, half the client's (`plHook γ f`), half the
  batch lock's; the client may make its half read-only (`plHook_persist`: `plHookRO γ f`, persistent:
  the hook then never changes);
  `γ.opn`: the backend open, half the clients' (`bOpen γ q`), half the `run` goroutine's;
  `γ.wb`: the write-back budget (`wbTok γ`: an `Unlock` may increment the read buffer's version,
  a `uint64`, whose wrap-around would make a stale cache look current); `γ.rdt`: the readers'
  budget (`rdTok` holds one: `txWg`'s counter is an `int32`).

**The locks.**
- *The batch lock* (`batchTx.Mutex`, `batchFree`): the batch transaction's state for a `BSess`
  (`batchPhys`), the view's quarter at `(C, R)`, `freeOk`, the write-back budget's authority
  (the version plus the tokens left below `2^64`), and the clients' resources `W` (the lock
  holder's) and `Pk` (the hooks': the pre-commit and post-lock hooks run on it).
- *`readTx.mu`* (guarded `RWMutex`, `rtRes q`): the shared read transaction's fields at `q`, the
  view's and `γ.rd`'s shares, the history's authority at `q`, and, while a bbolt read
  transaction is open, its `txLive` share, the interval's invariants and `wgOpen` at `q`.
- *`txMu`* (one for the backend's life; `tmTok q`): a fractional token; each interval's
  `intvInv` exchanges its buckets map (at a fraction) for the same fraction of the token (until
  stage S1 also the transaction's `rtxStats` for a second token). The commit that begins an interval allocates it, without
  `txMu`.
- *The interval's `WaitGroup`* (`wgInv`): a `ConcurrentReadTx` adds one and takes half of the
  pool of `txLive` (its `rdShare`, with a receipt); `Done` gives it back. The commit that ends the
  interval deposits `wgOpen 1` (no reader adds any more); the rollback goroutine's `Wait` then
  finds the counter 0 and takes the whole pool.
- *The cache* (`txReadBufferCache.mu`, `cacheRes`): the cached copy (persistent) at a version,
  marked.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Model2
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FkLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DlLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrkModel
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CrashLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BboltOptions
public import Perennial.Ghost.GhostVar
public import Proof.sync.MutexNames
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.DGhostVar
public import Perennial.Ghost.MonoNat
public import Perennial.Ghost.Token
public import Perennial.Proof.TokSet
public import Perennial.Proof.ThreadPool
public import Perennial.Proof.sync
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

/-- The backend's ghost names. -/
structure BNames where
  /-- the database's virtual name (#92 landing 1: until then bbolt's names, `DBNames`): its generations -/
  db : VDB
  view : GName
  rd : GName
  hist : GName
  cached : GName
  cur : GName
  hook : GName
  opn : GName
  wb : GName
  rdt : GName
  txa : GName
  /-- unused since stage S1 (2026-11-17: the read transaction's statistics token, `rtxStats`, went with
  bbolt's proof); kept so that the clients' names keep their layout -/
  txb : GName
  rvs : GName
  cvw : GName
  wbc : GName
  used : GName
  cls : GName
  sdn : GName
  stk : GName
  /-- `ghostVar`: the writer's contents on the hook's own keys (`hkData`), half the batch
  lock's, half the client's (`hkOwn`) -/
  hkd : GName
  /-- ghost map over the tracked buckets' names `rbD`: each bucket's contents in the writer's
  contents (`rbData`, D22, 2026-10-23) and whether a session's write to it is pending (decision 3,
  2026-11-01); a quarter of each element the batch lock's (`rbSide`), a quarter the client's (`rbPart`,
  `rbOwnIn`, `rbOwn`), the other half the claim invariant's (`rbClaimInv`; A6.2 of `auth-schema-srv`,
  2026-11-17; once the bucket is claimed, the client's quarter deposited there too), the authority the
  batch lock's -/
  rbk : GName
  /-- `ghostVar Bool`: whether the read buffer is known clean off the hook's buckets (`rbClean`;
  the restore plan's R5a, 2026-10-23), half the clients' (inside `bView`), half `readTx.mu`'s
  (`RdSt.cln`) -/
  cln : GName
  /-- saved predicate: the deletable keys' registration (`DelKeys.lean`, `dlReg`; the
  backend-compaction stage, decision O1): allocated by the constructor at `False` (nothing
  deletable), its whole fraction to the creator (`dlInit`), who fixes the predicate once -/
  dlg : GName
  /-- `dghostVar Bool`: whether keys may be deletable at all (O1's fallback, decided by the agent
  while the user was away, 2026-10-29): allocated at `false`, its whole fraction to the creator
  (`dlInit`), who fixes it once, at `true` with the predicate (`dlReg`) or at `false` (`dlNoDel`):
  a discrete value, so "nothing deletable" needs no later -/
  dlb : GName
  /-- `monoNat`: the compaction keys' flag (`fkKey`; the backend-compaction stage, 2026-10-29):
  `0` while no state of the backend has one, `1` once one may. Half its authority the batch
  lock's (`fkHalf`), half the client's (`fkOwn`); the readers keep a lower bound (`fkRd`). -/
  fk : GName
  /-- `dghostVar FkG`, discarded at allocation: whether the compaction keys hold only
  well-formed values (`P.FV`) in every state of the backend (question 4, 2026-10-29: true when the
  data at creation does, `fkWInit`; a put of one needs a well-formed value, so it never changes),
  and (M2 storage plan, items 27/29, 2026-10-30) the flag's value and the keys' values at the open
  (`fkInit`, `fkVals`) -/
  fkv : GName
  /-- `dghostVar GoString`, discarded at allocation (2026-11-04, R2b-3c; #92 landing 1: until then
  `(Loc × GoString)`, with the database's pointer): the file the database is (`bFile`), so that the
  stop's escrow and `Close` agree on it -/
  dbf : GName
  /-- saved proposition (2026-11-04, the restart plan's R2b-3d stage 3): the result `Y` of the
  request `Close`'s caller makes of the stop's commit (`stopReq`): both halves in the stop
  invariant at `True` until `Close` sets them to `Y`; one its claim, one deposited with the request,
  which `run` carries to `donec`'s escrow with `Y` -/
  rq : GName
  /-- The tracked buckets' names (`rbData`'s at creation and the table's tracked buckets: every
  bucket a session can write), the keys of the ghost map `γ.rbk` (decision 3 of
  `notes/backend-auth-split-plan.md`): pure, fixed by the constructor -/
  rbD : GMap GoString Unit
  /-- `ghostVar FkVals`: the compaction keys' values in the writer's contents (`fkVals`; the
  user's decision, 2026-11-04, round 16's F1: a snapshot's observation sees them), half the batch
  lock's (`fkHalf`), half the client's (inside `fkOwn`), as the hook's own keys' `hkd` -/
  fkd : GName
  /-- `ghostVar` of the safe-range buckets' deleted entries (`dlR` of the session's `dl`; the
  user's decision, 2026-11-04, probe M2: a snapshot's observation knows the safe-range bucket
  exactly), half the batch lock's (`fkHalf`), half the client's (inside `fkOwn`): a delete from a
  safe-range bucket updates both -/
  dls : GName
  /-- ghost map over the tracked buckets' names `rbD` (A1 of `auth-schema-srv`, D3, 2026-11-17): each
  bucket's **readers' contents** (`rvBkt` of the readers' state); half of each element `readTx.mu`'s
  (inside `clnPart`, split among the readers), a quarter the batch lock's (`rbrSide`), the last
  quarter the claim invariant's for an unclaimed bucket (`rbClaimInv`, A6.2) or the client's for a
  claimed one (`rbRd`); the authority the batch lock's -/
  rbr : GName
  /-- ghost map over `rbD` (A1, D3): whether a client claimed a bucket's readers' quarter (`none`: not
  claimed, half the claim invariant's, half the claim token's, `rbClaimToks`; `some v`: claimed, the
  claimed part's writer contents and pending flag `v`, half the claim invariant's, half the claimed
  part's); the authority the claim invariant's (A6.2 of `auth-schema-srv`, 2026-11-17) -/
  rbc : GName
  /-- `monoNat` (claim tie step 4, G1(a), ledger 2026-12-08): the open-value keys' flag (`P.ok`): at
  its value at the open while no put of one happened. Half its authority the batch lock's (inside
  `fkHalf`, `okHalf`), half the client's (`okOwn`: the apply thread's, the claim key's only writer);
  the readers keep a lower bound (`okRd`, inside `fkRd`). -/
  okf : GName
  /-- `dghostVar (Nat × OkVals)`, discarded at allocation (G1(a)): the open-value flag's value and the
  keys' values at the open (`okOpen`) -/
  okv : GName
  /-- (I-B; D67 step 1b, ledger f03f6432e96) `ghostVar` of the **committed data's hook keys** (`hkData P C`, `C`
  the readers' committed data): a quarter split among readers (`clnPart`), a quarter in the batch lock
  (`rtPhB`), and half the
  client's (`hkcOwn`), which a commit moves through the client's law (`hkcLaw`) -/
  hkc : GName
  /-- The batch lock's names (`muOf t`: `sync.isMutex γ.mu`, `sync.ownMutex γ.mu`; the `sync.Mutex`
  port, 2026-12-15): allocated with the others (`sync.mutexFresh`), the mutex initialized at them
  (`sync.init_Mutex_at`) -/
  mu : internal.sync.LockNames
  /-- (#92 landing 1) `ghostVar DBNames`: the bbolt names of the generation the readers' interval was begun on
  (the batch session's `BSess.nm`), half in the batch lock's view of the shared read transaction (`rtHeldBLN`),
  half beside it in `batchPhys` (`rtBL`): so the view a post-lock hook gives back (`rtHeldBL`, the names
  existential) is at the session's names -/
  inm : GName
  /-- (#92 landing 2a, ledger 2026-12-18; 2a-bis B2) `ghostVar (Option Data)`: **the defragmentation mark** (no
  generation: `defragMu`'s resource pins it, `defragRes`). Half the safe-range delete right's (`srdRight`, the resource of
  `safeRangeDeleteMu`: each reader holds a share at `none`, the writer the whole half), half the plain commit
  invariant's (`dmarkOk`; #92 landing 2b-3 stage 2: in crash mode too), so only the writer can set it, and a deleter's
  share proves it unset. -/
  dmark : GName
  /-- (#92 landing 2a) `ghostVar (Option (GMap (GoString × GoString) GoString))`: `some X` when no safe-range
  delete happened since the last commit, `X` the safe-range deleted entries then (`dlR` of the session's `dl`).
  Half the batch lock's (`dpdHalf`, inside `fkHalf`), half the commit invariant's (`dmarkOk`; #92 landing 2b-3
  stage 2: in crash mode too, where until then the batch lock held both). -/
  dpd : GName
  /-- (#92 row 6a, ledger 2026-12-19 "row 6 stage 6a") `token`: **the defragmentation key** (`dfKey`), held by
  `defragMu`'s resource (`defragMuOk`); a caller of `defrag` lends its exclusive pieces against it (`dfLend`). -/
  dfk : GName

/-- The write-back tokens a new backend provides: the batch lock's budget bounds the read
buffer's version plus the tokens out below `2 ^ 62` (`bgOk`; the version starts at 0). -/
def wbInit : Nat := 2 ^ 62 - 1

section phys
variable [GooseExts]

/-- The read side's layout: the interval's bbolt read transaction (null once the backend
stopped) and `WaitGroup` (with the protocol's ghost names), the current state's index in the
history, whether an `Unlock`'s window is open (between its write-back and its commit) and
whether an interval is open (false once the backend stopped). (The read buffer's layout and the
buckets map are not recorded: a reader's call of `baseReadTx.UnsafeRange` gives them back
existentially; fractions agree on them, `rbAt_agree`.) -/
structure RdSt where
  rtx : Loc
  wg : Loc
  γw : GName
  γo : GName
  γt : GName
  idx : Nat
  win : Bool
  live : Bool
  /-- the read buffer known clean off the hook's buckets (`γ.cln`'s value) -/
  cln : Bool
  /-- (#92 landing 1) the bbolt names of the generation the interval's transaction `rtx` was begun on -/
  nm : DBNames

instance rdSt_countable : Pos.Countable RdSt :=
  countableOfLeftInverse
    (fun x : RdSt => (x.rtx, x.wg, x.γw, x.γo, x.γt, x.idx, x.win, x.live, x.cln, x.nm))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

end phys

/-- The invariants' namespace. -/
abbrev bN : Namespace := nroot.@"backend"

/-- The order of the read side's states: by version (as an unsigned number), then index. -/
def keyLe (k k' : w64 × Nat) : Prop :=
  uint.Z k.1 < uint.Z k'.1 ∨ (k.1 = k'.1 ∧ k.2 ≤ k'.2)

/-- The readers' budget (`txWg`'s counter is an `int32`: below `2^31 - 1`). -/
def rdMax : Nat := 2 ^ 31 - 2

/-- The sum of the receipts' fractions. -/
def qsum (outs : GMap Nat Qp) : Rat := (outs.toList.map (fun x => ((x.2 : Qp) : Rat))).sum

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

abbrev bF (f : GoString) (b : Loc) : Loc := structFieldRef backend f b
abbrev btOf (t : Loc) : Loc := structFieldRef batchTxBuffered go!"batchTx" t
abbrev muOf (t : Loc) : Loc := structFieldRef batchTx go!"Mutex" (btOf t)
abbrev txFOf (t : Loc) : Loc := structFieldRef batchTx go!"tx" (btOf t)
abbrev pendOf (t : Loc) : Loc := structFieldRef batchTx go!"pending" (btOf t)
abbrev beOf (t : Loc) : Loc := structFieldRef batchTx go!"backend" (btOf t)
abbrev wbOf (t : Loc) : Loc := structFieldRef batchTxBuffered go!"buf" t
abbrev delOf (t : Loc) : Loc := structFieldRef batchTxBuffered go!"pendingDeleteOperations" t
abbrev baseOf (rt : Loc) : Loc := structFieldRef readTx go!"baseReadTx" rt
abbrev cbaseOf (rt : Loc) : Loc := structFieldRef concurrentReadTx go!"baseReadTx" rt
abbrev rmuOf (base : Loc) : Loc := structFieldRef baseReadTx go!"mu" base
abbrev rbufOf (base : Loc) : Loc := structFieldRef baseReadTx go!"buf" base
abbrev rtxOf (base : Loc) : Loc := structFieldRef baseReadTx go!"tx" base
abbrev rbktOf (base : Loc) : Loc := structFieldRef baseReadTx go!"buckets" base
abbrev rwgOf (base : Loc) : Loc := structFieldRef baseReadTx go!"txWg" base
abbrev rtmuOf (base : Loc) : Loc := structFieldRef baseReadTx go!"txMu" base
abbrev cacheOf (b : Loc) : Loc := bF go!"txReadBufferCache" b
abbrev cmuOf (b : Loc) : Loc := structFieldRef txReadBufferCache go!"mu" (cacheOf b)
abbrev cbufOf (b : Loc) : Loc := structFieldRef txReadBufferCache go!"buf" (cacheOf b)
abbrev cverOf (b : Loc) : Loc := structFieldRef txReadBufferCache go!"bufVersion" (cacheOf b)

end addrs

section guard
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- (#92 landing 2a; 2a-bis B1) **Three quarters of `q`**: `b.mu`'s guard's share of `b.db` at `q` (the other quarter is
`defragMu`'s resource's, `defragRes`). -/
def bmQ (q : Qp) : Qp := q.half + q.half.half

theorem bmQ_add (q1 q2 : Qp) : bmQ (q1 + q2) = bmQ q1 + bmQ q2 := by
  unfold bmQ
  rw [Qp_half_add, Qp_half_add]
  apply Subtype.ext
  simp only [Qp.val_add]; grind

/-- The guard's three quarters and `defragMu`'s resource's quarter make the whole field. -/
theorem bmQ_one_quarter : bmQ 1 + (1 : Qp).half.half = 1 :=
  Subtype.ext (by simp only [bmQ, Qp.val_add, Qp.val_half, Qp.val_one]; grind)

/-- Two eighths make a quarter (`b.mu`'s whole guard's share of the current generation and `defragMu`'s resource's
make the `b.mu` writer's quarter the swap laws take). -/
theorem eighth_add_eighth : (1 : Qp).half.half.half + (1 : Qp).half.half.half = (1 : Qp).half.half :=
  Subtype.ext (by simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind)

/-- (#92 landing 1; landing 2a, ledger 2026-12-18; 2a-bis B1) **`b.mu`'s guard**: `b.db` at three quarters of `q`
(`bmQ`; the other quarter is `defragMu`'s resource's, `defragRes`), and an eighth of `q` of the current generation,
whose pointer `b.db` holds (`genCurAt`): the guard's eighth of `genCur` (`defragRes` holds the other eighth of the
quarter). -/
def bmGuard (γv : VDB) (b : Loc) (q : Qp) : IProp GF :=
  iprop(∃ db : Loc, bF go!"db" b ↦{DFrac.own (bmQ q)} db ∗ genCurAt γv q.half.half.half db)

/-- `b.mu`'s guard splits and joins. -/
theorem bmGuard_split (γv : VDB) (b : Loc) (q1 q2 : Qp) :
    bmGuard (GF := GF) γv b (q1 + q2) ⊣⊢ bmGuard γv b q1 ∗ bmGuard γv b q2 := by
  unfold bmGuard
  rw [bmQ_add, Qp_half_add, Qp_half_add, Qp_half_add]
  constructor
  · iintro ⟨%db, H, Hg⟩
    icases (typedPointsto_frac_add _ db (bmQ q1) (bmQ q2)).1 $$ H with ⟨H1, H2⟩
    icases (genCurAt_split γv q1.half.half.half q2.half.half.half db).1 $$ Hg with ⟨G1, G2⟩
    isplitl [H1 G1]
    · iexists db; iframe H1 G1
    · iexists db; iframe H2 G2
  · iintro ⟨⟨%db, H1, G1⟩, ⟨%db', H2, G2⟩⟩
    ihave %he := typedPointsto_agree_wand _ _ _ db db' $$ H1 H2
    subst he
    iexists db
    isplitl [H1 H2]
    · iapply (typedPointsto_frac_add _ db (bmQ q1) (bmQ q2)).2; iframe H1 H2
    iapply (genCurAt_split γv q1.half.half.half q2.half.half.half db).2
    iframe G1 G2

instance bmGuard_fractional (γv : VDB) (b : Loc) : Fractional (bmGuard (GF := GF) γv b) where
  fractional q1 q2 := bmGuard_split γv b q1 q2

/-- (#92 landing 2a, ledger 2026-12-18; 2a-bis B1) **The safe-range delete right** at `q`, the resource of
`safeRangeDeleteMu` (a reader's share at its `rfrac`, the writer's at `1`): a share of the defragmentation mark at
`none` (the approved delete-right shape: `b.db`'s quarter moved to `defragMu`'s resource, `defragRes`). -/
def srdRight (γ : BNames) (_b : Loc) (q : Qp) : IProp GF :=
  ghostVar γ.dmark q.half (none : Option Data)

/-- The delete right splits and joins. -/
theorem srdRight_split (γ : BNames) (b : Loc) (q1 q2 : Qp) :
    srdRight (GF := GF) γ b (q1 + q2) ⊣⊢ srdRight γ b q1 ∗ srdRight γ b q2 := by
  unfold srdRight
  exact (ghostVar_half_fractional γ.dmark (none : Option Data)).fractional q1 q2

instance srdRight_fractional (γ : BNames) (b : Loc) : Fractional (srdRight (GF := GF) γ b) where
  fractional q1 q2 := srdRight_split γ b q1 q2

instance srdRight_timeless (γ : BNames) (b : Loc) (q : Qp) : Timeless (srdRight (GF := GF) γ b q) := by
  unfold srdRight; infer_instance

/-! ### The closer token's lent half (gap 6, #92 2a-bis; ledger 2026-12-18, "`dfInv`") -/

/-- The namespace of `dfInv`. -/
abbrev dfN : Namespace := bN.@"dfclo"

/-- **`dfInv`'s open case's generation** (timeless): a sixteenth of the current generation `gd` and half of its closer
token (the batch lock's `dbRestF` keeps the other half). -/
def dfAt (γv : VDB) : IProp GF :=
  iprop(∃ gd : Gen, genCur γv (1 : Qp).half.half.half.half (some gd) ∗
    onFs (bbolt.boltCloserQ gd.names (1 : Qp).half))

instance dfAt_timeless (γv : VDB) : Timeless (dfAt (GF := GF) γv) := by
  unfold dfAt
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]; infer_instance
  · simp only [onFs_some hfs]; infer_instance

/-- `dfAt` from a sixteenth of the current generation and the closer's half at the batch lock's generation's names. -/
theorem dfAt_mk (γv : VDB) (db db' : Loc) (nm : DBNames) (D : Data) :
    genCurAt (GF := GF) γv (1 : Qp).half.half.half.half db ∗ ownDBN db' γv nm D ∗
      onFs (bbolt.boltCloserQ nm (1 : Qp).half) ⊢ dfAt γv ∗ ownDBN db' γv nm D := by
  unfold genCurAt ownDBN genCur
  iintro ⟨⟨%gd, Hc, #Ha, -⟩, ⟨%gd', Hc', #Ha', %h', Hr⟩, Hcl⟩
  icombine Hc Hc' gives %he
  have he := he.2
  injection he with he
  subst he
  obtain ⟨h1, h2⟩ := h'
  subst h2
  isplitl [Hc Hcl]
  · unfold dfAt genCur; iexists gd; iframe Hc Hcl
  iexists gd; iframe Hc' Ha Hr; ipureintro; exact ⟨h1, rfl⟩

/-- **The closer token's half, lent one at a time** (gap 6): open (`dfAt`, the lend token `γL`'s half at `none`), lent
(`γL`'s half at `some f`, with the lender's share `f` of the open flag, which `bStopped` refutes) or closed (`Close`
took the half: `bStopped`, the swap's data whole, `γL`'s half at `none`). `defragRes` holds `γL`'s other half
(`dfTok`), so a lender knows its own lend; `Close` refutes a lend by `bStopped`, a second close by the swap's data. -/
def dfBody (γ : BNames) (γL : GName) : IProp GF :=
  iprop((dfAt γ.db ∗ ghostVar γL (1 : Qp).half (none : Option Qp)) ∨
    (∃ f : Qp, ghostVar γL (1 : Qp).half (some f) ∗ dghostVar γ.opn (DFrac.own f) false) ∨
    (dghostVar γ.opn DFrac.discard true ∗ (∃ X : Data, swpTok γ.db 1 X) ∗
      ghostVar γL (1 : Qp).half (none : Option Qp)))

def dfInv (γ : BNames) (γL : GName) : IProp GF := inv dfN (dfBody γ γL)

instance dfInv_persistent (γ : BNames) (γL : GName) : Persistent (dfInv (GF := GF) γ γL) := by
  unfold dfInv; infer_instance

/-- **The lend token, not lent** (`defragRes`'s): `γL`'s half at `none`, with its invariant. -/
def dfTok (γ : BNames) : IProp GF :=
  iprop(∃ γL : GName, dfInv γ γL ∗ ghostVar γL (1 : Qp).half (none : Option Qp))

/-- **The lend token, lent at the open flag's share `f`**: what a lender holds until it gives the half back. -/
def dfLentTok (γ : BNames) (f : Qp) : IProp GF :=
  iprop(∃ γL : GName, dfInv γ γL ∗ ghostVar γL (1 : Qp).half (some f))

/-- **`defragRes` but `b.db`'s quarter**: a sixteenth of the current generation at `db`, and the lend token. -/
def dfGen (γ : BNames) (db : Loc) : IProp GF :=
  iprop(genCurAt γ.db (1 : Qp).half.half.half.half db ∗ dfTok γ)

/-- (#92 landing 2a-bis, B1; ledger 2026-12-18, "what 2a leaves open") **`b.defragMu`'s resource** (`backend.go:140`;
every defragmentation, blocking or not, holds `defragMu` for its whole call, `backend.go:501-511`): `b.db`'s fourth
quarter (the other three are `b.mu`'s guard's, `bmQ`) and a sixteenth of the current generation, whose pointer it is
(`genCurAt`, with its history entry: the generation's bbolt names), and the closer's lend token (`dfGen`; gap 6: the
other sixteenth is `dfInv`'s). With `b.mu`'s write lock the defragmenter holds the
whole field and the `b.mu` writer's quarter of `genCur` (the swap laws'); without it, it reads `b.db` (`b.db.Path()`,
`backend.go:516,720`) and knows the current generation's names (the bulk read's `odb.Begin(false)`), and its eighth
at `some _` refutes the commit invariant's swap case (the swap's other holders being its own). -/
def defragRes (γ : BNames) (_P : BParams) (b : Loc) : IProp GF :=
  iprop(∃ db : Loc, bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} db ∗ dfGen γ db)

/-- (#92 row 6a) **The defragmentation key** (`γ.dfk`'s token): `defragMu`'s resource holds it, so its holder is the
one defragmentation in progress; a caller lends its exclusive pieces against it (`dfLend`). -/
def dfKey (γ : BNames) : IProp GF := token γ.dfk

instance dfKey_timeless (γ : BNames) : Timeless (dfKey (GF := GF) γ) := by
  unfold dfKey; infer_instance

/-- (#92 landing 2a-bis, B1) **`b.defragMu` is a mutex guarding `defragRes`** (persistent; `isBackend`'s, a named
sub-predicate of its file conjunct): initialized by `New` beside `safeRangeDeleteMu`. (#92 row 6a) With the
defragmentation key (`dfKey`). -/
def defragMuOk (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(∃ γm : internal.sync.LockNames, sync.isMutex γm (bF go!"defragMu" b) iprop(defragRes γ P b ∗ dfKey γ) ∗
    ∃ γL : GName, dfInv γ γL)

instance defragMuOk_persistent (γ : BNames) (P : BParams) (b : Loc) : Persistent (defragMuOk (GF := GF) γ P b) := by
  unfold defragMuOk; infer_instance

/-- (#92 landing 2a-bis, B4 (b)) bbolt's options at a discarded fraction are persistent (here, outside the sections
that assume bbolt's package semantics). -/
instance optsAtNoErr_discard_persistentB (l : Loc) (o : bbolt.OptsM) :
    Persistent (bbolt.optsAtNoErr (GF := GF) l DFrac.discard o) := by
  unfold bbolt.optsAtNoErr; infer_instance

/-- The backend's logger contract is persistent (`boltLogger_persistent`, without bbolt's package semantics). -/
instance boltLogger_persistentB (l : GoInterface) : Persistent (boltLogger (GF := GF) l) := by
  unfold boltLogger; split <;> infer_instance

/-- (G1 (β)) **The backend's mode tag** (persistent): `none` for a plain backend, `some i0` for one in crash mode
(the crash flag: the inode is vestigial, see `BModeF.at`); read-only under the name `γ.txb` names, beside the name `gk`
of the crash record's token
(`recTok`). Whoever opens the backend learns it (`isBackend` holds it beside its mode's commit invariant), and two
tags of one backend agree (`bModeTag_agree`). -/
def bModeTag (γ : BNames) (t : Option Fs.Ino) : IProp GF :=
  iprop(∃ gm gc gt gk gic gout : GName, dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName) ∗
    dghostVar gt DFrac.discard ((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName))

instance bModeTag_persistent (γ : BNames) (t : Option Fs.Ino) : Persistent (bModeTag (GF := GF) γ t) := by
  unfold bModeTag; infer_instance

/-- Two tags of one backend agree. -/
theorem bModeTag_agree (γ : BNames) (t t' : Option Fs.Ino) :
    bModeTag (GF := GF) γ t ∗ bModeTag γ t' ⊢ ⌜t = t'⌝ := by
  unfold bModeTag
  iintro ⟨⟨%gm, %gc, %gt, %gk, %gic, %gout, #Hn, #Ht⟩, ⟨%gm', %gc', %gt', %gk', %gic', %gout', #Hn', #Ht'⟩⟩
  icombine Hn Hn' gives %Hag
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨-, rfl, rfl, rfl⟩ := Hag
  icombine Ht Ht' gives %Hag'
  simp only [Prod.mk.injEq] at Hag'
  ipureintro; exact Hag'.2.1

instance optsAtNoErrS_discard_persistent (l : Loc) (o : bbolt.OptsM) (sy : Bool) :
    Persistent (bbolt.optsAtNoErrS (GF := GF) l DFrac.discard o sy) := by
  unfold bbolt.optsAtNoErrS; infer_instance

/-- (#92 landing 2a-bis, B4 (b)) **The fields the defragmentation reads, before the backend's names** (persistent):
`b.nonBlockingDefrag` (`backend.go:271`), `b.bopts` and the options `newBackend` opened bbolt with (`backend.go:219-236`),
which no one writes after `newBackend`. What `New`'s initialization (`backend_initGuardedInH`) takes; with
`safeRangeDeleteMu`'s guard, `defragFldOk`. (#92 landing 2b-3 stage 3b) The options at the sync bit `sy` (the backend's
mode's: crash mode's options sync, `newBackend.wp_proofCore`'s `hsy`). -/
def defragFldPre (b : Loc) (sy : Bool) : IProp GF :=
  iprop(∃ (nb : Bool) (bo : Loc) (o : bbolt.OptsM),
    bF go!"nonBlockingDefrag" b ↦□ nb ∗ bF go!"bopts" b ↦□ bo ∗ bbolt.optsAtNoErrS bo DFrac.discard o sy ∗ ⌜o.ok⌝ ∗
    (⌜o.logger = GoInterface.nil⌝ ∨ boltLogger o.logger))

instance defragFldPre_persistent (b : Loc) (sy : Bool) : Persistent (defragFldPre (GF := GF) b sy) := by
  unfold defragFldPre bbolt.optsAtNoErrS; infer_instance

/-- (#92 landing 2a-bis, B4 (b)) **The fields the defragmentation reads** (persistent; `isBackend`'s, a named
sub-predicate of its file conjunct beside `defragMuOk`): `b.nonBlockingDefrag`, `safeRangeDeleteMu`'s guard (the
safe-range delete right, `srdRight`), `b.bopts` and the options `newBackend` opened bbolt with (no one writes them
after). Produced by the proved `New` only (`backend_initGuardedInH`). (#92 landing 2b-3 stage 3b, ledger) The options
at a sync bit `sy`, which is set unless the backend is plain (`bModeTag γ none`): crash mode's options sync, as the
defragmentation's crash-mode reopen needs (`finishDefrag`'s `optsAtNoErrS … md.tagOf.isSome`, `defragFld_opts`). -/
def defragFldOk (γ : BNames) (b : Loc) : IProp GF :=
  iprop(∃ (nb : Bool) (bo : Loc) (o : bbolt.OptsM) (sy : Bool),
    bF go!"nonBlockingDefrag" b ↦□ nb ∗ sync.isRWMutexGuard (bF go!"safeRangeDeleteMu" b) (srdRight γ b) ∗
    bF go!"bopts" b ↦□ bo ∗ bbolt.optsAtNoErrS bo DFrac.discard o sy ∗ (⌜sy = true⌝ ∨ bModeTag γ none) ∗ ⌜o.ok⌝ ∗
    (⌜o.logger = GoInterface.nil⌝ ∨ boltLogger o.logger))

instance defragFldOk_persistent (γ : BNames) (b : Loc) : Persistent (defragFldOk (GF := GF) γ b) := by
  unfold defragFldOk bbolt.optsAtNoErrS; infer_instance

/-- `defragFldPre` from the fields and the options. -/
theorem defragFldPre_intro (b bo : Loc) (nb : Bool) (o : bbolt.OptsM) (sy : Bool) (hok : o.ok) :
    ⊢ bF go!"nonBlockingDefrag" b ↦□ nb -∗ bF go!"bopts" b ↦□ bo -∗ bbolt.optsAtNoErrS bo DFrac.discard o sy -∗
      (⌜o.logger = GoInterface.nil⌝ ∨ boltLogger o.logger) -∗ defragFldPre (GF := GF) b sy := by
  unfold defragFldPre
  iintro #H1 #H2 #H3 #H5
  iexists nb, bo, o
  iframe H1 H2 H3 H5
  ipureintro; exact hok

/-- `defragFldOk` from its γ-free part (at the mode's sync bit), the guard and the mode's tag. -/
theorem defragFldOk_intro (γ : BNames) (b : Loc) (t : Option Fs.Ino) :
    defragFldPre (GF := GF) b t.isSome ∗ sync.isRWMutexGuard (bF go!"safeRangeDeleteMu" b) (srdRight γ b) ∗
      bModeTag γ t ⊢ defragFldOk γ b := by
  unfold defragFldPre defragFldOk
  iintro ⟨⟨%nb, %bo, %o, #H1, #H2, #H3, %H4, #H5⟩, #Hg, #Ht⟩
  iexists nb, bo, o, t.isSome
  iframe H1 H2 H3 H5 Hg
  isplitr
  · cases t with
    | none => iright; iexact Ht
    | some _ => ileft; ipureintro; rfl
  ipureintro; exact H4

/-- **A reader's share of `b.mu`'s guard, beside the batch lock's database** (#92 landing 1): they name one
generation, so the guard's `b.db` is the batch lock's database `db`; the share back from the field. -/
theorem bmGuard_ownDBN (γv : VDB) (b : Loc) (q : Qp) (db : Loc) (nm : DBNames) (D : Data) :
    ▷ bmGuard (GF := GF) γv b q ∗ ownDBN db γv nm D ⊢
      ◇ (bF go!"db" b ↦{DFrac.own (bmQ q)} db ∗ ownDBN db γv nm D ∗
        (bF go!"db" b ↦{DFrac.own (bmQ q)} db -∗ ▷ bmGuard γv b q)) := by
  iintro ⟨HP, Hown⟩
  unfold bmGuard genCurAt ownDBN
  icases HP with ⟨%db', >Hdbp, %gd', >Hgc', Hga', >%hgd'⟩
  icases Hown with ⟨%gd, Hgc, #Hga, %hg, Hown⟩
  icases genCur_agree' γv _ _ _ _ $$ [$Hgc $Hgc'] with ⟨Hgc, Hgc', %Hag⟩
  injection Hag with Hag
  subst Hag
  have hdb : db = db' := hg.1.symm.trans hgd'
  subst hdb
  imodintro
  iframe Hdbp
  isplitl [Hgc Hown]
  · iexists gd
    iframe Hgc Hga Hown
    ipureintro; exact hg
  iintro Hdbp
  inext
  iexists db
  iframe Hdbp
  iexists gd
  iframe Hgc' Hga'
  ipureintro; exact hgd'

/-- `bmGuard_split` as `isRWMutexGuard` takes it. -/
theorem bmGuard_frac (γv : VDB) (b : Loc) :
    ⊢ □ (∀ q1 q2, bmGuard (GF := GF) γv b (q1 + q2) ∗-∗ bmGuard γv b q1 ∗ bmGuard γv b q2) := by
  imodintro
  iintro %q1 %q2
  isplit
  · iintro H; iapply (bmGuard_split γv b q1 q2).1 $$ H
  · iintro H; iapply (bmGuard_split γv b q1 q2).2 $$ H

end guard

/-! ## The logical view after a put session (question 2, option (a), 2026-10-29) -/

/-- **The logical view after a put session's `Unlock`**: the writer's contents over `L`, `L`'s
entries kept only where the readers' physical view before the session already lacked them (keys
compaction deleted earlier, still in mvcc's logical bucket: R5-1). A key the session itself deleted
leaves the logical view if the readers could see it; a key already compacted stays in it (R11-6).
(Question 2's Draft had the extra condition "in a safe-range bucket" (`P.SB`), redundant: review
round 11, R11-5.) -/
def relog (P : BParams) (L : GMap (GoString × GoString) GoString) (st : BSess) : GMap (GoString × GoString) GoString :=
  sData P st.S ∪ GMap.filter (fun nk _ => decide ((vData P (st.C, st.R)).lookup nk = none)) L

theorem relog_lookup (P : BParams) (L : GMap (GoString × GoString) GoString) (st : BSess) (nk : GoString × GoString) :
    (relog P L st).lookup nk =
      ((sData P st.S).lookup nk).or
        (if (vData P (st.C, st.R)).lookup nk = none then L.lookup nk else none) := by
  unfold relog
  show ((sData P st.S).lookup nk).or ((L.lookup nk).filter _) = _
  congr 1
  cases hL : L.lookup nk <;>
    by_cases h : (vData P (st.C, st.R)).lookup nk = none <;>
    simp_all [Option.filter]

/-- **With an exact logical view, `relog` is the writer's contents.** -/
theorem relog_exact (P : BParams) (st : BSess) :
    relog P (vData P (st.C, st.R)) st = sData P st.S := by
  apply GMap.ext
  intro nk
  rw [relog_lookup]
  by_cases h : (vData P (st.C, st.R)).lookup nk = none
  · simp only [h, ↓reduceIte]; cases (sData P st.S).lookup nk <;> rfl
  · simp only [h, ↓reduceIte]; cases (sData P st.S).lookup nk <;> rfl

/-- `relog` reads only the writer's contents (through `sData`) and the readers' state (R12-2). -/
theorem relog_congr (P : BParams) (L : GMap (GoString × GoString) GoString) {st st' : BSess}
    (hS : sData P st.S = sData P st'.S) (hC : st.C = st'.C) (hR : st.R = st'.R) :
    relog P L st = relog P L st' := by
  unfold relog; rw [hS, hC, hR]

/-- **The session deleted no safe-range entry the readers see** (the user's decision, 2026-11-04,
probe M2: a put session's `Unlock`, which drops such an entry from the logical view, so that the
deleted entries stay the logical view's). -/
def sbKept (P : BParams) (st : BSess) : Prop :=
  ∀ nk, P.SB nk.1 = true → (vData P (st.C, st.R)).lookup nk ≠ none → (sData P st.S).lookup nk ≠ none

/-- **A put session's `Unlock` keeps the deleted entries' agreement**, the session having deleted
no safe-range entry the readers see. -/
theorem dlsOk_relog {P : BParams} {st : BSess} {L : GMap (GoString × GoString) GoString}
    (hk : sbKept P st) (h : dlsOk P st L) : dlsOk P st (relog P L st) := by
  refine ⟨fun nk h1 h2 hL hs => ?_, fun nk h1 h2 hx => ?_⟩
  · rw [relog_lookup, hs, Option.none_or] at hL
    split at hL
    · exact h.1 nk h1 h2 hL hs
    · exact absurd rfl hL
  · have hb := h.2 nk h1 h2 hx
    refine ⟨hb.1, ?_⟩
    rw [relog_lookup, hb.1, Option.none_or]
    have hp : (vData P (st.C, st.R)).lookup nk = none := by
      cases hq : (vData P (st.C, st.R)).lookup nk with
      | none => rfl
      | some w => exact absurd hb.1 (hk nk h1 (by rw [hq]; simp))
    simp only [hp, ↓reduceIte]
    exact hb.2

/-- A session with no delete pending deleted nothing the readers see (its writer's contents are the
readers' view under its write buffer, `sessWf`). -/
theorem sbKept_of_ndel0 {P : BParams} {st : BSess} (hwf : sessWf P st) (h0 : st.ndel = W64 0) :
    sbKept P st := by
  intro nk _ hp
  have hag := hwf.2.2.2.2.2.2.2.2.2.1 h0
  have hv : (vData P (st.C, st.R)).lookup nk =
      if P.HB nk.1 then none else vOf P (st.C, st.R) nk.1 nk.2 := rfl
  rw [hv] at hp
  rw [sData_lookupD]
  cases hb : P.HB nk.1
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rw [hag nk.1 hb nk.2]
    unfold ovB
    intro hc
    have := Option.or_eq_none_iff.1 hc
    exact hp this.2
  · simp [hb] at hp

/-- A delete in a hook's bucket keeps the readers' view's safe-range entries in the writer's
contents. -/
theorem sbKept_del_hook {P : BParams} {st : BSess} {bi : BucketInfo} {k : GoString}
    (hb : P.HB bi.name = true) (h : sbKept P st) : sbKept P (st.del bi k) := by
  intro nk h1 hp
  have hp' : (vData P (st.C, st.R)).lookup nk ≠ none := hp
  rw [sData_del_lookup]
  split
  · rename_i he
    have hv : (vData P (st.C, st.R)).lookup nk =
        if P.HB nk.1 then none else vOf P (st.C, st.R) nk.1 nk.2 := rfl
    rw [hv, he] at hp'
    simp [hb] at hp'
  · exact h nk h1 hp'

/-- **A session's put is not of a deleted safe-range entry** when it is above every key of a
client's view (out of the hook's window: the deleted entries are the logical view's). -/
theorem dl_not_of_above {P : BParams} {st : BSess} {vd : GMap (GoString × GoString) GoString}
    {n k : GoString}
    (hdl : ∀ nk, P.SB nk.1 = true → P.HB nk.1 = false → st.dl.lookup nk ≠ none → vd.lookup nk ≠ none)
    (h1 : P.SB n = true) (h2 : P.HB n = false)
    (habove : ∀ k' v', vd.lookup (n, k') = some v' → go.GoStringLt k' k) :
    st.dl.lookup (n, k) = none := by
  cases hx : st.dl.lookup (n, k) with
  | none => rfl
  | some w =>
    have := hdl (n, k) h1 h2 (by rw [hx]; simp)
    cases hv : vd.lookup (n, k) with
    | none => exact absurd hv this
    | some v' => exact absurd (habove k v' hv) (go.goStringLt_irrefl k)

/-- **A session that changed nothing the readers see keeps the logical view**: if the writer's
contents are the physical view and the physical view is included in `L`, `relog` is `L`. -/
theorem relog_same (P : BParams) (L : GMap (GoString × GoString) GoString) (st : BSess)
    (hs : sData P st.S = vData P (st.C, st.R))
    (hsub : ∀ nk v, (vData P (st.C, st.R)).lookup nk = some v → L.lookup nk = some v) :
    relog P L st = L := by
  apply GMap.ext
  intro nk
  rw [relog_lookup, hs]
  cases h : (vData P (st.C, st.R)).lookup nk with
  | none => simp
  | some v => simp [hsub nk v h]


section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-! ## The clients' tokens -/

/-- The readers' view off the hook's buckets (`vData`), as the clients see it. -/
abbrev VData := GMap (GoString × GoString) GoString

/-- The clients' share of the readers' view, and of the clients' token `γ.cvw` (whose other
half `cacheInv` keeps: so no client holds any share while an `Unlock`'s window has the clients'
whole share deposited in `cacheInv`). -/
def bViewC (γ : BNames) (q : Qp) (vd : VData) (c : Bool) : IProp GF :=
  iprop(ghostVar γ.view q.half vd ∗ ghostVar γ.cvw q.half () ∗ ghostVar γ.cln q.half c)

instance bViewC_timeless (γ : BNames) (q : Qp) (vd : VData) (c : Bool) :
    Timeless (bViewC (GF := GF) γ q vd c) := by
  unfold bViewC; infer_instance

/-- The clients' share of the readers' view, with or without the read buffer known clean
(`bViewC`, the restore plan's R5a). -/
def bView (γ : BNames) (q : Qp) (vd : VData) : IProp GF :=
  iprop(∃ c : Bool, bViewC γ q vd c)

instance bView_timeless (γ : BNames) (q : Qp) (vd : VData) : Timeless (bView (GF := GF) γ q vd) := by
  unfold bView; infer_instance

theorem bViewC_bView (γ : BNames) (q : Qp) (vd : VData) (c : Bool) :
    bViewC (GF := GF) γ q vd c ⊢ bView γ q vd := by
  unfold bView; iintro H; iexists c; iexact H

/-- The clients' share of the backend being open (`γ.opn`, a `dghostVar` of whether it
stopped: half of it the clients', a quarter the `run` goroutine's, a quarter the batch lock's;
the stop makes it `true` and persistent), and of the right to close it (`γ.cls`: `Close`, with all
of it, closes `stopc` once). -/
def bOpen (γ : BNames) (q : Qp) : IProp GF :=
  iprop(dghostVar γ.opn (DFrac.own q.half) false ∗ ghostVar γ.cls q ())

/-- The backend stopped (persistent). -/
def bStopped (γ : BNames) : IProp GF := dghostVar γ.opn DFrac.discard true

instance bStopped_timeless (γ : BNames) : Timeless (bStopped (GF := GF) γ) := by
  unfold bStopped; infer_instance

/-- (2026-11-04, R2b-3c) **The backend's bbolt database is `db`, the file at `path`** (persistent),
opened at level `0` (B10, #88: its read transactions' reader slots are `levelTok 0`, `rdRest`). -/
def bFile (γ : BNames) (path : GoString) : IProp GF :=
  iprop(dghostVar γ.dbf DFrac.discard path ∗ ⌜γ.db.ns = dbNs path ∧ γ.db.lvl = 0⌝)

instance bFile_persistent (γ : BNames) (path : GoString) : Persistent (bFile (GF := GF) γ path) := by
  unfold bFile; infer_instance

/-- (R2b-3c; #92 landing 1: until then the one database's pointer, fixed for the backend's life) **`db`
is a generation's database** (persistent): the pointer of an entry of the history. -/
def bDB (γ : BNames) (db : Loc) : IProp GF := iprop(∃ (k : Nat) (gd : Gen), genAt γ.db k gd ∗ ⌜gd.db = db⌝)

instance bDB_persistent (γ : BNames) (db : Loc) : Persistent (bDB (GF := GF) γ db) := by
  unfold bDB; infer_instance

/-- (2026-11-04, R2b-3c; #92 landing 1) `db` is a generation's database, and the backend's file is at
`path`. -/
def bDBAt (γ : BNames) (db : Loc) (path : GoString) : IProp GF := iprop(bDB γ db ∗ bFile γ path)

instance bDBAt_persistent (γ : BNames) (db : Loc) (path : GoString) :
    Persistent (bDBAt (GF := GF) γ db path) := by
  unfold bDBAt; infer_instance

/-- The backend's database is opened at level `0` (B10). -/
theorem bFile_lvl (γ : BNames) (path : GoString) :
    bFile (GF := GF) γ path ⊢ ⌜γ.db.ns = dbNs path ∧ γ.db.lvl = 0⌝ := by
  unfold bFile
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-- The backend's database was opened at level `0` (B10). -/
theorem bDBAt_lvl (γ : BNames) (db : Loc) (path : GoString) :
    bDBAt (GF := GF) γ db path ⊢ ⌜γ.db.lvl = 0⌝ := by
  unfold bDBAt bFile
  iintro ⟨-, -, %h⟩
  ipureintro; exact h.2

/-- (R2b-3c part 2b) **The backend's file has one path**: `New`'s `bFile` and `Close`'s agree, so the
closed file is at the configuration's path. -/
theorem bFile_agree (γ : BNames) (p p' : GoString) :
    bFile (GF := GF) γ p ∗ bFile γ p' ⊢ ⌜p = p'⌝ := by
  unfold bFile
  iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
  iapply dghostVar_agree _ _ _ _ _ $$ H1 H2

/-- Two of `bDBAt`'s files agree (#92 landing 1: no longer their pointers, which are generations'). -/
theorem bDBAt_agree (γ : BNames) (db db' : Loc) (p p' : GoString) :
    bDBAt (GF := GF) γ db p ∗ bDBAt γ db' p' ⊢ ⌜p = p'⌝ := by
  unfold bDBAt
  iintro ⟨⟨-, H1⟩, ⟨-, H2⟩⟩
  iapply bFile_agree $$ [$H1 $H2]

instance bStopped_persistent (γ : BNames) : Persistent (bStopped (GF := GF) γ) := by
  unfold bStopped; infer_instance

/-- The clients' share `dq` of the post-lock hook (a `dghostVar`; the batch lock holds an owned
half). -/
def plHookAt (γ : BNames) (dq : DFrac) (f : GoFunc) : IProp GF := dghostVar γ.hook dq f

/-- The clients' owned half of the post-lock hook (`SetTxPostLockInsideApplyHook` changes it). -/
abbrev plHook (γ : BNames) (f : GoFunc) : IProp GF := plHookAt γ (DFrac.own (1 : Qp).half) f

/-- The post-lock hook is `f` for good (persistent: `plHook_persist`). -/
abbrev plHookRO (γ : BNames) (f : GoFunc) : IProp GF := plHookAt γ DFrac.discard f

instance plHookRO_persistent (γ : BNames) (f : GoFunc) : Persistent (plHookRO (GF := GF) γ f) := by
  unfold plHookRO plHookAt; infer_instance

/-- The clients' half of the post-lock hook made read-only: the hook is `f` for good. -/
theorem plHook_persist (γ : BNames) (f : GoFunc) : plHook (GF := GF) γ f ⊢ |==> plHookRO γ f := by
  unfold plHookRO plHook plHookAt
  iintro H
  iapply dghostVar_persist $$ H

/-- One write-back's budget (an `Unlock` costs one). -/
def wbTok (γ : BNames) : IProp GF := ownToks γ.wb 1

/-- **The client's half of the open-value keys' flag** (`γ.okf`; claim tie step 4, G1(a), ledger
2026-12-08): at its value at the open (`okOpen`), every state of the backend, every reader's too,
holds the open's values at the open-value keys (`okRd_open`); a put of one needs it and gives it back
raised (`hkPut`). The constructor gives it at `0` (`okOpen γ 0 (okData P D)`). -/
def okOwn (γ : BNames) (n : Nat) : IProp GF := monoNatAuthOwn γ.okf (1 : Qp).half n

instance okOwn_timeless (γ : BNames) (n : Nat) : Timeless (okOwn (GF := GF) γ n) := by
  unfold okOwn; infer_instance

/-- **The open-value keys as opened** (persistent, G1(a)): the flag's value `n` and the keys'
values `d` at the open. -/
def okOpen (γ : BNames) (n : Nat) (d : OkVals) : IProp GF :=
  dghostVar γ.okv DFrac.discard ((n, d) : Nat × OkVals)

instance okOpen_persistent (γ : BNames) (n : Nat) (d : OkVals) :
    Persistent (okOpen (GF := GF) γ n d) := by
  unfold okOpen; infer_instance

instance okOpen_timeless (γ : BNames) (n : Nat) (d : OkVals) :
    Timeless (okOpen (GF := GF) γ n d) := by
  unfold okOpen; infer_instance

/-- The client's half of the hook's own keys: the writer's contents hold `d` there
(`hkData`). Only its holder can put a hook's own key (`UnsafePut`), and it agrees with every
state of the batch lock. -/
def hkOwn (γ : BNames) (d : GMap (GoString × GoString) GoString) : IProp GF :=
  ghostVar γ.hkd (1 : Qp).half d

/-- (I-B; D67 step 1b) **The client's half of the committed data's hook keys**: readers holding `readTx`'s read lock
see committed data whose hook keys are `d` (`rtHeld_hkc`). The other half is split between `clnPart` and `rtPhB`. A commit
moves both through the client's law (`hkcLaw`). -/
def hkcOwn (γ : BNames) (d : GMap (GoString × GoString) GoString) : IProp GF :=
  ghostVar γ.hkc (1 : Qp).half d

instance hkcOwn_timeless (γ : BNames) (d : GMap (GoString × GoString) GoString) :
    Timeless (hkcOwn (GF := GF) γ d) := by
  unfold hkcOwn; infer_instance

/-- The hook's own keys' part of `hkPut`: the client's half if `k` is a hook's own key. -/
def hkPutH (γ : BNames) (P : BParams) (n k : GoString) (S : Data) : IProp GF :=
  if P.hk n k then hkOwn γ (hkData P S) else iprop(True)

/-- The open-value keys' part of `hkPut` (G1(a), 2026-12-08): the client's flag, at some value, if
`k` is an open-value key (a put of one raises it; the post does not say so, as `fkPut`'s). -/
def okPut (γ : BNames) (P : BParams) (n k : GoString) : IProp GF :=
  if P.ok n k then iprop(∃ f : Nat, okOwn γ f) else iprop(True)

/-- What a put of key `k` in bucket `n` needs and gives of the hook's own keys, the writer's
contents being `S`: the client's half if `k` is a hook's own key, else nothing; and (claim tie step
4, G1(a), ledger 2026-12-08) the open-value keys' flag if `k` is one of those. -/
def hkPut (γ : BNames) (P : BParams) (n k : GoString) (S : Data) : IProp GF :=
  if P.ok n k then iprop(hkOwn γ (hkData P S) ∗ ∃ f : Nat, okOwn γ f) else hkPutH γ P n k S

theorem hkPut_split (γ : BNames) (P : BParams) (n k : GoString) (S : Data) :
    hkPut (GF := GF) γ P n k S ⊣⊢ hkPutH γ P n k S ∗ okPut γ P n k := by
  unfold hkPut okPut
  cases ho : P.ok n k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · iintro H; isplitl [H]
      · iexact H
      · itrivial
    · iintro ⟨H, -⟩; iexact H
  · have hk := BParams.hk_of_ok ho
    unfold hkPutH
    simp only [hk, ↓reduceIte]
    exact .rfl

theorem okPut_of_not_ok (γ : BNames) (P : BParams) (n k : GoString) (h : P.ok n k = false) :
    ⊢ okPut (GF := GF) γ P n k := by
  unfold okPut; simp only [h, Bool.false_eq_true, ↓reduceIte]; iintro; itrivial

/-- One tracked bucket's ghost element (`γ.rbk`, a ghost map over the tracked buckets' names
`γ.rbD`), at fraction `q`: the bucket's contents in the writer's contents (absent if absent) and
whether a write of a session to it is pending since the last `Unlock` that was handed its part
(decision 3, option (b), `notes/backend-auth-split-plan.md`). -/
abbrev rbElem (γ : BNames) (n : GoString) (q : Qp) (v : Option BktData × Bool) : IProp GF :=
  ghostMapElem γ.rbk n (DFrac.own q) v

open Classical in
/-- The elements of the tracked buckets of `S`, at fraction `q` and values `v`. -/
def rbEls (γ : BNames) (S : GoString → Prop) (q : Qp) (v : GoString → Option BktData × Bool) :
    IProp GF :=
  [∗map] n ↦ _u ∈ γ.rbD, (if S n then rbElem γ n q (v n) else iprop(True))

/-- The client's part of the tracked buckets of `S` at contents `r` and pending flags `F` (the
names of `S` outside `γ.rbD`, the backend's tracked buckets, absent from `r`): a quarter of each
element (A6.2 of `auth-schema-srv`, 2026-11-17: a quarter, was a half; the batch lock holds the same
shape, `rbSide`, and the claim invariant `rbClaimInv` the other half of an unclaimed bucket's
element, so that an idle part can be claimed without the batch lock, `rbOwnIn_claim`). -/
def rbPartF (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) (F : GoString → Bool) :
    IProp GF :=
  iprop(⌜∀ n, S n → γ.rbD.lookup n = none → r.lookup n = none⌝ ∗
    rbEls γ S (1 : Qp).half.half (fun n => (r.lookup n, F n)))

/-- **The client's part of the tracked buckets in `S`** (`P.RB`; D22's tracked-bucket token, split
by bucket set, decision 3): the **writer's contents** hold `r` at the tracked buckets of `S` (each
absent if `r` has it absent), and only the holder writes them (`UnsafePut`, `UnsafeDelete`,
`UnsafeCreateBucket`, `UnsafeDeleteBucket` on a bucket of `S` take its part: `rbPut`). A write of
the holder's own session to `S` may be pending. -/
def rbPart (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) : IProp GF :=
  iprop(∃ F : GoString → Bool, rbPartF γ S r F)

/-- **The client's idle part of the tracked buckets in `S`**: `rbPart`, and no write to a bucket of
`S` pending: no session has put in, deleted from, created or deleted one since the last
`Unlock` that was handed this part (which makes it idle; an `Unlock.bare` makes nothing idle: `batchTxBuffered.Unlock.spec`); a write needs the
holder's part, so no one else makes it pending. A ghost fact about the session's writes (option
(b) of the plan note), not about the readers: that a reader begun after it sees `r` on `S`, an
uncommitted bucket created in the session as empty (`bktOf`), is Go's
(`batchTxBuffered.Unlock` writes the session's puts back into the read buffer and commits when a
delete is pending, etcd-io/etcd#17119), argued in the docstring of each trusted reader that takes
it; the read model's version of it (`rtHeldF_rbOwnIn`) is option (a), a later stage. -/
def rbOwnIn (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) : IProp GF :=
  rbPartF γ S r (fun _ => false)

/-- **The client's half of the tracked buckets** (D22, 2026-10-23: the backend over every
bucket): the writer's contents hold `r` there (`rbData`: each tracked bucket's contents, absent
if absent). Only its holder can put in, delete from, create or delete a tracked bucket
(`UnsafePut`, `UnsafeDelete`, `UnsafeCreateBucket`, `UnsafeDeleteBucket`), and it agrees with
every state of the batch lock and with what a snapshot's commit leaves (`backend.Snapshot`). Since
decision 3: the part of every bucket (`rbPart γ ⊤ r`), its text and meaning kept; the batch lock
holds the same shape (`rbSide`), so a snapshot's observation is handed one. -/
def rbOwn (γ : BNames) (r : GMap GoString BktData) : IProp GF :=
  rbPart γ (fun _ => True) r

instance rbEls_timeless (γ : BNames) (S : GoString → Prop) (q : Qp)
    (v : GoString → Option BktData × Bool) : Timeless (rbEls (GF := GF) γ S q v) := by
  unfold rbEls
  refine BigSepM.bigSepM_timeless fun {k} {_} _ => ?_
  by_cases h : S k
  · rw [if_pos h]; infer_instance
  · rw [if_neg h]; infer_instance

instance rbPartF_timeless (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData)
    (F : GoString → Bool) : Timeless (rbPartF (GF := GF) γ S r F) := by
  unfold rbPartF; infer_instance

instance rbPart_timeless (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) :
    Timeless (rbPart (GF := GF) γ S r) := by
  unfold rbPart; infer_instance

instance rbOwnIn_timeless (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) :
    Timeless (rbOwnIn (GF := GF) γ S r) := by
  unfold rbOwnIn; infer_instance

instance rbOwn_timeless (γ : BNames) (r : GMap GoString BktData) :
    Timeless (rbOwn (GF := GF) γ r) := by
  unfold rbOwn; infer_instance

open Classical in
/-- **A claimed part of the tracked buckets in `S`** at contents `r` and pending flags `F` (A1.4 of
`auth-schema-srv`, D3, 2026-11-17): half of each bucket's claim element (`γ.rbc`, at `some (r n, F n)`),
the claim invariant (`rbClaimInv`'s claimed branch, A6.2) holding the other half; and (K-c, STOP 6 of A6,
decided by etcd-grove-03, 2026-11-19) an eighth of each bucket's `γ.rbk` element at the part's contents and flag
`false` (the claim invariant holds five eighths, the batch lock the last quarter), so that a fupd-free law can
compare a claimed part with a `γ.rbk` share (`rbPartR_rbPart_agree`: agreement of contents only); every name of
`S` tracked. Sealed (`@[no_expose]`):
it is made only by the claim (`rbOwnIn_claim`, A6.2) and has **no law back to an unclaimed part**
(`rbPart`), so no trusted writer (all take `rbPart`/`rbOwn`) reaches a claimed bucket; a claimed bucket's
writes move its readers' contents only through the client's quarters (`rbRd`, at `Unlock`'s accessor,
A1.5). -/
@[no_expose] def rbPartRF (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData)
    (F : GoString → Bool) : IProp GF :=
  iprop(⌜∀ n, S n → γ.rbD.lookup n ≠ none⌝ ∗
    ([∗map] n ↦ _u ∈ γ.rbD, (if S n then ghostMapElem γ.rbc n (DFrac.own (1 : Qp).half)
      (some (r.lookup n, F n) : Option (Option BktData × Bool)) else iprop(True))) ∗
    rbEls γ S (1 : Qp).half.half.half (fun n => (r.lookup n, false)))

/-- **The client's claimed part of the tracked buckets in `S`** (A1.4): the writer's contents hold `r` on
them; only its holder writes them (`UnsafePut`, `UnsafeDelete`, `UnsafeCreateBucket`, `UnsafeDeleteBucket`
take it as `rbPut … true`), in a claimed session (`batchLocked … true`). A write may be pending. -/
def rbPartR (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) : IProp GF :=
  iprop(∃ F : GoString → Bool, rbPartRF γ S r F)

/-- **The client's idle claimed part of the tracked buckets in `S`** (A1.4): `rbPartR`, no write pending
(what `Unlock` gives back for the claimed buckets handed to it, A1.5).

**Forbidden future laws** (A6.2 second review, decided by etcd-grove-03, 2026-11-17). After `Close`, a client
may hold the stopped batch lock's client-shaped share of a claimed bucket (`bStopView`'s `rbOwn`), which is
harmless only because nothing relates a claimed resource to a `γ.rbk` share beyond agreement of contents. (K-c,
2026-11-19: a claimed part holds ⅛ of each claimed bucket's `γ.rbk` element at flag `false`, the claimed branch
⅝; the law `rbPartR_rbPart_agree` is agreement of contents only.) None of these may be added:
(i) an exclusivity law between a claimed resource (`rbOwnInR`, `rbPartR`, `rbRd`, `rbClaimToks`) and a `γ.rbk`
share, e.g. `rbOwnInR γ {n} r ∗ rbPart γ {n} r' ⊢ False`, or "claimed ⇒ no `rbPart`/`rbOwn` of `n`"; nor a law
deriving `rbOwnIn` (idleness: the flag) of a claimed bucket from a claimed part;
(ii) a reader law or axiom taking `rbOwnIn`, `rbPartR`/`rbOwnInR`, or any `γ.rbk` share at flag `false`, without
`bOpen` or a held read lock (a claimed bucket's `γ.rbk` flag is always `false` and says nothing about its
readers: its pending writes are in `γ.rbc`); (iii) anything that re-opens a closed backend under the same ghost
names `γ` (giving a batch lock) while a client may hold `bStopView`'s share;
(iv) a law updating a bucket's `γ.rbk` element (contents or flag) from client-held `γ.rbk` shares (client-shaped
quarters, `bStopView`'s quarter, or a claimed part's ⅛) plus the claim invariant or a token (`rbClaimToks`)
without `rbSide` (the batch lock's side): after `Close` the stale lock quarter, the claimer's ⅛ and the claimed
branch's ⅝ make a whole element, as do the stale quarter, a client quarter and the unclaimed half (delta review
of the A6.2 forms, MINOR 1; K-c soundness check, 2026-11-19). -/
def rbOwnInR (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) : IProp GF :=
  rbPartRF γ S r (fun _ => false)

open Classical in
instance rbPartRF_timeless (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData)
    (F : GoString → Bool) : Timeless (rbPartRF (GF := GF) γ S r F) := by
  unfold rbPartRF
  have : ∀ k, Timeless (if S k then ghostMapElem (GF := GF) γ.rbc k (DFrac.own (1 : Qp).half)
      (some (r.lookup k, F k) : Option (Option BktData × Bool)) else iprop(True)) := by
    intro k
    by_cases h : S k
    · rw [if_pos h]; infer_instance
    · rw [if_neg h]; infer_instance
  have : Timeless ([∗map] n ↦ _u ∈ γ.rbD, (if S n then ghostMapElem (GF := GF) γ.rbc n
      (DFrac.own (1 : Qp).half) (some (r.lookup n, F n) : Option (Option BktData × Bool))
      else iprop(True))) := BigSepM.bigSepM_timeless fun {k} {_} _ => this k
  infer_instance

instance rbPartR_timeless (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) :
    Timeless (rbPartR (GF := GF) γ S r) := by
  unfold rbPartR; infer_instance

instance rbOwnInR_timeless (γ : BNames) (S : GoString → Prop) (r : GMap GoString BktData) :
    Timeless (rbOwnInR (GF := GF) γ S r) := by
  unfold rbOwnInR; infer_instance

/-- What a claimed session's operation on the tracked bucket `n` needs and gives (A1.4): the client's
claimed part of `n`, the writer's contents being `S`. -/
def rbPutR (γ : BNames) (P : BParams) (n : GoString) (S : Data) : IProp GF :=
  iprop(⌜P.RB n = true⌝ ∗ rbPartR γ (fun m => m = n) (rbData P S))

/-- What an operation on bucket `n` needs and gives of the tracked buckets, the writer's contents
being `S`: the client's part of `n` if `n` is tracked, else nothing (per bucket since decision 3;
the whole form is `rbPutAll`); (A1.4) with `k`, the claimed part (`rbPutR`). -/
def rbPut (γ : BNames) (P : BParams) (n : GoString) (S : Data) (k : Bool := false) : IProp GF :=
  if k then rbPutR γ P n S else
  if P.RB n then rbPart γ (fun m => m = n) (rbData P S) else iprop(True)

/-- The whole form of `rbPut` (the client's half of every tracked bucket, as until decision 3):
what a caller holding `rbOwn` splits into its bucket's `rbPut` and the rest (`rbPutAll_split`,
`TrackedLemmas.lean`; `BackendBridge.lean`'s `bt_leaseDel`). -/
def rbPutAll (γ : BNames) (P : BParams) (n : GoString) (S : Data) : IProp GF :=
  if P.RB n then rbOwn γ (rbData P S) else iprop(True)

/-- An untracked bucket's operation needs nothing of the tracked buckets. -/
theorem rbPut_other (γ : BNames) (P : BParams) (n : GoString) (S : Data) (h : P.RB n = false) :
    ⊢ rbPut (GF := GF) γ P n S := by
  unfold rbPut; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro; itrivial

/-- The same, of the whole form. -/
theorem rbPutAll_other (γ : BNames) (P : BParams) (n : GoString) (S : Data) (h : P.RB n = false) :
    ⊢ rbPutAll (GF := GF) γ P n S := by
  unfold rbPutAll; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro; itrivial

/-- **A half of the compaction keys' values** (`γ.fkd`; the user's decision, 2026-11-04, round
16's F1): the values `v` the writer's contents hold at the compaction keys (`fkVals`). One half is
the client's (inside `fkOwn`), the other the batch lock's (`fkHalf`), handed to a snapshot's
observation at a commit, where the writer's contents are the committed data
(`backend.Snapshot`). -/
def fkdOwn (γ : BNames) (v : FkVals) : IProp GF := ghostVar γ.fkd (1 : Qp).half v

instance fkdOwn_timeless (γ : BNames) (v : FkVals) : Timeless (fkdOwn (GF := GF) γ v) := by
  unfold fkdOwn; infer_instance

/-- **A half of the safe-range buckets' deleted entries** (`γ.dls`; the user's decision,
2026-11-04, probe M2): the entries `X` deleted from the safe-range buckets since the open (`dlR` of
the session's `dl`). One half is the client's (inside `fkOwn`: the compacting store's), the other
the batch lock's (`fkHalf`), handed to a snapshot's observation at a commit, where the logical
view but `X` is the committed data's safe-range part (`dlVd`, `backend.Snapshot`). -/
def dlsOwn (γ : BNames) (X : GMap (GoString × GoString) GoString) : IProp GF :=
  ghostVar γ.dls (1 : Qp).half X

instance dlsOwn_timeless (γ : BNames) (X : GMap (GoString × GoString) GoString) :
    Timeless (dlsOwn (GF := GF) γ X) := by
  unfold dlsOwn; infer_instance

/-- **The client's half of the compaction keys' flag** (`γ.fk`, the backend-compaction stage,
2026-10-29): at `0`, no state of the backend has a compaction key (`fkKey`), not the batch
lock's (`fkHalf`) and not any reader's (`fkRd`, `rtHeldF_fk`); a put of a compaction key needs it
and gives it back raised (`fkPut`). The constructor gives it (`fkInit`). With it (2026-11-04,
the user's decision on round 16's F1), the client's half of the compaction keys' values in the
writer's contents (`fkdOwn`; the batch lock holds the other, `fkHalf`): a put of a compaction key
updates both, and a snapshot's observation is handed the lock's at the committed values. -/
def fkOwn (γ : BNames) (n : Nat) : IProp GF :=
  iprop(monoNatAuthOwn γ.fk (1 : Qp).half n ∗ (∃ v : FkVals, fkdOwn γ v) ∗
    ∃ X : GMap (GoString × GoString) GoString, dlsOwn γ X)

instance fkOwn_timeless (γ : BNames) (n : Nat) : Timeless (fkOwn (GF := GF) γ n) := by
  unfold fkOwn fkdOwn dlsOwn; infer_instance

/-- **The client's half of the compaction keys' flag alone** (mvcc's M3, 2026-11-06): what a reader
of the compaction keys needs (`fkRd_absF`, `fkRd_openF`), without the values' halves `fkOwn` also
holds, which a store keeps elsewhere (its tracked compaction). -/
def fkFlag (γ : BNames) (n : Nat) : IProp GF := monoNatAuthOwn γ.fk (1 : Qp).half n

instance fkFlag_timeless (γ : BNames) (n : Nat) : Timeless (fkFlag (GF := GF) γ n) := by
  unfold fkFlag; infer_instance

/-- `fkOwn` is the flag and the values' halves, at some values. -/
theorem fkOwn_flag (γ : BNames) (n : Nat) :
    fkOwn (GF := GF) γ n ⊣⊢ fkFlag γ n ∗ (∃ v : FkVals, fkdOwn γ v) ∗
      ∃ X : GMap (GoString × GoString) GoString, dlsOwn γ X := by
  unfold fkOwn fkFlag; exact .rfl

/-- **The compaction keys' well-formedness bit** (persistent; question 4, 2026-10-29): at `true`,
every state of the backend holds only well-formed values (`P.FV`) at the compaction keys. The
constructor gives it (`fkWInit`); it never changes. With the flag it is the three levels of the
user's question 4: `fkOwn γ 0` (no compaction key), `fkV γ true` (only well-formed ones), else
nothing known. -/
def fkV (γ : BNames) (w : Bool) : IProp GF :=
  iprop(∃ (h : Bool) (n : Nat) (v : FkVals), dghostVar γ.fkv DFrac.discard (((w, h), n, v) : FkG))

instance fkV_persistent (γ : BNames) (w : Bool) : Persistent (fkV (GF := GF) γ w) := by
  unfold fkV; infer_instance

/-- **The hook values' well-formedness bit** (persistent; the backend-model predicate stage,
2026-12-05): at `true`, every state of the backend holds only well-formed values (`P.HV`) at the
value-checked keys (`P.hvk`: the hook's own keys and, when `P.VK`, the storage version's). The constructor gives it (`hvWInit`); it never changes. A bit of its own, beside
`fkV`'s: mvcc proves `fkV` from its image, which says nothing of the hook's keys; the server proves
`hvV` from the consistent index's keys at the open (`metaIs`). -/
def hvV (γ : BNames) (h : Bool) : IProp GF :=
  iprop(∃ (w : Bool) (n : Nat) (v : FkVals), dghostVar γ.fkv DFrac.discard (((w, h), n, v) : FkG))

instance hvV_persistent (γ : BNames) (h : Bool) : Persistent (hvV (GF := GF) γ h) := by
  unfold hvV; infer_instance

/-- **The compaction keys' ghost value** (persistent; the M2 storage plan's merged ghost, items
27/29, 2026-10-30): the bit `g.1` (`fkV`) and, at the open, the flag's value `g.2.1` and the keys'
values `g.2.2` (`fkOpen`). -/
def fkVR (γ : BNames) (g : FkG) : IProp GF := dghostVar γ.fkv DFrac.discard g

instance fkVR_persistent (γ : BNames) (g : FkG) : Persistent (fkVR (GF := GF) γ g) := by
  unfold fkVR; infer_instance

/-- **The compaction keys as opened** (persistent; the M2 storage plan's `fkOpenD`, items 27/29):
the client's flag stood at `n` when the backend was opened over data whose compaction keys hold
`v` (finished, scheduled). While the client's half of the flag is still at `n`, every state of the
backend holds `v` there (`fkHalf`'s and `fkRd`'s `fkOkG`, `fkRd_open`). -/
def fkOpen (γ : BNames) (n : Nat) (v : FkVals) : IProp GF :=
  iprop(∃ w : Bool × Bool, fkVR γ (w, n, v))

instance fkOpen_persistent (γ : BNames) (n : Nat) (v : FkVals) :
    Persistent (fkOpen (GF := GF) γ n v) := by
  unfold fkOpen; infer_instance

/-- **What the constructor gives the client of the compaction keys** over bbolt's data `D`: the
client's half of their flag, at `0` if `D` has none (`fkInit`), and the ghost value: the bit,
`true` if `D`'s are well formed (`fkWInit`), with (items 27/29, 2026-10-30) the flag's value and
`D`'s compaction-key values at the open (`fkVals`): `fkV` and `fkOpen` (`fkCl_parts`, `fkCl_open`).
(M3, the exact open, 2026-11-06) The client's halves of the compaction keys' values and of the
deleted entries at what they are at the open, `D`'s values and none deleted (`fkCl_exact`): until
then `fkOwn`'s, at some values, which left a store over the backend unable to pin its tracked
compaction (`mvcc.cmpTrack`) at the image. -/
def fkCl (γ : BNames) (P : BParams) (D : Data) : IProp GF :=
  iprop(monoNatAuthOwn γ.fk (1 : Qp).half (fkInit D) ∗ fkdOwn γ (fkVals D) ∗
    dlsOwn γ (∅ : GMap (GoString × GoString) GoString) ∗
    fkVR γ ((fkWInit P D, hvWInit P D), fkInit D, fkVals D))

/-- **What the constructor gives the client of the open-value keys** over bbolt's data `D` (claim tie
step 4, G1(a) part 2, ledger 2026-12-08): the client's half of their flag at `0`, and the open's record,
the flag at `0` with `D`'s values there (`okRd_open`'s premises). -/
def okCl (γ : BNames) (P : BParams) (D : Data) : IProp GF :=
  iprop(okOwn γ 0 ∗ okOpen γ 0 (okData P D))

/-- **The batch lock's half of the open-value keys' flag** (G1(a), 2026-12-08), with the open's
record and what they say of its state (`okOkG`). -/
def okHalf (γ : BNames) (P : BParams) (st : BSess) : IProp GF :=
  iprop(∃ (f : Nat) (g : Nat × OkVals), monoNatAuthOwn γ.okf (1 : Qp).half f ∗ okOpen γ g.1 g.2 ∗
    ⌜okOkG P f g st⌝)

/-- **A reader's lower bound of the open-value keys' flag** (G1(a)), taken when its state `rv` was
set, with the open's record (persistent). -/
def okRd (γ : BNames) (P : BParams) (rv : RView) : IProp GF :=
  iprop(∃ (f : Nat) (g : Nat × OkVals), monoNatLbOwn γ.okf f ∗ okOpen γ g.1 g.2 ∗ ⌜okOkRvG P f g rv⌝)

instance okRd_persistent (γ : BNames) (P : BParams) (rv : RView) :
    Persistent (okRd (GF := GF) γ P rv) := by
  unfold okRd; infer_instance

instance okRd_timeless (γ : BNames) (P : BParams) (rv : RView) :
    Timeless (okRd (GF := GF) γ P rv) := by
  unfold okRd; infer_instance

/-- The batch lock's half of the compaction keys' flag, with what it and the ghost value say of its
state (`fkOkG`), and (2026-11-04) its half of the compaction keys' values at the writer's contents'. -/
def fkHalfF (γ : BNames) (P : BParams) (st : BSess) : IProp GF :=
  iprop((∃ (f : Nat) (g : FkG), monoNatAuthOwn γ.fk (1 : Qp).half f ∗ fkVR γ g ∗ ⌜fkOkG P f g st⌝) ∗
    fkdOwn γ (fkVals st.S) ∗ dlsOwn γ (dlR P st.dl))

/-- (#92 landing 2a, ledger 2026-12-18) **The batch lock's half of the "no safe-range delete since the last commit"
variable**: `some X` only while the session's safe-range deleted entries are still `X` (a safe-range delete sets it to
`none`, a commit back to `some`); the other half is the commit invariant's (`dmarkOk`), in both modes (#92 landing
2b-3 stage 2: until then the batch lock held both halves in crash mode). -/
def dpdHalf (γ : BNames) (P : BParams) (st : BSess) : IProp GF :=
  iprop(∃ o : Option (GMap (GoString × GoString) GoString), ghostVar γ.dpd (1 : Qp).half o ∗
    ⌜∀ X, o = some X → dlR P st.dl = X⌝)

instance dpdHalf_timeless (γ : BNames) (P : BParams) (st : BSess) : Timeless (dpdHalf (GF := GF) γ P st) := by
  unfold dpdHalf; infer_instance

/-- The batch lock's half of the delete variable, for a state with the same safe-range deleted entries. -/
theorem dpdHalf_mono (γ : BNames) (P : BParams) {st st' : BSess} (hD : dlR P st'.dl = dlR P st.dl) :
    dpdHalf (GF := GF) γ P st ⊢ dpdHalf γ P st' := by
  unfold dpdHalf
  iintro ⟨%o, H, %h⟩
  iexists o
  iframe H
  ipureintro
  intro X hX
  rw [hD]; exact h X hX

/-- The batch lock's halves of the tracked keys' flags: the compaction keys' (`fkHalfF`) and
(G1(a), 2026-12-08) the open-value keys' (`okHalf`); (#92 landing 2a) and its half of the "no safe-range delete since
the last commit" variable (`dpdHalf`). -/
def fkHalf (γ : BNames) (P : BParams) (st : BSess) : IProp GF :=
  iprop(fkHalfF γ P st ∗ okHalf γ P st ∗ dpdHalf γ P st)

/-- A reader's lower bound of the compaction keys' flag, taken when its state `rv` was set, with the
ghost value (persistent). -/
def fkRdF (γ : BNames) (P : BParams) (rv : RView) : IProp GF :=
  iprop(∃ (f : Nat) (g : FkG), monoNatLbOwn γ.fk f ∗ fkVR γ g ∗ ⌜fkOkRvG P f g rv⌝)

instance fkRdF_persistent (γ : BNames) (P : BParams) (rv : RView) :
    Persistent (fkRdF (GF := GF) γ P rv) := by
  unfold fkRdF; infer_instance

/-- A reader's lower bounds of the tracked keys' flags: the compaction keys' (`fkRdF`) and (G1(a),
2026-12-08) the open-value keys' (`okRd`), set wherever the reader's state is. -/
def fkRd (γ : BNames) (P : BParams) (rv : RView) : IProp GF :=
  iprop(fkRdF γ P rv ∗ okRd γ P rv ∗ ⌜hkRdV P rv⌝)

instance fkRd_persistent (γ : BNames) (P : BParams) (rv : RView) :
    Persistent (fkRd (GF := GF) γ P rv) := by
  unfold fkRd; infer_instance

/-- (I-B, D67) A reader's state sees the committed data on the non-open-value hook keys (`fkRd`'s `hkRdV`). -/
theorem fkRd_hkRdV (γ : BNames) (P : BParams) (rv : RView) :
    fkRd (GF := GF) γ P rv ⊢ ⌜hkRdV P rv⌝ := by
  unfold fkRd; iintro ⟨-, -, %H⟩; ipureintro; exact H

/-- The open-value keys' lower bound inside a reader's (`fkRd`). -/
theorem fkRd_okRd (γ : BNames) (P : BParams) (rv : RView) :
    fkRd (GF := GF) γ P rv ⊢ okRd γ P rv := by
  unfold fkRd; iintro ⟨-, H, -⟩; iexact H

/-- What a put of key `k` in bucket `n` needs and gives back of the flag: the client's half, at
some value, if `k` is a compaction key, else nothing. (The put raises the flag to at least `1`;
the post does not say so, no caller needing it.) -/
def fkPut (γ : BNames) (n k : GoString) : IProp GF :=
  if fkKey n k then iprop(∃ f : Nat, fkOwn γ f) else iprop(True)

/-- **What a delete from bucket `n` needs and gives back of the safe-range deleted entries**
(the user's decision, 2026-11-04, probe M2): in a safe-range bucket, the client's half of them,
inside the compaction-key flag's (`fkOwn`, at some value: the compacting store holds it); else
nothing. -/
def dlPut (γ : BNames) (P : BParams) (n : GoString) : IProp GF :=
  if P.SB n then iprop(∃ f : Nat, fkOwn γ f) else iprop(True)

/-- A delete from a safe-range bucket needs the client's half (inside the flag's). -/
theorem dlPut_sb (γ : BNames) (P : BParams) (n : GoString) (h : P.SB n = true) :
    dlPut (GF := GF) γ P n = iprop(∃ f : Nat, fkOwn γ f) := by
  unfold dlPut; rw [h]; rfl

theorem dlPut_sb_elim (γ : BNames) (P : BParams) (n : GoString) (h : P.SB n = true) :
    dlPut (GF := GF) γ P n ⊢ ∃ f : Nat, fkOwn γ f := by
  rw [dlPut_sb γ P n h]

theorem dlPut_sb_intro (γ : BNames) (P : BParams) (n : GoString) (h : P.SB n = true) :
    (∃ f : Nat, fkOwn (GF := GF) γ f) ⊢ dlPut γ P n := by
  rw [dlPut_sb γ P n h]

/-- A delete off the safe-range buckets needs nothing of the deleted entries. -/
theorem dlPut_other (γ : BNames) (P : BParams) (n : GoString) (h : P.SB n = false) :
    ⊢ dlPut (GF := GF) γ P n := by
  unfold dlPut; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro; itrivial

/-- (#92 landing 2a, ledger 2026-12-18) **What a delete from bucket `n` needs and gives back of the safe-range
delete right** (`srdRight`, at any share `q`): in a safe-range bucket, a share of it (the compaction job's, from
`LockForSafeRangeDelete`); else nothing. -/
def srdPut (γ : BNames) (P : BParams) (b : Loc) (n : GoString) (q : Qp) : IProp GF :=
  if P.SB n then srdRight γ b q else iprop(True)

/-- In a safe-range bucket, a share of the delete right. -/
theorem srdPut_sb (γ : BNames) (P : BParams) (b : Loc) (n : GoString) (q : Qp) (h : P.SB n = true) :
    srdPut (GF := GF) γ P b n q = srdRight γ b q := by
  unfold srdPut; rw [h]; rfl

/-- A delete off the safe-range buckets needs nothing of the delete right. -/
theorem srdPut_other (γ : BNames) (P : BParams) (b : Loc) (n : GoString) (q : Qp) (h : P.SB n = false) :
    ⊢ srdPut (GF := GF) γ P b n q := by
  unfold srdPut; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro; itrivial

/-- A put of a key that is not a compaction key needs nothing of the flag. -/
theorem fkPut_other (γ : BNames) (n k : GoString) (h : ¬ fkKey n k) : ⊢ fkPut (GF := GF) γ n k := by
  unfold fkPut; rw [if_neg h]; iintro; itrivial

/-- The same, as an equation. -/
theorem fkPut_eq (γ : BNames) (n k : GoString) (h : ¬ fkKey n k) :
    fkPut (GF := GF) γ n k = iprop(True) := by
  unfold fkPut; exact if_neg h

/-- The claim invariant's namespace (A6.2 of `auth-schema-srv`, 2026-11-17). -/
abbrev rbClaimN : Namespace := bN.@"rbclaim"

/-- **An unclaimed tracked bucket in the claim invariant** (A6.2 of `auth-schema-srv`, 2026-11-17,
`notes/auth-schema-srv-a6-claim-scope.md` §1, §R): half of its `γ.rbk` element (writer's contents `c`,
pending flag `f`), a quarter of its readers' element (`v`), half of its claim element at `none` (the
other half is the claim token, `rbClaimToks`), and the link: with no write pending, the readers see the
writer's contents (`f = false → v = c.getD ∅`). Every write to the bucket needs this half (a client's
quarter and the batch lock's are not the whole element), and sets the flag; the flag is cleared only at
`Unlock`'s end, where the readers do see the writer's contents (`trkOk`, `rvBkt_idle`). -/
@[no_expose] def rbClaimU (γ : BNames) (n : GoString) : IProp GF :=
  iprop(∃ (c : Option BktData) (f : Bool) (v : BktData), rbElem γ n (1 : Qp).half (c, f) ∗
    ghostMapElem γ.rbr n (DFrac.own (1 : Qp).half.half) v ∗
    ghostMapElem γ.rbc n (DFrac.own (1 : Qp).half) (none : Option (Option BktData × Bool)) ∗
    ⌜f = false → v = c.getD ∅⌝)

/-- **A claimed tracked bucket in the claim invariant** (A6.2): five eighths of its `γ.rbk` element
(the invariant's half and an eighth of the claimer's quarter, deposited by the claim for good: so no unclaimed
part's write reaches it; the claimed part keeps the other eighth, K-c, 2026-11-19), its flag clear (a claimed write leaves it: the batch lock then learns of the claimed
writes from `st.cw`, `tkI`), and half of its claim element at `some w`, the claimed part's contents the
writer's (`w.1 = c`; the claimed part, `rbPartRF`, holds the other half). -/
@[no_expose] def rbClaimC (γ : BNames) (n : GoString) : IProp GF :=
  iprop(∃ (c : Option BktData) (w : Option BktData × Bool),
    rbElem γ n ((1 : Qp).half + (1 : Qp).half.half.half) (c, false) ∗
    ghostMapElem γ.rbc n (DFrac.own (1 : Qp).half) (some w) ∗ ⌜w.1 = c⌝)

/-- One tracked bucket in the claim invariant, claimed (`cl`) or not. -/
@[no_expose] def rbClaimOne (γ : BNames) (n : GoString) (cl : Bool) : IProp GF :=
  if cl then rbClaimC γ n else rbClaimU γ n

/-- **The claim invariant** (A6.2 of `auth-schema-srv`, 2026-11-17, `notes/auth-schema-srv-a6-claim-scope.md`):
the claim elements' authority, every tracked bucket of the table among the tracked names, and each
tracked bucket, claimed or not (`Cl`). Sealed (`@[no_expose]`): only the backend's proofs open it (the
writes and the flag clears, `TrackedLemmas.lean`; the steps of the readers' state and the claim,
`ClaimedLemmas.lean`). It lives in `inv rbClaimN`, held by the batch lock's side (`rbSide`) and by
the claim tokens (`rbClaimToks`), so a client claims without the batch lock (`rbOwnIn_claim`). -/
@[no_expose] def rbClaimInv (γ : BNames) (P : BParams) : IProp GF :=
  iprop(∃ (M : GMap GoString (Option (Option BktData × Bool))) (Cl : GoString → Bool),
    ghostMapAuth γ.rbc 1 M ∗
    ⌜∀ n i, P.BT.lookup n = some i → P.RB n = true → γ.rbD.lookup n ≠ none⌝ ∗
    [∗map] n ↦ _u ∈ γ.rbD, rbClaimOne γ n (Cl n))

instance rbClaimU_timeless (γ : BNames) (n : GoString) : Timeless (rbClaimU (GF := GF) γ n) := by
  unfold rbClaimU; infer_instance

instance rbClaimC_timeless (γ : BNames) (n : GoString) : Timeless (rbClaimC (GF := GF) γ n) := by
  unfold rbClaimC; infer_instance

instance rbClaimOne_timeless (γ : BNames) (n : GoString) (cl : Bool) :
    Timeless (rbClaimOne (GF := GF) γ n cl) := by
  unfold rbClaimOne; cases cl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance rbClaimInv_timeless (γ : BNames) (P : BParams) : Timeless (rbClaimInv (GF := GF) γ P) := by
  unfold rbClaimInv
  have : ∀ Cl : GoString → Bool, Timeless ([∗map] n ↦ _u ∈ γ.rbD, rbClaimOne (GF := GF) γ n (Cl n)) :=
    fun _ => BigSepM.bigSepM_timeless fun {_} {_} _ => inferInstance
  infer_instance

open Classical in
/-- **The claim tokens of the tracked buckets in `S`** (A6.2 of `auth-schema-srv`, §R.1, 2026-11-17):
the claim invariant, and half of each tracked bucket's claim element at `none` (the invariant's
unclaimed branch holds the other half). A claim (`rbOwnIn_claim`) consumes a bucket's token: one token
per bucket exists (`New` allocates it, and `newPostK` hands it out once), so a bucket is claimed at most
once, whoever holds the batch lock. Sealed (`@[no_expose]`). The batch lock never holds a token, so
`Close` never hands one out (`bStopView`). -/
@[no_expose] def rbClaimToks (γ : BNames) (P : BParams) (S : GoString → Prop) : IProp GF :=
  iprop(inv rbClaimN (rbClaimInv γ P) ∗
    [∗map] n ↦ _u ∈ γ.rbD, (if S n then ghostMapElem γ.rbc n (DFrac.own (1 : Qp).half)
      (none : Option (Option BktData × Bool)) else iprop(True)))

/-- **The batch lock's side of the tracked buckets** at contents `r`: the ghost map's authority,
a quarter of its elements (the shape of the client's `rbOwn`, so that a snapshot's
observation is handed one), every tracked bucket of the table among its names (a session's
write goes to one), and (A6.2) the claim invariant. Sealed (`@[no_expose]`): its authority is what
clears the pending flags, which only `Unlock`'s proof may do (`rbSide_idle`, private to
`TrackedLemmas.lean`, which `batchTxBuffered__Unlock.lean` imports with `import all`);
`TrackedLemmas.lean` and `NewAlloc.lean` `import all` this module. By convention only: no gate checks
the `import all`s yet. (A1.7 of `auth-schema-srv`, 2026-11-17) `I` holds of every tracked bucket whose
flag is clear (in the batch lock's state: `tkI`, the bucket untouched by the session or written only
through a claimed part, A6.2). -/
@[no_expose] def rbSide (γ : BNames) (P : BParams) (r : GMap GoString BktData)
    (I : GoString → Prop := fun _ => True) : IProp GF :=
  iprop((∃ M : GMap GoString (Option BktData × Bool), ghostMapAuth γ.rbk 1 M) ∗
    (∃ F : GoString → Bool, rbPartF γ (fun _ => True) r F ∗
      ⌜∀ n, γ.rbD.lookup n ≠ none → F n = false → I n⌝) ∗
    ⌜∀ n i, P.BT.lookup n = some i → P.RB n = true → γ.rbD.lookup n ≠ none⌝ ∗
    inv rbClaimN (rbClaimInv γ P))

/-- The batch lock's halves of what it tracks of the writer's contents `S`: the hook's own keys
(`γ.hkd`) and the tracked buckets (`rbSide`, `I` of the buckets with no write pending). -/
def trkHalf (γ : BNames) (P : BParams) (S : Data) (I : GoString → Prop := fun _ => True) : IProp GF :=
  iprop(ghostVar γ.hkd (1 : Qp).half (hkData P S) ∗ rbSide γ P (rbData P S) I)

/-- (A1.7) What the batch lock's state says of a tracked bucket with no write pending: the session left
it untouched, or (A6.2) wrote it only through a claimed part (a claimed write leaves the flag clear,
`rbClaimC`, and records itself in `st.cw`). -/
def tkI (P : BParams) (st : BSess) : GoString → Prop :=
  fun n => P.RB n = true → st.tk n = .idle ∨ st.cw n = true

/-- Two states with the same tracked buckets' kinds and claimed writes say the same of them. -/
theorem tkI_congr {P : BParams} {st st' : BSess}
    (h : ∀ n, P.RB n = true → st'.tk n = st.tk n ∧ st'.cw n = st.cw n) :
    tkI P st' = tkI P st :=
  funext fun n => propext ⟨fun h1 hRB => (h n hRB).1 ▸ (h n hRB).2 ▸ h1 hRB,
    fun h1 hRB => (h n hRB).1.symm ▸ (h n hRB).2.symm ▸ h1 hRB⟩

/-- **`readTx.mu`'s share `q` of the tracked buckets' readers' contents** at the readers' state `rv`
(A1 of `auth-schema-srv`, D3, 2026-11-17): of each tracked bucket's element of `γ.rbr`, at `q/2`, its
readers' contents `rvBkt P rv n`. Changing them needs the other half (the batch lock's, `rbrSide`, or a
claiming client's), so they change only where the batch lock's holder changes the readers' state under
`readTx`'s write lock. Sealed (`@[no_expose]`, A1.9): a client cannot turn a part of it into an `rbRd`. -/
@[no_expose] def rbrHalves (γ : BNames) (P : BParams) (q : Qp) (rv : RView) : IProp GF :=
  [∗map] n ↦ _u ∈ γ.rbD, ghostMapElem γ.rbr n (DFrac.own q.half) (rvBkt P rv n)

instance rbrHalves_timeless (γ : BNames) (P : BParams) (q : Qp) (rv : RView) :
    Timeless (rbrHalves (GF := GF) γ P q rv) := by
  unfold rbrHalves
  exact BigSepM.bigSepM_timeless fun {_} {_} _ => inferInstance

/-- **A client's share `q` of a claimed tracked bucket's readers' contents** (A1 of `auth-schema-srv`,
D3/D4, 2026-11-17): every reader holding `readTx`'s read lock sees `v` in bucket `n` (`rtHeldF_rbRd`). A
client gets the half of an element by claiming the bucket (A1.7) and keeps it where its readers can open it;
its other half is `readTx.mu`'s (`rbrHalves`), so it changes only with the client's, through `Unlock`'s
accessor (A1.5). Sealed (`@[no_expose]`, A1.9): made only by the claim (`batchLocked_claim`), used through
its laws (`ReadLemmas.lean`: `rtHeldF_rbRd`, `rbRd_frac`, `rbRd_agree`). -/
@[no_expose] def rbRd (γ : BNames) (n : GoString) (q : Qp) (v : BktData) : IProp GF :=
  iprop(⌜γ.rbD.lookup n ≠ none⌝ ∗ ghostMapElem γ.rbr n (DFrac.own q.half) v)

instance rbRd_timeless (γ : BNames) (n : GoString) (q : Qp) (v : BktData) :
    Timeless (rbRd (GF := GF) γ n q v) := by
  unfold rbRd; infer_instance

/-- The batch lock's side of one tracked bucket's readers' element, in the state `st` (A1, D3; A6.2:
uniform): a quarter of it at the batch lock's readers' state `(C, R)`, claimed or not (the claim
invariant, `rbClaimInv`, or the claimed part's `rbRd` holds the last quarter). -/
@[no_expose] def rbrOne (γ : BNames) (P : BParams) (st : BSess) (n : GoString) : IProp GF :=
  ghostMapElem γ.rbr n (DFrac.own (1 : Qp).half.half) (rvBkt P (st.C, st.R) n)

/-- **The batch lock's side of the tracked buckets' readers' contents** in the state `st` (A1 of
`auth-schema-srv`, D3, 2026-11-17): the authority of `γ.rbr`, every tracked name a tracked bucket,
the mode fact, and each bucket's `rbrOne`. Sealed (`@[no_expose]`): its authority changes the readers'
contents, which only the backend's proofs may do (the laws in `TrackedLemmas.lean`). (A6.2: the claim
elements' authority moved to the claim invariant, `rbClaimInv`.) -/
@[no_expose] def rbrSide (γ : BNames) (P : BParams) (st : BSess) (c : Bool := false) : IProp GF :=
  iprop((∃ M : GMap GoString BktData, ghostMapAuth γ.rbr 1 M) ∗
    ⌜∀ n, γ.rbD.lookup n ≠ none → P.RB n = true⌝ ∗ ⌜cwOk c st⌝ ∗
    [∗map] n ↦ _u ∈ γ.rbD, rbrOne γ P st n)

/-- The batch lock's halves of what it tracks in the state `st`: of the writer's contents
(`trkHalf`) and of the tracked buckets' readers' contents (`rbrSide`, A1). -/
def trkSide (γ : BNames) (P : BParams) (st : BSess) (c : Bool := false) : IProp GF :=
  iprop(trkHalf γ P st.S (tkI P st) ∗ rbrSide γ P st c)

/-- Two contents with the same tracked data have the same halves. -/
theorem trkHalf_eq (γ : BNames) (P : BParams) {S S' : Data} (h1 : hkData P S' = hkData P S)
    (h2 : rbData P S' = rbData P S) (I : GoString → Prop := fun _ => True) :
    trkHalf (GF := GF) γ P S I = trkHalf γ P S' I := by
  unfold trkHalf; rw [h1, h2]

/-! ## The history of the read side, and the cache's marks -/

/-- The read side's `i`-th state at version `ver` was `rv` (persistent). -/
def histAt (γ : BNames) (ver : w64) (i : Nat) (rv : RView) : IProp GF :=
  ghostMapElem γ.hist (ver, i) DFrac.discard rv

/-- The state `(ver, i)` was copied into the cache (persistent). -/
def cachedAt (γ : BNames) (ver : w64) (i : Nat) : IProp GF :=
  ghostMapElem γ.cached (ver, i) DFrac.discard true

/-- The state `(ver, i)` is an `Unlock`'s window: never copied into the cache (persistent). -/
def poisonAt (γ : BNames) (ver : w64) (i : Nat) : IProp GF :=
  ghostMapElem γ.cached (ver, i) DFrac.discard false

instance histAt_persistent (γ : BNames) (ver : w64) (i : Nat) (rv : RView) :
    Persistent (histAt (GF := GF) γ ver i rv) := by
  unfold histAt; infer_instance

instance cachedAt_persistent (γ : BNames) (ver : w64) (i : Nat) :
    Persistent (cachedAt (GF := GF) γ ver i) := by
  unfold cachedAt; infer_instance

instance poisonAt_persistent (γ : BNames) (ver : w64) (i : Nat) :
    Persistent (poisonAt (GF := GF) γ ver i) := by
  unfold poisonAt; infer_instance

/-- The cache's marks (`true`: copied; `false`: a window, never copied): all at states up to
the current one `k` (`γ.cur`, its other half `readTx.mu`'s), the current one not a window's
unless the window is open (`win`); while it is, the clients' whole share of the view is here.
The clients' token's other half is always here. -/
def cacheInv (γ : BNames) : IProp GF :=
  iprop(inv (bN.@"cached") iprop(∃ (Cs : GMap (w64 × Nat) Bool) (k : w64 × Nat) (win : Bool),
    ghostMapAuth γ.cached 1 Cs ∗
    □ ([∗map] k' ↦ b ∈ Cs, ghostMapElem γ.cached k' DFrac.discard b) ∗
    ghostVar γ.cur (1 : Qp).half (k, win) ∗
    ghostVar γ.cvw (1 : Qp).half () ∗
    ⌜(∀ k' b, Cs.lookup k' = some b → keyLe k' k) ∧ (win = false → Cs.lookup k ≠ some false)⌝ ∗
    (⌜win = false⌝ ∨ ∃ vd, bView γ 1 vd)))

instance cacheInv_persistent (γ : BNames) : Persistent (cacheInv (GF := GF) γ) := by
  unfold cacheInv; infer_instance

/-! ## `txMu` and the intervals -/

/-- `txMu`'s resource: the two exchange tokens at `q`. -/
def tmTok (γ : BNames) (q : Qp) : IProp GF := iprop(ghostVar γ.txa q ())

/-- What the buckets cache of an interval over `D` holds, by the table's ids: handles of `D`'s
buckets, or nil for a bucket `D` does not have. -/
def cmFacts (γ : BNames) (P : BParams) (rtx : Loc) (nm : DBNames) (D : Data) (M : GMap w64 Loc) : IProp GF :=
  iprop([∗map] i ↦ bk ∈ M, ∃ n : GoString, ⌜P.BT.lookup n = some i⌝ ∗
    (⌜D.lookup n = none ∧ bk = Loc.null⌝ ∨
     ∃ m : BktData, ⌜D.lookup n = some m ∧ bk ≠ Loc.null⌝ ∗ wBkt rtx nm bk n 0))

/-- A fraction `q` (a rational, `0` for none) of the buckets map `cm` holding `M`. -/
def mapPart (cm : GoMap) (q : Rat) (M : GMap w64 Loc) : IProp GF :=
  if h : 0 < q then iprop(cm ↦${DFrac.own ⟨q, h⟩} M) else iprop(True)

/-- A fraction `q` (a rational, `0` for none) of `txMu`'s first token. -/
def tokPart (γ : BNames) (q : Rat) : IProp GF :=
  if h : 0 < q then ghostVar γ.txa ⟨q, h⟩ () else iprop(True)

instance cmFacts_timeless (γ : BNames) (P : BParams) (rtx : Loc) (nm : DBNames) (D : Data) (M : GMap w64 Loc) :
    Timeless (cmFacts (GF := GF) γ P rtx nm D M) := by
  unfold cmFacts; infer_instance

instance cmFacts_persistent (γ : BNames) (P : BParams) (rtx : Loc) (nm : DBNames) (D : Data) (M : GMap w64 Loc) :
    Persistent (cmFacts (GF := GF) γ P rtx nm D M) := by
  unfold cmFacts; infer_instance

instance mapPart_timeless (cm : GoMap) (q : Rat) (M : GMap w64 Loc) :
    Timeless (mapPart (GF := GF) cm q M) := by
  unfold mapPart; split <;> infer_instance

instance tokPart_timeless (γ : BNames) (q : Rat) : Timeless (tokPart (GF := GF) γ q) := by
  unfold tokPart; split <;> infer_instance

/-- An interval's buckets cache, exchanged against `txMu`'s first token (a fraction of the map
for the same fraction of the token: the invariant holds the map at `qm` and the token at
`1 - qm`). (Until stage S1, 2026-11-17, also its transaction's statistics, `rtxStats`, against a
second token: the proved bbolt's `Tx.Bucket` and `Bucket.Cursor` take any fraction of a read
transaction.) -/
def intvInv (γ : BNames) (P : BParams) (rtx : Loc) (nm : DBNames) (cm : GoMap) (D : Data) : IProp GF :=
  iprop(inv (bN.@"intv") iprop(∃ (M : GMap w64 Loc) (qm : Rat), □ cmFacts γ P rtx nm D M ∗
      ⌜0 ≤ qm ∧ qm ≤ 1⌝ ∗ mapPart cm qm M ∗ tokPart γ (1 - qm)))

instance intvInv_persistent (γ : BNames) (P : BParams) (rtx : Loc) (nm : DBNames) (cm : GoMap) (D : Data) :
    Persistent (intvInv (GF := GF) γ P rtx nm cm D) := by
  unfold intvInv; infer_instance

/-! ## The interval's `WaitGroup` -/

/-- The interval's `WaitGroup` is open to readers (fractional: `readTx.mu`'s resource holds it;
the commit that ends the interval deposits it whole). -/
def wgOpen (γw : GName) (q : Qp) : IProp GF := ghostVar γw q ()

/-- A reader's share of the interval: its fraction of the transaction's `txLive`, and its
receipt. The transaction reads the snapshot `D` of the database generation `nm`. -/
def rdShare (γ : BNames) (rtx : Loc) (nm : DBNames) (D : Data) (γo : GName) (k : Nat) (q : Qp) : IProp GF :=
  iprop(txLive rtx nm q (bbolt.TxView.ro D) ∗ ghostMapElem γo k (DFrac.own 1) q)

/-- The interval's `WaitGroup` protocol (the invariant's body). Active: the counter is the
number of outstanding receipts (each reader also brought a budget token); the pool and the
receipts sum to half the transaction (the other half is `readTx.mu`'s while the interval is
current); open to readers, or closed (`wgOpen 1` inside: no reader adds any more; the commit
then holds the waiters' authority). Finished: the rollback goroutine's `Wait` found the counter
0 and took the pool, leaving its token `γt`. -/
def wgBody (γ : BNames) (rtx : Loc) (nm : DBNames) (D : Data) (γwg : sync.WaitGroupNames) (γw γo γt : GName) :
    IProp GF :=
  iprop((∃ (n : w32) (outs : GMap Nat Qp) (pool : Qp),
      sync.ownWaitGroup γwg n ∗ ghostMapAuth γo 1 outs ∗ txLive rtx nm pool (bbolt.TxView.ro D) ∗
      ownToks γ.rdt (sint.nat n) ∗ rdRest nm ∗
      ⌜sint.Z n = (GMap.size outs : Int) ∧ (pool : Rat) + qsum outs = 1 / 4⌝ ∗
      (sync.ownWaitGroupWaiters γwg 0 ∨ wgOpen γw 1)) ∨
    (ghostMapAuth γo 1 (∅ : GMap Nat Qp) ∗ wgOpen γw 1 ∗ ghostVar γt 1 ()))

/-- The interval's `WaitGroup` and its protocol, with the readers' budget's authority, and (stage
S1: the protocol's pool, a bbolt transaction, is not timeless; `wgBody_later`) the database. -/
def wgInv (γ : BNames) (rtx : Loc) (nm : DBNames) (D : Data) (wg : Loc) (γw γo γt : GName) : IProp GF :=
  iprop(∃ (γwg : sync.WaitGroupNames) (db : Loc), sync.isWaitGroup wg γwg (bN.@"wg") ∗
    inv (bN.@"wgi") (wgBody γ rtx nm D γwg γw γo γt) ∗ ownTokAuthDfrac γ.rdt DFrac.discard rdMax ∗
    isDB db nm)

instance wgInv_persistent (γ : BNames) (rtx : Loc) (nm : DBNames) (D : Data) (wg : Loc) (γw γo γt : GName) :
    Persistent (wgInv (GF := GF) γ rtx nm D wg γw γo γt) := by
  unfold wgInv; infer_instance

/-- **The protocol's body after a later**, given the database: its pool's transaction is not
timeless (`txLive_later`), the rest is. -/
theorem wgBody_later (db : Loc) (γ : BNames) (rtx : Loc) {nm : DBNames} (D : Data) (γwg : sync.WaitGroupNames)
    (γw γo γt : GName) :
    isDB (GF := GF) db nm ⊢ ▷ wgBody γ rtx nm D γwg γw γo γt -∗ ◇ wgBody γ rtx nm D γwg γw γo γt := by
  iintro #Hdb Hb
  unfold wgBody wgOpen
  icases Hb with (Hb | >Hf)
  · imod later_exists_except0 $$ Hb with ⟨%n, Hb⟩
    imod later_exists_except0 $$ Hb with ⟨%outs, Hb⟩
    imod later_exists_except0 $$ Hb with ⟨%pool, Hb⟩
    icases Hb with ⟨>Hwg, >Ha, Hl, >Ht, >Hrr, >%Hp, >Hw⟩
    ihave Hl := txLive_later db rtx nm pool (bbolt.TxView.ro D) $$ Hdb Hl
    imod Hl
    imodintro
    ileft
    iexists n, outs, pool
    iframe
    ipureintro; exact Hp
  · imodintro; iright; iexact Hf

/-! ## `readTx.mu` -/

/-- **The deletable keys' registration** (persistent): the saved predicate `Φ` of
(bucket, key) pairs at the backend's name `γ.dlg`, fixed by the backend's creator, with the flag
`γ.dlb` at `true` (keys may be deletable). -/
def dlReg (γ : BNames) (Φ : GoString × GoString → IProp GF) : IProp GF :=
  iprop(savedPredOwn γ.dlg DFrac.discard Φ ∗ dghostVar γ.dlb DFrac.discard true)

/-- **Nothing is deletable** (persistent; O1's fallback): the creator fixed the backend's
deletable-keys flag at `false` (a backend whose creator registered nothing as deletable: the old
bridge's, D22's restore over a new backend). Not `mvcc.bkNoCmp`, which says the backend's data
records no compaction (no compaction keys in `meta`): a fact about the data at opening, for
`restore`. Rules out every deletable key with no later (`dlNoDel_noDel`). -/
def dlNoDel (γ : BNames) : IProp GF := dghostVar γ.dlb DFrac.discard false

instance dlNoDel_persistent (γ : BNames) : Persistent (dlNoDel (GF := GF) γ) := by
  unfold dlNoDel; infer_instance

instance dlReg_persistent (γ : BNames) (Φ : GoString × GoString → IProp GF) :
    Persistent (dlReg (GF := GF) γ Φ) := by
  unfold dlReg; infer_instance

/-- **The key `nk` (bucket, key) is deletable** (persistent): the registered predicate holds of it. -/
def dlIs (γ : BNames) (nk : GoString × GoString) : IProp GF :=
  iprop(∃ Φ : GoString × GoString → IProp GF, dlReg γ Φ ∗ □ Φ nk)

instance dlIs_persistent (γ : BNames) (nk : GoString × GoString) :
    Persistent (dlIs (GF := GF) γ nk) := by
  unfold dlIs; infer_instance

/-- **A physical view thin of the logical view `L`** (persistent): every entry of the physical
view `vd` is `L`'s, and an entry of `L` missing from `vd` is a deletable key. -/
def thinV (γ : BNames) (vd L : VData) : IProp GF :=
  iprop(⌜∀ nk v, vd.lookup nk = some v → L.lookup nk = some v⌝ ∗
    □ ∀ nk, ⌜L.lookup nk ≠ none ∧ vd.lookup nk = none⌝ -∗ dlIs γ nk)

instance thinV_persistent (γ : BNames) (vd L : VData) : Persistent (thinV (GF := GF) γ vd L) := by
  unfold thinV; infer_instance

/-- An exact view is thin. -/
theorem thinV_refl (γ : BNames) (vd : VData) : ⊢ thinV (GF := GF) γ vd vd := by
  iunfold thinV
  isplitr
  · ipureintro; intro nk v h; exact h
  · iintro !> %nk %h
    exact absurd h.2 h.1

/-- **A cached read buffer reads thin of the logical view** (3.2; Draft): the cached copies of the states up to `idx` at the current version read thin of the
logical view `L` (until the stage: "exactly as the current state"; now (a tombstone put and compacted within one commit interval: a
reader of the cached buffer may still see the deleted key, which it never looks up). -/
def cacheValid (γ : BNames) (P : BParams) (rv : RView) (idx : Nat) (L : VData) :
    IProp GF :=
  iprop(□ ∀ (i : Nat) (rv' : RView), ⌜i ≤ idx⌝ -∗ histAt γ rv.2.ver i rv' -∗
    cachedAt γ rv.2.ver i -∗ thinV γ (vData P (rv.1, rv'.2)) L)

instance cacheValid_persistent (γ : BNames) (P : BParams) (rv : RView) (idx : Nat) (L : VData) :
    Persistent (cacheValid (GF := GF) γ P rv idx L) := by
  unfold cacheValid; infer_instance

/-- **A quarter of the readers' view, over the logical view** (the thin-view Draft round): the
ghost share at the logical view `L` the clients hold, and the physical view `phys` thin of it
(`thinV`). Until the stage the share held the physical view itself; an exact holder is the instance
`L = phys` (`viewQ_exact`). -/
def viewQ (γ : BNames) (q : Qp) (phys L : VData) : IProp GF :=
  iprop(ghostVar γ.view q L ∗ thinV γ phys L)

/-- The view's quarters split and combine (`thinV` persistent). -/
theorem viewQ_split (γ : BNames) (a b : Qp) (phys L : VData) :
    viewQ (GF := GF) γ (a + b) phys L ⊣⊢ viewQ γ a phys L ∗ viewQ γ b phys L := by
  unfold viewQ
  constructor
  · iintro ⟨Hv, #Ht⟩
    icases ghostVar_split γ.view L a b $$ Hv with ⟨H1, H2⟩
    iframe H1 H2
    iframe #
  · iintro ⟨⟨H1, #Ht⟩, ⟨H2, -⟩⟩
    icombine H1 H2 as Hv
    iframe Hv
    iframe #

-- (backend-snapshot B2, from `InvSnapshot.lean`: the registrations' wands name them)
/-- **The batch lock's quarter of the readers' view, its physical view at `vd`** (see the file
header): the quarter at some logical view `L` that `vd` is thin of (question 2, option (a), the
user's, 2026-10-29: the batch lock's quarter is over the logical view, `batchViewQ`; until then the
quarter at `vd` itself, an instance: `viewQ_exact`). -/
def viewAt (γ : BNames) (vd : VData) : IProp GF :=
  iprop(∃ L : VData, viewQ γ (1 : Qp).half.half vd L)

/-- **The batch lock's quarter of the readers' view at a commit, with the safe-range buckets'
deleted entries** (the user's decision, 2026-11-04, probe M2: a snapshot's observation knows the
safe-range bucket exactly): the quarter at a logical view `L`, the physical view `vd` thin of it,
and `vd` exactly `L` but the deleted entries `X` on the safe-range buckets (`dlVd`). -/
def viewAtD (γ : BNames) (P : BParams) (vd X : VData) : IProp GF :=
  iprop(∃ L : VData, viewQ γ (1 : Qp).half.half vd L ∗ ⌜dlVd P vd L X⌝)

/-- A quarter at an exact view. -/
theorem viewQ_exact (γ : BNames) (q : Qp) (vd : VData) :
    ghostVar (GF := GF) γ.view q vd ⊢ viewQ γ q vd vd := by
  iintro H
  iunfold viewQ
  iframe H
  iapply thinV_refl

/-- The read buffer's buffers are writable (a free slot each). -/
def bksOk (Pb : BksPhys) (B : GMap w64 (List Ent)) : Prop :=
  ∀ id x es, Pb.lookup id = some x → B.lookup id = some es → bbOk x.2 es

/-- The interval's resources at `q`: open (a bbolt read transaction over `D`, its invariants,
`wgOpen` at `q`), or the backend stopped. -/
def rtIntv (γ : BNames) (P : BParams) (q : Qp) (rd : RdSt) (cm : GoMap) (D : Data)
    (p : Qp := q.half) : IProp GF :=
  if rd.live then
    iprop(txLive rd.rtx rd.nm p (bbolt.TxView.ro D) ∗ □ intvInv γ P rd.rtx rd.nm cm D ∗
      □ wgInv γ rd.rtx rd.nm D rd.wg rd.γw rd.γo rd.γt ∗ wgOpen rd.γw q ∗ ghostVar rd.γt q ())
  else iprop(⌜rd.rtx = Loc.null⌝ ∗ bStopped γ)

/-- `readTx.mu`'s share `q` of the read buffer's clean flag (`γ.cln`, at the layout's `rd.cln`),
and what the flag promises: the read buffer clean off the hook's buckets (the restore plan's
R5a); and (A1 of `auth-schema-srv`, 2026-11-17) its share of the tracked buckets' readers' contents
(`rbrHalves`); and (I-B, D67 step 1b) its share of the committed data's hook keys (`γ.hkc`, `hkcOwn`). -/
def clnPart (γ : BNames) (P : BParams) (q : Qp) (rd : RdSt) (rv : RView) : IProp GF :=
  iprop(ghostVar γ.cln q.half rd.cln ∗ ⌜rd.cln = true → rbClean P rv.2⌝ ∗ rbrHalves γ P q rv ∗
    ghostVar γ.hkc q.half.half (hkData P rv.1))

instance clnPart_timeless (γ : BNames) (P : BParams) (q : Qp) (rd : RdSt) (rv : RView) :
    Timeless (clnPart (GF := GF) γ P q rd rv) := by
  unfold clnPart; infer_instance

/-- `readTx.mu`'s resource at `q` but the read buffer, the buckets map's field and the view's
quarter, in the layout `rd`, the readers' state `rv`, the buckets map `cm` and the history `H`:
the ghost variables' shares (the layout, the state
and window agreed with the batch lock (`γ.rvs`), the current state's key and window agreed with
`cacheInv` (`γ.cur`)), the history's authority, the shared transaction's fields, the facts (the
read buffer canonical, of the table's buckets and writable; the current state the latest of
the history; a window only at a version's first state), the cache's validity, the window's
poison mark, the readers' budget's authority, the interval, and a lower bound of the compaction
keys' flag taken when `rv` was set (`fkRd`: set wherever `rv` changes, at the constructor, the
`Unlock`'s write-back (`wb_core`) and the commit (`rtRes_cm_close`); `CommitAndStop` commits
through `batchTxBuffered.commit` and `unsafeCommit`, so its stop branch of `rtRes_cm_close` sets it
too; the backend-compaction stage, 2026-10-29). -/
def rtCore (γ : BNames) (P : BParams) (rt : Loc) (q : Qp) (rd : RdSt) (rv : RView)
    (cm : GoMap) (H : GMap (w64 × Nat) RView) (p : Qp := q.half) (L : VData := vData P rv) :
    IProp GF :=
  iprop(ghostVar γ.rd q rd ∗
    ghostVar γ.rvs q.half (rv, rd.win, rd.nm) ∗ ghostVar γ.cur q.half ((rv.2.ver, rd.idx), rd.win) ∗
    clnPart γ P q rd rv ∗
    ghostMapAuth γ.hist q H ∗
    rtxOf (baseOf rt) ↦{DFrac.own q.half} rd.rtx ∗ rwgOf (baseOf rt) ↦{DFrac.own q} rd.wg ∗
    ⌜rv.2.Wf ∧ idsOk P rv.2.bks ∧ H.lookup (rv.2.ver, rd.idx) = some rv ∧
      (∀ k rv', H.lookup k = some rv' → keyLe k (rv.2.ver, rd.idx)) ∧
      (rd.win = true → rd.idx = 0) ∧ safeRv P rv⌝ ∗
    histAt γ rv.2.ver rd.idx rv ∗ cacheValid γ P rv rd.idx L ∗
    (if rd.win then poisonAt γ rv.2.ver rd.idx else iprop(True)) ∗
    ownTokAuthDfrac γ.rdt DFrac.discard rdMax ∗ rtIntv γ P q rd cm rv.1 p ∗ fkRd γ P rv)

/-- `rtCore` with the view's quarter (at `q`), over the logical view `L` (the physical state's
view `vData P rv` thin of it: `viewQ`; exact by default). -/
def rtRest (γ : BNames) (P : BParams) (rt : Loc) (q : Qp) (rd : RdSt) (rv : RView)
    (cm : GoMap) (H : GMap (w64 × Nat) RView) (p : Qp := q.half) (L : VData := vData P rv) :
    IProp GF :=
  iprop(viewQ γ q.half.half (vData P rv) L ∗ rtCore γ P rt q rd rv cm H p L)

/-- `readTx.mu`'s resource at `q`, in the layout `rd`, the readers' state `rv` and the history
`H`: the read buffer at `q` (writable buffers), the buckets map's field, and the rest. -/
def rtResAt (γ : BNames) (P : BParams) (rt : Loc) (q : Qp) (rd : RdSt) (rv : RView)
    (H : GMap (w64 × Nat) RView) (p : Qp := q.half) (L : VData := vData P rv) : IProp GF :=
  iprop(∃ (m : GoMap) (Pb : BksPhys) (cm : GoMap),
    rbAt (rbufOf (baseOf rt)) (DFrac.own q.half) m Pb rv.2 ∗ ⌜bksOk Pb rv.2.bks⌝ ∗
    rbktOf (baseOf rt) ↦{DFrac.own q.half} cm ∗ rtRest γ P rt q rd rv cm H p L)

/-- `readTx.mu`'s resource at `q`. (I-B; D67 step 1c, ledger 1df751cf45e) Its ghost parts at `q`, its physical
points-tos (the read buffer, the buckets map's and the transaction's fields) at `q/2`: the batch lock holds the
other physical half (`rtPhB`). -/
def rtRes (γ : BNames) (P : BParams) (rt : Loc) (q : Qp) : IProp GF :=
  iprop(∃ (rd : RdSt) (rv : RView) (H : GMap (w64 × Nat) RView) (L : VData),
    rtResAt γ P rt q rd rv H q.half L)

/-- (I-B; D67 step 1c, ledger 1df751cf45e) **The batch lock's physical half of the shared read transaction**, over
the readers' state `rv` and the interval's bbolt transaction `rtx`: half of the read buffer, of the buckets map's
and of the transaction's fields (`readTx.mu`'s resource holds the other halves, `rtResAt`), a quarter of the
interval's transaction (`readTx.mu` ½, the `WaitGroup`'s pool and receipts ¼: `wgBody`) and the interval's
invariant. I-B, D67 step 3a. Its quarter of the committed hook keys agrees with a client's half, and
`hkRdV` ties the buffered lookup to those keys. A write-locker of `readTx` (only the batch lock's holder: the commit, `Unlock`'s write-back) joins it in. -/
def rtPhB (γ : BNames) (P : BParams) (rt : Loc) (rtx : Loc) (nm : DBNames) (rv : RView) : IProp GF :=
  iprop(∃ (m : GoMap) (Pb : BksPhys) (cm : GoMap),
    rbAt (rbufOf (baseOf rt)) (DFrac.own (1 : Qp).half) m Pb rv.2 ∗
    rbktOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} cm ∗ rtxOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} rtx ∗
    txLive rtx nm (1 : Qp).half.half (bbolt.TxView.ro rv.1) ∗ □ intvInv γ P rtx nm cm rv.1 ∗
    ghostVar γ.hkc (1 : Qp).half.half (hkData P rv.1) ∗
    ⌜bksOk Pb rv.2.bks ∧ rv.2.Wf ∧ idsOk P rv.2.bks ∧ hkRdV P rv⌝)

/-- (I-B; D67 step 1c, ledger 1df751cf45e) **The batch lock's holder's view of the shared read transaction**, read
without `RLock` (Go's `UnsafeConsistentIndex` from the post-lock hook: `readTx.UnsafeRange.specBL`): the batch
lock's physical half (`rtPhB`) over the readers' state `rv` and bbolt's transaction `rtx`, with its slot of `txMu`
(what `baseReadTx.UnsafeRange` read-locks). Held in `batchPhys` at `(st.C, st.R)`. -/
def rtHeldBLN (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (nm : DBNames) (rv : RView) : IProp GF :=
  iprop(∃ (rt tm : Loc), bF go!"readTx" b ↦□ rt ∗ rtPhB γ P rt rtx nm rv ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    sync.ownRWMutex tm (fun q => tmTok γ q) ∗ ghostVar γ.inm (1 : Qp).half nm)

/-- (#92 landing 1) `rtHeldBLN` at the interval's names, whatever they are: what a client lends a post-lock hook
(its `BL`). The batch lock keeps the other half of `γ.inm`, which pins the names the hook gives back. -/
def rtHeldBL (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (rv : RView) : IProp GF :=
  iprop(∃ nm : DBNames, rtHeldBLN γ P b rtx nm rv)

/-- (I-B; D67 step 1c, ledger 1df751cf45e) `rtHeldBLN` at some transaction: what `batchPhys` holds, at `(st.C, st.R)`
and (#92 landing 1) the interval's generation's names `nm` (the batch session's), with the other half of `γ.inm`. -/
def rtBL (γ : BNames) (P : BParams) (b : Loc) (nm : DBNames) (rv : RView) : IProp GF :=
  iprop(∃ rtx : Loc, rtHeldBLN γ P b rtx nm rv ∗ ghostVar γ.inm (1 : Qp).half nm)

/-- (#92 landing 1) The batch lock's view of the shared read transaction, lent at its names whatever they are
(`rtHeldBL`, a client's `BL`), the other half of `γ.inm` kept. -/
theorem rtBL_lend (γ : BNames) (P : BParams) (b : Loc) (nm : DBNames) (rv : RView) :
    rtBL (GF := GF) γ P b nm rv ⊢ ∃ rtx, rtHeldBL γ P b rtx rv ∗ ghostVar γ.inm (1 : Qp).half nm := by
  unfold rtBL rtHeldBL
  iintro ⟨%rtx, HrB, Hinm⟩
  iexists rtx
  iframe Hinm
  iexists nm
  iexact HrB

/-- (#92 landing 1) The lent view back, at the kept half's names (`γ.inm`'s agreement). -/
theorem rtBL_unlend (γ : BNames) (P : BParams) (b rtx : Loc) (nm : DBNames) (rv : RView) :
    rtHeldBL (GF := GF) γ P b rtx rv ∗ ghostVar γ.inm (1 : Qp).half nm ⊢ rtBL γ P b nm rv := by
  unfold rtBL rtHeldBL rtHeldBLN
  iintro ⟨⟨%nm', %rt, %tm, #Hrt, Hph, #Htm, Hmu, Hi1⟩, Hi2⟩
  icombine Hi1 Hi2 gives %Heq
  obtain ⟨-, rfl⟩ := Heq
  iexists rtx
  isplitl [Hph Hmu Hi1]
  · iexists rt, tm
    iframe Hph Hmu Hi1; iframe #
  · iexact Hi2


/-! ## The cache -/

/-- A cached copy at `bp` (persistent: readers share it; its version field 0, as `unsafeCopy`
makes it), marked as the state `(ver, i)` it copied. -/
def cacheEnt (γ : BNames) (P : BParams) (bp : Loc) (ver : w64) : IProp GF :=
  iprop(∃ (c : txReadBuffer) (Pc : BksPhys) (i : Nat) (rv : RView),
    bp ↦□ c ∗ bksAt c.txBuffer'.buckets' DFrac.discard Pc rv.2.bks ∗
    histAt γ ver i rv ∗ cachedAt γ ver i ∗ ⌜rv.2.Wf ∧ idsOk P rv.2.bks ∧ c.bufVersion' = W64 0⌝)

instance bbAt_discard_persistent (bb : Loc) (p : BBPhys) (es : List Ent) :
    Persistent (bbAt (GF := GF) bb DFrac.discard p es) := by
  unfold bbAt; infer_instance

instance bksAt_discard_persistent (m : GoMap) (Pb : BksPhys) (B : GMap w64 (List Ent)) :
    Persistent (bksAt (GF := GF) m DFrac.discard Pb B) := by
  unfold bksAt; infer_instance

instance cacheEnt_persistent (γ : BNames) (P : BParams) (bp : Loc) (ver : w64) :
    Persistent (cacheEnt (GF := GF) γ P bp ver) := by
  unfold cacheEnt; infer_instance

/-- `txReadBufferCache.mu`'s resource: the cache's fields, its copy if any. -/
def cacheRes (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(∃ (bp : Loc) (ver : w64), cbufOf b ↦ bp ∗ cverOf b ↦ ver ∗
    (⌜bp = Loc.null⌝ ∨ cacheEnt γ P bp ver))

/-! ## The stopped batch transaction -/

/-- (2026-11-04, R2b-3c part 2) **What the stop's commit leaves of the batch lock's ghost shares**, at
its committed data `C`: the readers' view quarter at `C`'s physical view (over some logical view, as
`batchViewQ` after a commit) and the lock's halves of what it tracks (`trkHalf`). The stopped lock
holds none of it (`batchFree`'s `bStopped` case): `Close` hands it to its caller (`bStopView`).
(2026-11-07, the stop image: the deleted entries `X` with the quarter's agreement `dlVd`, as a
commit's `viewAtD`, so that a client's observation of the stopped data is the snapshot's.) -/
def bStopG (γ : BNames) (P : BParams) (C : Data) : IProp GF :=
  iprop((∃ L X : VData, viewQ γ (1 : Qp).half.half (sData P C) L ∗ ⌜dlVd P (sData P C) L X⌝ ∗
      dlsOwn γ X) ∗ trkHalf γ P C ∗
    -- (the `lean` merge, 2026-11-06: in place of F2's `ckHalf`) the lock's half of the compaction
    -- keys' values at `C` (`fkHalf`'s; its half of the deleted entries is with the quarter above)
    fkdOwn γ (fkVals C) ∗
    -- (2026-11-04, the restart plan's R2b-3d stage 3) a reader's lower bound of the compaction
    -- keys' flag at `C` (what the stop's commit gives its readers, `fkHalf_rd`)
    ∃ R : RBuf, fkRd γ P (C, R))

/-- (R2b-3c) **What the stopped batch transaction gives up**: bbolt's database, owned at its
committed data `C`, with the lock's ghost shares at `C` (`bStopG`, R2b-3c part 2) (the stop's
commit's; `CommitAndStop` adds the lock's client resources, `bDBOut`). -/
def bDBOutG (γ : BNames) (P : BParams) : IProp GF :=
  iprop(∃ (db : Loc) (C : Data), bDB γ db ∗ ownDB db γ.db C ∗
    -- (backend-snapshot B1) the commit invariant's half, which the stop's commit took out
    dbHalf γ.db C ∗ bStopG γ P C)

/-- (R2b-3c) **What `CommitAndStop` gives up**: the stopped batch transaction's (`bDBOutG`) and the
batch lock's client resources `W ∗ Pk`, which the stopped lock no longer holds (the stop's escrow,
`bDoneEsc`, keeps them for `Close`). -/
def bDBOut (γ : BNames) (P : BParams) (W Pk : IProp GF) : IProp GF :=
  iprop(bDBOutG γ P ∗ W ∗ Pk)

/-- (G1, 2026-11-28) **`bDBOutG` in the backend's mode `md`**: the half the stop's commit hands out is
`stopOutM` (plain: `dbHalf`, as `bDBOutG`; crash: nothing, the record staying in the commit invariant). Its
definition follows `stopOutM`'s (below), so it is stated over that predicate's arguments here. -/
def bDBOutGX (γ : BNames) (P : BParams) (Hf : Data → IProp GF) : IProp GF :=
  iprop(∃ (db : Loc) (C : Data), bDB γ db ∗ ownDB db γ.db C ∗ Hf C ∗ bStopG γ P C)

/-! ## The batch transaction -/

/-- The batch transaction's physical state for `st`: its fields, the write buffer, the
post-lock hook's field, bbolt's database and its write transaction `st.tx`, and a reader's slot
of `b.mu` (`begin` reads `b.db` under it). -/
def batchPhys (γ : BNames) (P : BParams) (b t db : Loc) (st : BSess) : IProp GF :=
  iprop(∃ hk : GoFunc,
    txFOf t ↦ st.tx ∗ pendOf t ↦ st.pend ∗ delOf t ↦ st.ndel ∗ ownWB (wbOf t) st.W ∗
    bF go!"txPostLockInsideApplyHook" b ↦ hk ∗ dghostVar γ.hook (DFrac.own (1 : Qp).half) hk ∗
    ownDBN db γ.db st.nm st.C ∗ ownWTx st.tx st.nm st.C st.S ∗ txDB st.tx st.nm db ∗
    sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗
    -- (2026-11-04, R2b-3c) the database the backend's (its stop gives it to `Close`)
    bDB γ db ∗
    -- (I-B; D67 step 1c) the batch lock's physical half of the shared read transaction
    rtBL γ P b st.nm (st.C, st.R))

/-- **The batch lock's quarter of the readers' view, over the logical view** (question 2, option (a),
2026-10-29; until then the quarter at the physical view `vData P (st.C, st.R)` itself): some logical
view `L`, the physical view thin of it (`viewQ`). Exact is the instance `L = vData P (st.C, st.R)`
(`batchViewQ_of_exact`). -/
def batchViewQ (γ : BNames) (P : BParams) (st : BSess) : IProp GF :=
  iprop(∃ L : VData, viewQ γ (1 : Qp).half.half (vData P (st.C, st.R)) L ∗ ⌜dlsW P st L⌝)

/-- **The batch lock's quarter in an `Unlock`'s commit window** (`batchGhostW`): the deleted
entries missing from the writer's contents only (the quarter is at the exact new physical view,
of which they are not; the commit's close moves it to the session's logical view). -/
def batchViewQ0 (γ : BNames) (P : BParams) (st : BSess) : IProp GF :=
  iprop(∃ L : VData, viewQ γ (1 : Qp).half.half (vData P (st.C, st.R)) L ∗ ⌜dlsS P st⌝)

/-- **The buffers fit `m`** (2026-11-22, `notes/step-bounds-plan.md`, step 2, option D): each bucket's
read and write buffers hold at most `m` entries together. -/
def bufFit (st : BSess) (m : Nat) : Prop :=
  ∀ i, (bkOf st.R.bks i).length + (bkOf st.W.bks i).length ≤ m

/-- **The buffers' receipt** (2026-11-22, step 2, option D; persistent): a persistent time receipt
`⧖ m` for a count `m` the buffers fit, and the receipt bound below `2 ^ 60` (`New`'s premise, kept
here so that no session needs it). Every entry a session puts in the write buffer is paid by a Go
step of the put itself (`wp_raise_receipt`: `⧖ m` to `⧖ (m + 1)`); a write-back moves entries to
the read buffer, a commit drops the read buffer: neither adds. So the buffers stay below the step
bound (`preceipt_lt`), whatever the commits since the last write-back (until then bounded through
the write-back budget times `hookMax`, which capped the budget at `2 ^ 40`; since, the budget
`2 ^ 62`). -/
def bufRc (st : BSess) : IProp GF :=
  iprop(∃ m, ⧖ m ∗ ⌜bufFit st m ∧ receiptBound GF ≤ 2 ^ 60⌝)

instance bufRc_persistent (st : BSess) : Persistent (bufRc (GF := GF) st) := by
  unfold bufRc; infer_instance

/-- The batch lock's share of the ghost state for `st`: the view's quarter over the logical view,
the physical view `(C, R)` thin of it (`batchViewQ`), half of
the readers' state `γ.rvs` at `(C, R)` (so the batch side's `C` and `R` are the read side's),
with no `Unlock` window open (an `Unlock`'s commit closes it for its hook's run), the write-back budget's authority (`n` tokens out), the count of write-backs
`w` (monotone) and half of `γ.used` (the `run` goroutine has the other half), a quarter of the
open token (the `run` goroutine has another quarter, the clients' `bOpen` the half: so the
batch lock is never held in a stopped backend), half of the hook's own keys `γ.hkd` and of the
tracked buckets `γ.rbk` at the writer's contents and its side of their readers' contents (`trkSide`),
half the compaction keys' flag, at
`0` only while the state has none (`fkHalf`, the backend-compaction stage, 2026-10-29), the
buffers' receipt (`bufRc`, 2026-11-22), with the
bounds of `bgOk` over the state's counters (`free`: the lock is free). -/
def batchGhostAt (γ : BNames) (P : BParams) (st : BSess) (free : Bool) (c : Bool := false) :
    IProp GF :=
  iprop(batchViewQ γ P st ∗
    ∃ (n w u : Nat), ghostVar γ.rvs (1 : Qp).half (((st.C, st.R) : RView), false, st.nm) ∗
      ownTokAuth γ.wb n ∗
      monoNatAuthOwn γ.wbc 1 w ∗ ghostVar γ.used (1 : Qp).half u ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      trkSide γ P st c ∗ fkHalf γ P st ∗ bufRc st ∗ ⌜bgOk P st free n w u⌝)

/-- The batch lock's ghost share, held (`c`: the session's mode, A1.4). -/
abbrev batchGhost (γ : BNames) (P : BParams) (st : BSess) (c : Bool := false) : IProp GF :=
  batchGhostAt γ P st false c

/-- The batch lock's resource, free: a state with `freeOk` and the client's resources `W` (the
lock holder's: an `Unlock` that changes the view gets it back with the new view) and `Pk` (the
hooks': the pre-commit hook and the post-lock hook run with it); or the backend stopped (the `run`
goroutine's `CommitAndStop`: the open token whole inside). (D11 (b), R-bk, ledger 2026-12-11) And the client's
**view-indexed** resource `Pr` at the lock side's rest view (`rbData P st.S`, the tracked buckets' buffered contents):
I-L's rest-bucket half, which a commit reads (`kbIcLawR`); `fun _ => True` for every client but the server. -/
def batchFree (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop((∃ (st : BSess) (db : Loc), batchPhys γ P b t db st ∗ batchGhostAt γ P st true ∗ ⌜freeOk P st⌝ ∗
    (W ∗ Pk ∗ Pr (rbData P st.S))) ∨
    bStopped γ)

/-- The batch lock held, in state `st` (its transaction `t`, its database `db`). -/
def batchLockedAt (γ : BNames) (P : BParams) (b t db : Loc) (st : BSess) (c : Bool := false) :
    IProp GF :=
  iprop(sync.ownMutex γ.mu (muOf t) ∗ batchPhys γ P b t db st ∗ batchGhost γ P st c ∗ ⌜sessWf P st⌝)

/-- The batch lock held by the client, in state `st`. (A1.4 of `auth-schema-srv`, 2026-11-17) In the
mode `c`: the client-facing `false` (every spec's `batchLocked γ P b st`), no claimed writes outside the
hook's window (`cwOk`); `true`, a claimed session's (writes through claimed parts, `rbPut … true`,
recorded in `st.cw`). -/
def batchLocked (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (c : Bool := false) : IProp GF :=
  iprop(∃ (t db : Loc), bF go!"batchTx" b ↦□ t ∗ batchLockedAt γ P b t db st c)

/-- A thin view's entries are the logical view's (review round 12, R12-2: a law, so a client need
not unfold `thinV`). -/
theorem thinV_sub (γ : BNames) (vd L : VData) :
    thinV (GF := GF) γ vd L ⊢ ⌜∀ nk v, vd.lookup nk = some v → L.lookup nk = some v⌝ := by
  iunfold thinV
  iintro ⟨%H, -⟩
  ipureintro; exact H

/-- A logical view's entry the thin view lacks is registered as deletable (R12-2). -/
theorem thinV_dl (γ : BNames) (vd L : VData) :
    thinV (GF := GF) γ vd L ⊢ □ ∀ nk, ⌜L.lookup nk ≠ none ∧ vd.lookup nk = none⌝ -∗ dlIs γ nk := by
  iunfold thinV
  iintro ⟨-, #H⟩
  iexact H

/-- **Thinness composes**: a view thin of one thin of `L` is thin of `L` (a deleting session's
commit: the new physical view thin of the old, the old thin of the logical). -/
theorem thinV_trans (γ : BNames) (a b c : VData) :
    thinV (GF := GF) γ a b ∗ thinV γ b c ⊢ thinV γ a c := by
  iunfold thinV
  iintro ⟨⟨%H1, #D1⟩, ⟨%H2, #D2⟩⟩
  isplitr
  · ipureintro; intro nk v h; exact H2 nk v (H1 nk v h)
  · iintro !> %nk %h
    cases hb : b.lookup nk with
    | none => iapply D2; ipureintro; exact ⟨h.1, hb⟩
    | some v => iapply D1; ipureintro; exact ⟨by simp [hb], h.2⟩

/-- **A put session keeps the physical view thin of the logical one**: the new physical view
`sData P st.S` is thin of `relog P L st` whenever the old physical view was thin of `L`. -/
theorem thinV_relog (γ : BNames) (P : BParams) (L : VData) (st : BSess) :
    thinV (GF := GF) γ (vData P (st.C, st.R)) L ⊢ thinV γ (sData P st.S) (relog P L st) := by
  iunfold thinV
  iintro ⟨-, #D⟩
  isplitr
  · ipureintro; intro nk v h; rw [relog_lookup, h]; rfl
  · iintro !> %nk %h
    obtain ⟨h1, h2⟩ := h
    rw [relog_lookup, h2] at h1
    by_cases hc : (vData P (st.C, st.R)).lookup nk = none
    · simp only [hc, ↓reduceIte] at h1
      iapply D
      ipureintro
      exact ⟨by simpa using h1, hc⟩
    · simp only [hc, ↓reduceIte] at h1; exact absurd rfl h1

/-- Today's exact quarter is an instance of the batch lock's logical quarter. -/
theorem batchViewQ_of_exact (γ : BNames) (P : BParams) (st : BSess)
    (hd : dlsW P st (vData P (st.C, st.R))) :
    ghostVar (GF := GF) γ.view (1 : Qp).half.half (vData P (st.C, st.R)) ⊢ batchViewQ γ P st := by
  unfold batchViewQ
  iintro H
  iexists vData P (st.C, st.R)
  isplitl
  · iapply viewQ_exact $$ H
  · ipureintro; exact hd

/-- **The clients' view is the logical one** (agreement of the shares of `γ.view`): the batch
lock's physical view is thin of what a client holds. -/
theorem batchViewQ_bView (γ : BNames) (P : BParams) (st : BSess) (q : Qp) (vd : VData) :
    batchViewQ (GF := GF) γ P st ∗ bView γ q vd ⊢
      batchViewQ γ P st ∗ bView γ q vd ∗ thinV γ (vData P (st.C, st.R)) vd := by
  unfold batchViewQ bView bViewC viewQ
  iintro ⟨⟨%L, ⟨Hq, #Ht⟩, %Hd⟩, ⟨%c, Hv, Hc, Hl⟩⟩
  icombine Hq Hv gives %Heq
  obtain ⟨-, rfl⟩ := Heq
  iframe Hc Hl Hv
  isplitl [Hq]
  · iexists _; iframe Hq; iframe #; ipureintro; exact Hd
  iframe #

/-- **The deleted entries agree with a client's view** (the logical view is the clients'). -/
theorem batchViewQ_bView_dl (γ : BNames) (P : BParams) (st : BSess) (q : Qp) (vd : VData) :
    batchViewQ (GF := GF) γ P st ∗ bView γ q vd ⊢
      batchViewQ γ P st ∗ bView γ q vd ∗ ⌜dlsW P st vd⌝ := by
  unfold batchViewQ bView bViewC viewQ
  iintro ⟨⟨%L, ⟨Hq, #Ht⟩, %Hd⟩, ⟨%c, Hv, Hc, Hl⟩⟩
  icombine Hq Hv gives %Heq
  obtain ⟨-, rfl⟩ := Heq
  iframe Hc Hl Hv
  isplitl [Hq]
  · iexists _; iframe Hq; iframe #; ipureintro; exact Hd
  ipureintro; exact Hd

/-- **The deleted safe-range entries are the clients' view's** (the user's decision, 2026-11-04,
probe M2): a key a session may put above every key of a client's view is not a deleted one. -/
theorem batchViewQ_dl (γ : BNames) (P : BParams) (st : BSess) (q : Qp) (vd : VData) :
    batchViewQ (GF := GF) γ P st ∗ bView γ q vd ⊢
      batchViewQ γ P st ∗ bView γ q vd ∗
        ⌜st.cnt.hw = false → ∀ nk, P.SB nk.1 = true → P.HB nk.1 = false → st.dl.lookup nk ≠ none →
          vd.lookup nk ≠ none⌝ := by
  unfold batchViewQ bView bViewC viewQ
  iintro ⟨⟨%L, ⟨Hq, #Ht⟩, %Hd⟩, ⟨%c, Hv, Hc, Hl⟩⟩
  icombine Hq Hv gives %Heq
  obtain ⟨-, rfl⟩ := Heq
  iframe Hc Hl Hv
  isplitl [Hq]
  · iexists _; iframe Hq; iframe #; ipureintro; exact Hd
  ipureintro
  intro hh nk h1 h2 hx
  exact ((Hd.2.1 (Hd.2.2 hh)).2 nk h1 h2 hx).2

/-- **What a client reads of the batch lock: the physical view is thin of the clients' view.** -/
theorem batchLocked_thin (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (q : Qp) (vd : VData) :
    batchLocked (GF := GF) γ P b st ∗ bView γ q vd ⊢
      batchLocked γ P b st ∗ bView γ q vd ∗ thinV γ (vData P (st.C, st.R)) vd := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, Hrest⟩, %Hwf⟩, Hc⟩
  ihave ⟨Hv, Hc, #Hth⟩ := batchViewQ_bView γ P st q vd $$ [$Hv $Hc]
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact Hwf
  iexact Hth

/-- **A no-change session is a deleting session with nothing deleted** (`viewSame`: the writer's
contents are the physical view, no puts to the non-hook buckets). -/
theorem viewSame_thin (γ : BNames) (P : BParams) (st : BSess) (h : viewSame P st) :
    ⊢ thinV (GF := GF) γ (sData P st.S) (vData P (st.C, st.R)) ∗
      ⌜∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []⌝ := by
  rw [← h.1]
  isplitl
  · iapply thinV_refl
  · ipureintro; exact h.2

/-- What a commit (`unsafeCommit`) needs besides the batch lock: at a stop, the rest of the open
token (the clients' half, which `run` got from `Close`, and the `run` goroutine's quarter); otherwise a payment for the hook's
leftovers it keeps in the write buffer: a write-back's token (`m = 0`: `Commit`), the `run`
goroutine's unpaid commit (`m = 1`: its half of `γ.used` at `u`, and a write-back since: `u + 1`
of them), or none right after a write-back (`m ≥ 2`: `c = 0`, `Unlock`; D22 receiver epochs, S8a,
2026-10-24: with the write-back's lower bound). The hooks see it (`hooksSpec`): every commit that
runs them is paid by something a fresh backend's creator holds (`hook_fresh_false`).
(#92 landing 2a) A stop with `m ≠ 0` is a **keep-open stop** (`defragNonBlocking`'s and `defragBlocking`'s
`unsafeCommit(true)`: the transactions committed and not begun again, the backend left open), paid with a write-back
token, as `Commit`. -/
def payIn (γ : BNames) (st : BSess) (stop : Bool) (m u : Nat) : IProp GF :=
  if stop then
    (if m = 0 then iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false) else wbTok γ)
  else if m = 0 then wbTok γ
  else if m = 1 then iprop(ghostVar γ.used (1 : Qp).half u ∗ monoNatLbOwn γ.wbc (u + 1))
  else iprop(⌜st.cnt.c = 0⌝ ∗ monoNatLbOwn γ.wbc 1)

/-- (2026-12-16, #94 pin428 G3, coordinator-E 7790513163) **The hooks' dynamic types**: a non-nil hooks value the
backend is given is etcd's `*storage.BackendHooks` or the backend's own `hooks` (`NewHooks`), the type pinned at the
value (a claim-more of every hooks contract below, `hooksSpec`, `hooksSpecH`, `hooksReq`, `hooksReqD` and their guarded
twins; a premise of `backend.New`'s `hooksOk`). Go (etcd `319645612`): the server's only hooks are
`serverstorage.NewBackendHooks(cfg.Logger, ci)` (`server/etcdserver/bootstrap.go:325`), whose one return is
`&BackendHooks{lg: lg, indexer: indexer}` (`server/storage/hooks.go:41-43`), kept as a `*BackendHooks`
(`bootstrap.go:205`, `server.go:268`) and passed to `OpenBackend` (`bootstrap.go:326`), `RecoverSnapshotBackend`
(`:557`) and `OpenSnapshotBackend` (`server.go:1098`, whose parameter is a `*BackendHooks`, `server/storage/backend.go:66`,
`:113`); they reach `backend.New` only through `newBackend`'s `bcfg.Hooks = hooks` (`server/storage/backend.go:61-62`, its
only callers `:78`, `:87`). `NewHooks(f)`'s one return is `hooks{onPreCommitUnsafe: f}`
(`server/storage/backend/hooks.go:34-36`). `BackendHooks.ty` is written out (`storage` is not imported here: it
imports the backend). -/
def hooksTyOk (ho : GoInterfaceOk) : Prop :=
  ho.ty = go.GoType.PointerType (go.GoType.Named go!"go.etcd.io/etcd/server/v3/storage.BackendHooks" []) ∨
  ho.ty = go_etcd_io.etcd.server.v3.storage.backend.hooks.ty

/-- A `Hooks` value: nil, or one whose `OnPreCommitUnsafe(tx)`, on the batch transaction `t`
held in a state `st` in the hook's window (`hookPre`: room for its operations), with the hooks'
resource `Pk`, makes a hook step (`hookStep`). (D22 receiver epochs, S8a, 2026-10-24) The hook
sees the commit's payment (`payIn`, given back): every commit that runs the hooks is paid by a
write-back token, the `run` goroutine's write-back, or the open token at a stop, so a hook can
rule out running on a backend whose creator still holds them all (`hook_fresh_false`).
(I-L step 5, ledger 2026-12-12, "the hook's certificate") The hook borrows the lock's view-indexed resource `Pr` at
the view (given back at the view it leaves, the same: `hookStep`) and returns a persistent certificate `□ Hk st'.S` of
the state it leaves, which the commit point gives the client's certificate law (`kbIcLaw … Hk`); a nil hook certifies
every state (`□ ∀ S, Hk S`). At the defaults (`Pr`, `Hk` trivial) the contract before step 5. -/
def hooksSpec (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (h : GoInterface)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop((⌜h = GoInterface.nil⌝ ∗ □ (∀ S : Data, Hk S)) ∨ ∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho ∧ hooksTyOk ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ batchLocked γ P b st ∗ Pk ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pk ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }})

/-- A `HookFunc` with the same contract (what `NewHooks` wraps). -/
def hookFnSpec (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (st : BSess) (stop : Bool) (m u : Nat),
    {{ batchLocked γ P b st ∗ Pk ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
      (App (Val #f) (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
    {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pk ∗ payIn γ st stop m u ∗
        ⌜hookStep P st st'⌝ }})

instance hooksSpec_persistent (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc)
    (h : GoInterface) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (hooksSpec γ P Pk b t h Pr Hk) := by
  unfold hooksSpec; infer_instance

instance hookFnSpec_persistent (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc)
    (f : GoFunc) : Persistent (hookFnSpec γ P Pk b t f) := by
  unfold hookFnSpec; infer_instance

/-- (D11 probe, WIP, 2026-12-11; F1 of `d4-hsc-4d`, E OK #92 7623537987) **The hooks' contract with the lock's
resource held**: the hook's post gives the hooks' resource in its held form `Pkh` and the give-back resource `Sv`
(`Sv -∗ Pkh -∗ Pk`, `isBackend`), so that the commit invariant's certificate law, stated at `Pkh`, applies only
between a commit's pre-commit save and its commit point, inside one lock session (Go: `unsafeCommit`,
batch_tx.go:381-400: `OnPreCommitUnsafe` then `batchTx.commit`; I-L per session, design REPORT-v2 §2). A nil hook
converts `Pk` itself. (I-L step 5) With the lock's `Pr` lent and the hook's certificate `□ Hk st'.S`, as
`hooksSpec`. -/
def hooksSpecH (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop((⌜h = GoInterface.nil⌝ ∗ □ (Pk -∗ Pkh ∗ Sv) ∗ □ (∀ S : Data, Hk S)) ∨
    ∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho ∧ hooksTyOk ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ batchLocked γ P b st ∗ Pk ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }})

instance hooksSpecH_persistent (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (hooksSpecH γ P Pk Pkh Sv b t h Pr Hk) := by
  unfold hooksSpecH; infer_instance

/-- (D11 probe) **Today's hooks contract is the held one at the trivial split** `Pkh := Pk`, `Sv := True`. -/
theorem hooksSpecH_of_hooksSpec (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (h : GoInterface)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) :
    hooksSpec (GF := GF) γ P Pk b t h Pr Hk ⊢ hooksSpecH γ P Pk Pk iprop(True) b t h Pr Hk := by
  iintro #Hs
  unfold hooksSpec hooksSpecH
  icases Hs with (⟨%Hn, #Hall⟩ | ⟨%ho, %Hho, #Hh⟩)
  · ileft
    isplitr
    · ipureintro; exact Hn
    isplitr
    · iintro !> HPk
      iframe HPk
    · iexact Hall
  · iright
    iexists ho
    isplitr
    · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> Hpre HΦ
    iapply Hh $$ %st %stop %m %u Hpre
    iintro !> ⟨%st', Hl, HPk, HPr, #HHk, Hpay, %Hst⟩
    iapply HΦ
    iexists st'
    iframe Hl HPk HPr HHk Hpay
    ipureintro; exact Hst

/-- **A committer's request served by the hooks** (D22 the stored-index window, 2026-10-23;
`notes/decisions.md`, "D22 the stored-index window carried out"): the hooks `h`' contract
(`hooksSpec`) with a frame the hook transforms: given the committer's `X` besides the hooks'
resource, `OnPreCommitUnsafe(t)` makes a hook step and gives back `Y`. For the server's hooks,
the apply thread's state traded for the stored index's window at the consistent index's save. -/
def hooksReq (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface)
    (X Y : IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho ∧ hooksTyOk ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ batchLocked γ P b st ∗ Pk ∗ X ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ Y ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }})

instance hooksReq_persistent (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc)
    (h : GoInterface) (X Y : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (hooksReq γ P Pk Pkh Sv b t h X Y Pr Hk) := by
  unfold hooksReq; infer_instance

/-- **A commit's request** `X ⇒ Y` (D22 the stored-index window, 2026-10-23): a plain wand (the
commit only passes `X` along), or a request the backend's hooks serve (`hooksReq`; a commit runs
its hook exactly once, `batchTxBuffered.unsafeCommit`). -/
def commitReq (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b : Loc) (X Y : IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  iprop(□ (X -∗ Y) ∨ ∃ (t : Loc) (h : GoInterface), bF go!"batchTx" b ↦□ t ∗
    bF go!"hooks" b ↦□ h ∗ hooksReq γ P Pk Pkh Sv b t h X Y Pr Hk)

instance commitReq_persistent (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b : Loc)
    (X Y : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (commitReq γ P Pk Pkh Sv b X Y Pr Hk) := by
  unfold commitReq; infer_instance

/-- No request. -/
theorem commitReq_true (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b : Loc)
    {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    ⊢ commitReq (GF := GF) γ P Pk Pkh Sv b iprop(True) iprop(True) Pr Hk := by
  unfold commitReq
  ileft
  iintro !> -
  itrivial

/-- (d6 (3b), 2026-12-07) **A committer's request served by the hooks, relational**: `hooksReq` whose post names the
data the hook leaves, the data the commit then commits (`batchTxBuffered.unsafeCommit`). -/
def hooksReqD (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface)
    (X : IProp GF) (Y : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho ∧ hooksTyOk ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ batchLocked γ P b st ∗ Pk ∗ X ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ Y st'.S ∗ Pr (rbData P st'.S) ∗
          □ Hk st'.S ∗ payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }})

instance hooksReqD_persistent (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc)
    (h : GoInterface) (X : IProp GF) (Y : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) : Persistent (hooksReqD γ P Pk Pkh Sv b t h X Y Pr Hk) := by
  unfold hooksReqD; infer_instance

/-- (d6 (3b), 2026-12-07) **A commit's relational request** `X ⇒ Y D` at the data `D` it commits: a plain wand at
every data, or the hooks'. -/
def commitReqD (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b : Loc) (X : IProp GF) (Y : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  iprop(□ (X -∗ ∀ D : Data, Y D) ∨ ∃ (t : Loc) (h : GoInterface), bF go!"batchTx" b ↦□ t ∗
    bF go!"hooks" b ↦□ h ∗ hooksReqD γ P Pk Pkh Sv b t h X Y Pr Hk)

instance commitReqD_persistent (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b : Loc)
    (X : IProp GF) (Y : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (commitReqD γ P Pk Pkh Sv b X Y Pr Hk) := by
  unfold commitReqD; infer_instance

/-- (d6 (3b)) **The hooks' request in its relational form**, its post at the hook's data by a ghost step `hY` under
the batch lock. -/
theorem hooksReqD_of_hooksReq (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface)
    (X Y0 : IProp GF) (Y : Data → IProp GF)
    (hY : ∀ st : BSess, batchLocked (GF := GF) γ P b st ∗ Pkh ∗ Y0 ⊢ |={⊤}=> batchLocked γ P b st ∗ Pkh ∗ Y st.S)
    {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    hooksReq (GF := GF) γ P Pk Pkh Sv b t h X Y0 Pr Hk ⊢ hooksReqD γ P Pk Pkh Sv b t h X Y Pr Hk := by
  unfold hooksReq hooksReqD
  iintro ⟨%ho, %Hho, #Hs⟩
  iexists ho
  isplitr
  · ipureintro; exact Hho
  iintro !> %st %stop %m %u !> %Φ Hpre HΦ
  iapply wp_fupd
  iapply Hs $$ %st %stop %m %u Hpre
  inext
  iintro ⟨%st', Hl, HPk, HSv, HY0, HPr, #HHk, Hpay, %Hstep⟩
  imod (hY st') $$ [$Hl $HPk $HY0] with ⟨Hl, HPk, HY⟩
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl HPk HSv HY HPr HHk Hpay
  ipureintro; exact Hstep

/-- (d6 (3b)) **A request is a relational one** at the constant post. -/
theorem commitReqD_of_commitReq (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b : Loc) (X Y : IProp GF)
    {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    commitReq (GF := GF) γ P Pk Pkh Sv b X Y Pr Hk ⊢ commitReqD γ P Pk Pkh Sv b X (fun _ => Y) Pr Hk := by
  unfold commitReq commitReqD
  iintro (#Hw | ⟨%t, %h, #Ht, #Hh, #Hr⟩)
  · ileft
    iintro !> HX %D
    iapply Hw $$ HX
  · iright
    iexists t, h
    iframe Ht Hh
    iapply hooksReqD_of_hooksReq γ P Pk Pkh Sv b t h X Y (fun _ => Y) (fun st => by
      iintro H; imodintro; iexact H) $$ Hr

/-- No request, relational. -/
theorem commitReqD_true (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b : Loc)
    {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    ⊢ commitReqD (GF := GF) γ P Pk Pkh Sv b iprop(True) (fun _ => iprop(True)) Pr Hk := by
  iapply commitReqD_of_commitReq
  iapply commitReq_true

/-- The backend's metrics fields (atomics). -/
def metricsInv (b : Loc) : IProp GF :=
  iprop(inv (bN.@"metrics") iprop(∃ (a c d e : w64), bF go!"size" b ↦ a ∗
    bF go!"sizeInUse" b ↦ c ∗ bF go!"commits" b ↦ d ∗ bF go!"openReadTxN" b ↦ e))

instance metricsInv_persistent (b : Loc) : Persistent (metricsInv (GF := GF) b) := by
  unfold metricsInv; infer_instance

/-! ## The commit point (backend-snapshot B1, 2026-11-20; `notes/backend-snapshot-plan.md`)

bbolt's `boltState` of the committed data is shared: the batch lock holds half (`ownDB`), the
commit invariant `cmtInv` the other half (`dbHalf`). A commit fires bbolt's update at its
linearization point by opening the invariant (both halves to the committed contents); a read
transaction under the batch lock reads its own half; `backend.Snapshot`, which holds no lock, reads
the invariant's. `Close` takes the invariant's half once the backend is stopped (`bStopped`, the
invariant's other case). -/

/-- The commit invariant's namespace. -/
abbrev cmtN : Namespace := bN.@"cmt"

/-! ### Snapshots' observations, registered (B2) -/

/-- **A snapshot's observation** (`backend.Snapshot.spec`'s `Q`): a fact of the safe-range view, the
hook's own keys, the tracked buckets and the compaction keys' values of the committed data. -/
abbrev ObsQ : Type :=
  VData → GMap (GoString × GoString) GoString → GMap GoString BktData → FkVals → Prop

/-- The observation `Q` of the data `D`. -/
def obsAt (P : BParams) (Q : ObsQ) (D : Data) : Prop :=
  Q (sData P D) (hkData P D) (rbData P D) (fkVals D)

/-- **A snapshot's observation, from `R`** (persistent; `backend.Snapshot.spec`'s premise): with the
batch lock's resources and its halves of the writer's contents, `R` gives `Q`. -/
def obsWand (γ : BNames) (P : BParams) (W Pk R : IProp GF) (Q : ObsQ) : IProp GF :=
  iprop(□ (∀ (vd : VData) (d : GMap (GoString × GoString) GoString) (r : GMap GoString BktData)
      (v : FkVals), ∀ X : VData,
      R -∗ W -∗ Pk -∗ viewAtD γ P vd X -∗ dlsOwn γ X -∗ hkOwn γ d -∗ rbOwn γ r -∗ fkdOwn γ v -∗
        ⌜Q vd d r v⌝))

instance obsWand_persistent (γ : BNames) (P : BParams) (W Pk R : IProp GF) (Q : ObsQ) :
    Persistent (obsWand (GF := GF) γ P W Pk R Q) := by
  unfold obsWand; infer_instance

/-- **The batch lock's inputs to an observation at the writer's contents `S`**: its client
resources and its halves at `S` (`InvStop.lean`'s `bStopView` without the readers' lower bound);
what a commit holds at its commit point, where `S` becomes the committed data. -/
def obsIn (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) : IProp GF :=
  iprop(W ∗ Pk ∗ (∃ X : VData, viewAtD γ P (sData P S) X ∗ dlsOwn γ X) ∗
    hkOwn γ (hkData P S) ∗ rbOwn γ (rbData P S) ∗ fkdOwn γ (fkVals S))

/-- An observation's wand applied to the inputs at `S`: `Q` of `S`, the inputs and `R` kept (the
conclusion is pure). -/
theorem obsWand_apply (γ : BNames) (P : BParams) (W Pk R : IProp GF) (Q : ObsQ) (S : Data) :
    obsIn (GF := GF) γ P W Pk S ∗ R ∗ obsWand γ P W Pk R Q ⊢
      (obsIn γ P W Pk S ∗ R ∗ obsWand γ P W Pk R Q) ∗ ⌜obsAt P Q S⌝ := by
  refine (and_intro .rfl ?_).trans persistent_and_sep_mp
  unfold obsIn obsWand obsAt
  iintro ⟨⟨HW, HPk, ⟨%X, Hva, Hdl⟩, Hhk, Hrb, Hfk⟩, HR, #Hw⟩
  iapply Hw $$ HR HW HPk Hva Hdl Hhk Hrb Hfk

/-- The same from any frame `F` that gives the inputs (`hF`, an entailment: the frame is kept
whole, the conclusion being pure), with `R` and the wand under a later (a registration's, in the
commit invariant): `Q` of `S` after an `◇`. -/
theorem obsWand_apply_later (γ : BNames) (P : BParams) (W Pk R : IProp GF) (Q : ObsQ) (S : Data)
    (F : IProp GF) (hF : F ⊢ |==> obsIn γ P W Pk S) :
    F ∗ ▷ R ∗ ▷ obsWand γ P W Pk R Q ⊢ ◇ ((F ∗ ▷ R ∗ ▷ obsWand γ P W Pk R Q) ∗ ⌜obsAt P Q S⌝) := by
  have h0 : obsIn (GF := GF) γ P W Pk S ∗ ▷ R ∗ ▷ obsWand γ P W Pk R Q ⊢ ▷ ⌜obsAt P Q S⌝ := by
    iintro ⟨Hi, HR, Hw⟩
    inext
    ihave Hp := obsWand_apply γ P W Pk R Q S $$ [$Hi $HR $Hw]
    icases Hp with ⟨-, %Hp⟩
    ipureintro; exact Hp
  have h1 := h0.trans (Timeless.timeless (P := iprop(⌜obsAt P Q S⌝)))
  -- the inputs may be had only after a ghost update (a hypothetical one: its effects are dropped,
  -- the conclusion being pure)
  have h : F ∗ ▷ R ∗ ▷ obsWand γ P W Pk R Q ⊢ ◇ ⌜obsAt P Q S⌝ := by
    iintro ⟨Hi, HR, Hw⟩
    ihave Hi := hF $$ Hi
    imod Hi
    iapply h1
    iframe Hi HR Hw
  refine (and_intro except0_intro h).trans ?_
  refine except0_and.2.trans (except0_mono persistent_and_sep_mp)

/-- **The registry's names** (persistent): the free name `γ.txb` (unused since stage S1) holds, read-only,
the registry map's `gm` and the commit counter's `gc`, and (G1 (β), 2026-11-28) the name of the backend's
mode tag (`bModeTag`). -/
def cmtNames (γ : BNames) (gm gc : GName) : IProp GF :=
  iprop(∃ gt : GName, dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName))

instance cmtNames_persistent (γ : BNames) (gm gc : GName) :
    Persistent (cmtNames (GF := GF) γ gm gc) := by
  unfold cmtNames; infer_instance

/-- The namespace of the opener's quarter of a crash-mode backend's current file, parked (`inoPark`). -/
abbrev inoMN : Namespace := bN.@"inom"

omit package_sem in
/-- Two shares of the current file agree, kept. -/
theorem inoCur_agree' (γv : VDB) (q1 q2 : Qp) (a b : Fs.Ino) :
    inoCur (GF := GF) γv q1 a ∗ inoCur γv q2 b ⊢ inoCur γv q1 a ∗ inoCur γv q2 b ∗ ⌜a = b⌝ := by
  unfold inoCur
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  iframe H1 H2
  ipureintro; exact H.2

omit package_sem in
/-- A share of the current file as two halves of it. -/
theorem inoCur_split_half (γv : VDB) (q : Qp) (i : Fs.Ino) :
    inoCur (GF := GF) γv q i ⊣⊢ inoCur γv q.half i ∗ inoCur γv q.half i := by
  unfold inoCur; exact ghostVar_split_half _ _ _

/-! ### The opener's takeable quarter (#92 landing 2b-2; `notes/defrag-proof/plan.md`, "Landing 2b-2")

The opener's quarter of a crash-mode backend's current file (`inoCur γv ¼`, Amendment 3 (d)) is parked at the opened
file `i0` against an exchange token `gq` that the opener allocates and keeps (as it does `γt`, K-10): `inoPark`.
The opener's share is `inoHold`: the token (the quarter still parked, so the current file is `i0`) or the quarter
itself. The holder agrees any other share of the current file (`inoHold_agree`; with the token alone,
`inoPark_agree`); the swap exchanges the token for the quarter (`inoHold_swap`). -/

/-- **The opener's quarter of the current file, parked at the opened file `i0` against the token `gq`**
(persistent): the quarter, or, once the token's holder took it, the token. -/
def inoPark (γv : VDB) (i0 : Fs.Ino) (gq : GName) : IProp GF :=
  iprop(inv inoMN iprop(inoCur γv (1 : Qp).half.half i0 ∨ token gq))

instance inoPark_persistent (γv : VDB) (i0 : Fs.Ino) (gq : GName) :
    Persistent (inoPark (GF := GF) γv i0 gq) := by
  unfold inoPark; infer_instance

/-- **The opener's share of the current file, at `i`**: the parked quarter's invariant, and the token (the quarter
still parked, so `i` is the opened file `i0`) or the quarter itself. -/
def inoHold (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) : IProp GF :=
  iprop(inoPark γv i0 gq ∗ ((token gq ∗ ⌜i = i0⌝) ∨ inoCur γv (1 : Qp).half.half i))

omit package_sem in
/-- **Parking**: `New`, after `vdb_alloc`, parks the opener's quarter at the opened file, against the token name the
opener chose (the opener keeps the token). -/
theorem inoPark_alloc (γv : VDB) (i0 : Fs.Ino) (gq : GName) (E : CoPset) :
    inoCur (GF := GF) γv (1 : Qp).half.half i0 ⊢ |={E}=> inoPark γv i0 gq := by
  unfold inoPark
  iintro H
  imod (inv_alloc inoMN E iprop(inoCur γv (1 : Qp).half.half i0 ∨ token gq)) $$ [H] with #Hinv
  · inext; ileft; iexact H
  imodintro
  iexact Hinv

omit package_sem in
/-- The opener's share at the opened file, from the parked quarter and the token. -/
theorem inoHold_init (γv : VDB) (i0 : Fs.Ino) (gq : GName) :
    inoPark (GF := GF) γv i0 gq ∗ token gq ⊢ inoHold γv i0 gq i0 := by
  unfold inoHold
  iintro ⟨#Hp, Ht⟩
  iframe Hp
  ileft
  iframe Ht
  ipureintro; rfl

omit package_sem in
/-- The opener's share from a quarter of the current file (after a take, or the swap). -/
theorem inoHold_of_cur (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) :
    inoPark (GF := GF) γv i0 gq ∗ inoCur γv (1 : Qp).half.half i ⊢ inoHold γv i0 gq i := by
  unfold inoHold
  iintro ⟨#Hp, Hi⟩
  iframe Hp
  iright
  iexact Hi

omit package_sem in
/-- **The token agrees** (the record's crash law before `New` returns: the opener holds only the token): with the
token, the parked quarter is still in the invariant, so any share of the current file is at `i0`. -/
theorem inoPark_agree (γv : VDB) (i0 : Fs.Ino) (gq : GName) (q : Qp) (i : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoPark (GF := GF) γv i0 gq ∗ token gq ∗ inoCur γv q i ⊢ |={E}=> token gq ∗ inoCur γv q i ∗ ⌜i = i0⌝ := by
  unfold inoPark
  iintro ⟨#Hinv, Ht, Hi⟩
  iinv Hinv with Hb Hclose
  icases Hb with >(Hb | Ht')
  · icases inoCur_agree' γv _ _ i i0 $$ [$Hi $Hb] with ⟨Hi, Hb, %h⟩
    imod Hclose $$ [Hb] with -
    · inext; ileft; iexact Hb
    imodintro
    iframe Ht Hi
    ipureintro; exact h
  · iexfalso
    iapply token_exclusive gq $$ Ht Ht'

omit package_sem in
/-- **The holder agrees**: any other share of the current file is at the holder's file. -/
theorem inoHold_agree (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) (q : Qp) (j : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoHold (GF := GF) γv i0 gq i ∗ inoCur γv q j ⊢ |={E}=> inoHold γv i0 gq i ∗ inoCur γv q j ∗ ⌜j = i⌝ := by
  unfold inoHold
  iintro ⟨⟨#Hp, Hh⟩, Hj⟩
  icases Hh with (⟨Ht, %hi⟩ | Hi)
  · subst hi
    imod inoPark_agree γv i gq q j E hE $$ [$Hp $Ht $Hj] with ⟨Ht, Hj, %h⟩
    imodintro
    iframe Hp Hj
    isplitl [Ht]
    · ileft; iframe Ht; ipureintro; rfl
    · ipureintro; exact h
  · icases inoCur_agree' γv _ _ i j $$ [$Hi $Hj] with ⟨Hi, Hj, %h⟩
    imodintro
    iframe Hp Hj
    isplitl [Hi]
    · iright; iexact Hi
    · ipureintro; exact h.symm

omit package_sem in
/-- **The take**: the holder's quarter, out of the parked invariant if it is still there (the token goes in its
place). `inoHold_of_cur` gives the share back, at whatever file the quarter is then. -/
theorem inoHold_take (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoHold (GF := GF) γv i0 gq i ⊢ |={E}=> inoPark γv i0 gq ∗ inoCur γv (1 : Qp).half.half i := by
  unfold inoHold
  iintro ⟨#Hp, Hh⟩
  icases Hh with (⟨Ht, %hi⟩ | Hi)
  · subst hi
    iunfold inoPark at Hp
    iinv Hp with Hb Hclose
    icases Hb with >(Hb | Ht')
    · imod Hclose $$ [Ht] with -
      · inext; iright; iexact Ht
      imodintro
      iframe Hb
      iunfold inoPark
      iexact Hp
    · iexfalso
      iapply token_exclusive gq $$ Ht Ht'
  · imodintro
    iframe Hp Hi

omit package_sem in
/-- **The swap's exchange** (Amendment 3 (b), (c): `finishDefrag`'s crash path at the rename's commit point, holding
the batch lock (`dbRestF`'s quarter), `b.mu`'s writer side and the commit invariant (its crash case's quarter), code's
`bPathQ` quarter, and the opener's share lent through the caller's hook): the four quarters agree (the old file is
the holder's `i`), the current file moves to the renamed file `i1`, and each piece goes back at `i1`, the holder's
share included. Any other share of `inoCur` is one of these four, so agreement holds for every holder after the
swap as before. -/
theorem inoHold_swap (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i a b c i1 : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoHold (GF := GF) γv i0 gq i ∗ inoCur γv (1 : Qp).half.half a ∗ inoCur γv (1 : Qp).half.half b ∗
        inoCur γv (1 : Qp).half.half c ⊢
      |={E}=> ⌜a = i ∧ b = i ∧ c = i⌝ ∗ inoHold γv i0 gq i1 ∗ inoCur γv (1 : Qp).half.half i1 ∗
        inoCur γv (1 : Qp).half.half i1 ∗ inoCur γv (1 : Qp).half.half i1 := by
  iintro ⟨Hh, Ha, Hb, Hc⟩
  imod inoHold_take γv i0 gq i E hE $$ Hh with ⟨#Hp, Hi⟩
  icases inoCur_agree' γv _ _ i a $$ [$Hi $Ha] with ⟨Hi, Ha, %ha⟩
  icases inoCur_agree' γv _ _ i b $$ [$Hi $Hb] with ⟨Hi, Hb, %hb⟩
  icases inoCur_agree' γv _ _ i c $$ [$Hi $Hc] with ⟨Hi, Hc, %hc⟩
  subst ha hb hc
  unfold inoCur
  ihave H1 := (ghostVar_split_half γv.ino (1 : Qp).half i).2 $$ [Hi Ha]
  · iframe Hi Ha
  ihave H2 := (ghostVar_split_half γv.ino (1 : Qp).half i).2 $$ [Hb Hc]
  · iframe Hb Hc
  imod ghostVar_update_halves (GF := GF) i1 γv.ino i i $$ H1 H2 with ⟨H1, H2⟩
  icases (ghostVar_split_half γv.ino (1 : Qp).half i1).1 $$ H1 with ⟨Hi, Ha⟩
  icases (ghostVar_split_half γv.ino (1 : Qp).half i1).1 $$ H2 with ⟨Hb, Hc⟩
  ihave Hh := inoHold_of_cur γv i0 gq i1 $$ [Hp Hi]
  · iframe Hp; unfold inoCur; iexact Hi
  imodintro
  iframe Hh Ha Hb Hc
  ipureintro; exact ⟨rfl, rfl, rfl⟩

/-- (K-15, 2026-12-03) **The name `gic` of the crash mode's saved certificate predicate** (persistent): the third
component of the tag's value (`bModeTag`); in crash mode `cmtInvKc` holds it beside `savedPredOwn gic DFrac.discard IC`,
so that two holders of the backend's certificate predicate agree (`bModeGic_agree`). -/
def bModeGic (γ : BNames) (gic : GName) : IProp GF :=
  iprop(∃ (gm gc gt : GName) (t : Option Fs.Ino) (gk gout : GName),
    dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName) ∗
    dghostVar gt DFrac.discard ((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName))

instance bModeGic_persistent (γ : BNames) (gic : GName) : Persistent (bModeGic (GF := GF) γ gic) := by
  unfold bModeGic; infer_instance

/-- Two names of one backend's certificate predicate agree. -/
theorem bModeGic_agree (γ : BNames) (gic gic' : GName) :
    bModeGic (GF := GF) γ gic ∗ bModeGic γ gic' ⊢ ⌜gic = gic'⌝ := by
  unfold bModeGic
  iintro ⟨⟨%gm, %gc, %gt, %t, %gk, %gout, #Hn, #Ht⟩, ⟨%gm', %gc', %gt', %t', %gk', %gout', #Hn', #Ht'⟩⟩
  icombine Hn Hn' gives %Hag
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨-, rfl, rfl, rfl⟩ := Hag
  icombine Ht Ht' gives %Hag'
  simp only [Prod.mk.injEq] at Hag'
  ipureintro; exact Hag'.2.2.2.1

/-- Two holders of the backend's certificate predicate (at the one name, `bModeGic_agree`) agree on it, a later
off. -/
theorem bModeGic_savedPred_agree (γ : BNames) (gic gic' : GName) (IC IC' : Data × Data → IProp GF)
    (S : Data × Data) :
    bModeGic (GF := GF) γ gic ∗ savedPredOwn gic DFrac.discard IC ∗
      bModeGic γ gic' ∗ savedPredOwn gic' DFrac.discard IC' ⊢ ▷ (IC S ≡ IC' S) := by
  iintro ⟨#Hg, #Hs, #Hg', #Hs'⟩
  ihave %He := bModeGic_agree γ gic gic' $$ [$Hg $Hg']
  subst He
  iapply saved_pred_agree gic DFrac.discard DFrac.discard IC IC' S $$ Hs Hs'

/-- (d6 (3b), 2026-12-07) **The name `gout` of the crash mode's saved sync output** (persistent): the fourth component
of the tag's value (`bModeTag`); in crash mode `cmtInvKc` holds it beside `savedPredOwn gout DFrac.discard Out`, so that
a holder of a commit's output (`bSynced`) and the opener agree on it (`bModeGout_savedPred_agree`). -/
def bModeGout (γ : BNames) (gout : GName) : IProp GF :=
  iprop(∃ (gm gc gt : GName) (t : Option Fs.Ino) (gk gic : GName),
    dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName) ∗
    dghostVar gt DFrac.discard ((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName))

instance bModeGout_persistent (γ : BNames) (gout : GName) : Persistent (bModeGout (GF := GF) γ gout) := by
  unfold bModeGout; infer_instance

/-- Two names of one backend's sync output agree. -/
theorem bModeGout_agree (γ : BNames) (gout gout' : GName) :
    bModeGout (GF := GF) γ gout ∗ bModeGout γ gout' ⊢ ⌜gout = gout'⌝ := by
  unfold bModeGout
  iintro ⟨⟨%gm, %gc, %gt, %t, %gk, %gic, #Hn, #Ht⟩, ⟨%gm', %gc', %gt', %t', %gk', %gic', #Hn', #Ht'⟩⟩
  icombine Hn Hn' gives %Hag
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨-, rfl, rfl, rfl⟩ := Hag
  icombine Ht Ht' gives %Hag'
  simp only [Prod.mk.injEq] at Hag'
  ipureintro; exact Hag'.2.2.2.2

/-- Two holders of the backend's sync output (at the one name, `bModeGout_agree`) agree on it, a later off. -/
theorem bModeGout_savedPred_agree (γ : BNames) (gout gout' : GName) (Out Out' : Data → IProp GF) (D : Data) :
    bModeGout (GF := GF) γ gout ∗ savedPredOwn gout DFrac.discard Out ∗
      bModeGout γ gout' ∗ savedPredOwn gout' DFrac.discard Out' ⊢ ▷ (Out D ≡ Out' D) := by
  iintro ⟨#Hg, #Hs, #Hg', #Hs'⟩
  ihave %He := bModeGout_agree γ gout gout' $$ [$Hg $Hg']
  subst He
  iapply saved_pred_agree gout DFrac.discard DFrac.discard Out Out' D $$ Hs Hs'

/-- (T1, B4-R R4 point 3, 2026-12-05) **The crash record's token at the fraction `dq`, with the value `b`** (the name
`gk` in the tag's value): an `Option Data` `dghostVar`, `none` while the record is the backend's, `some C`
(discarded) once the crash-mode `Close` handed the record to bbolt at the data `C` (`recClosedAt`). (B1, H7-D10e
2026-12-09, ledger "T+B1": was a `Bool`, `true` at `Close`; the closed data recorded, so that a taker of the
closed file knows it is the data `Close` reported, `cmtKc_takeAt`.) -/
def recTokD (γ : BNames) (dq : DFrac) (b : Option Data) : IProp GF :=
  iprop(∃ (gm gc gt : GName) (t : Option Fs.Ino) (gk gic gout : GName),
    dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName) ∗
    dghostVar gt DFrac.discard ((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName) ∗ dghostVar gk dq b)

instance recTokD_timeless (γ : BNames) (dq : DFrac) (b : Option Data) : Timeless (recTokD (GF := GF) γ dq b) := by
  unfold recTokD; infer_instance

/-- (G1 (β); T1, 2026-12-05: half of a `Bool` token) **The crash record's token** (the stop's half): in crash mode the
commit invariant holds the whole token while the backend runs (`recTokF`), the stopping commit keeps one half beside
the record and hands out the other (`stopOutM`), and `Close`, holding it, joins the two at its commit and discards
them at `true` (`recClosed`). -/
def recTok (γ : BNames) : IProp GF := recTokD γ (DFrac.own (1 : Qp).half) none

instance recTok_timeless (γ : BNames) : Timeless (recTok (GF := GF) γ) := by
  unfold recTok; infer_instance

/-- (T1) **The crash record's whole token** (the running backend's commit invariant). -/
def recTokF (γ : BNames) : IProp GF := recTokD γ (DFrac.own 1) none

instance recTokF_timeless (γ : BNames) : Timeless (recTokF (GF := GF) γ) := by
  unfold recTokF; infer_instance

/-- (B1, H7-D10e 2026-12-09) **The crash-mode `Close` committed at the data `C`** (persistent): the record's token
discarded at `some C`, at `Close`'s commit point, where the record (at `C`) went to bbolt and the durable file it
left (holding `C`) joined the commit invariant's stopped side (`cmtBodyK`). -/
def recClosedAt (γ : BNames) (C : Data) : IProp GF := recTokD γ DFrac.discard (some C)

instance recClosedAt_timeless (γ : BNames) (C : Data) : Timeless (recClosedAt (GF := GF) γ C) := by
  unfold recClosedAt; infer_instance

instance recClosedAt_persistent (γ : BNames) (C : Data) : Persistent (recClosedAt (GF := GF) γ C) := by
  unfold recClosedAt recTokD; infer_instance

/-- (T1, 2026-12-05) **The crash-mode `Close` committed** (persistent), at some data (`recClosedAt`). With it a taker
refutes the running and the stopped-unclosed sides (`cmtKc_take`). -/
def recClosed (γ : BNames) : IProp GF := iprop(∃ C : Data, recClosedAt γ C)

instance recClosed_timeless (γ : BNames) : Timeless (recClosed (GF := GF) γ) := by
  unfold recClosed; infer_instance

instance recClosed_persistent (γ : BNames) : Persistent (recClosed (GF := GF) γ) := by
  unfold recClosed; infer_instance

theorem recClosed_of_at (γ : BNames) (C : Data) : recClosedAt (GF := GF) γ C ⊢ recClosed γ := by
  unfold recClosed
  iintro H
  iexists C
  iexact H

/-- Two shares of the token agree, their fractions compose. -/
theorem recTokD_valid (γ : BNames) (dq dq' : DFrac) (b b' : Option Data) :
    recTokD (GF := GF) γ dq b ∗ recTokD γ dq' b' ⊢ ⌜✓ (dq • dq') ∧ b = b'⌝ := by
  unfold recTokD
  iintro ⟨⟨%gm, %gc, %gt, %t, %gk, %gic, %gout, #Hn, #Ht, Hk⟩, ⟨%gm', %gc', %gt', %t', %gk', %gic', %gout', #Hn', #Ht', Hk'⟩⟩
  icombine Hn Hn' gives %Hag
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨-, rfl, rfl, rfl⟩ := Hag
  icombine Ht Ht' gives %Hag'
  simp only [Prod.mk.injEq] at Hag'
  obtain ⟨-, -, rfl, -, -⟩ := Hag'
  iapply dghostVar_valid_2 gk b dq b' dq' $$ Hk Hk'

/-- The stop's half and the whole token exclude each other. -/
theorem recTok_recTokF (γ : BNames) : recTok (GF := GF) γ ∗ recTokF γ ⊢ False := by
  unfold recTok recTokF
  iintro ⟨H1, H2⟩
  ihave %Hv := recTokD_valid γ (DFrac.own 1) (DFrac.own (1 : Qp).half) (none : Option Data) (none : Option Data) $$ [$H2 $H1]
  exfalso
  exact absurd Hv.1 (dfrac_own_one_op_invalid _)

/-- The stop's half and the closed witness exclude each other. -/
theorem recTok_recClosed (γ : BNames) : recTok (GF := GF) γ ∗ recClosed γ ⊢ False := by
  unfold recTok recClosed recClosedAt
  iintro ⟨H1, %C, H2⟩
  ihave %Hv := recTokD_valid γ (DFrac.own (1 : Qp).half) DFrac.discard (none : Option Data) (some C) $$ [$H1 $H2]
  exfalso
  exact absurd Hv.2 (by simp)

/-- The whole token and the closed witness exclude each other. -/
theorem recTokF_recClosed (γ : BNames) : recTokF (GF := GF) γ ∗ recClosed γ ⊢ False := by
  unfold recTokF recClosed recClosedAt
  iintro ⟨H1, %C, H2⟩
  ihave %Hv := recTokD_valid γ (DFrac.own 1) DFrac.discard (none : Option Data) (some C) $$ [$H1 $H2]
  exfalso
  exact absurd Hv.2 (by simp)

/-- (B1) Two closed witnesses agree on the data. -/
theorem recClosedAt_agree (γ : BNames) (C C' : Data) : recClosedAt (GF := GF) γ C ∗ recClosedAt γ C' ⊢ ⌜C = C'⌝ := by
  unfold recClosedAt
  iintro H
  ihave %Hv := recTokD_valid γ DFrac.discard DFrac.discard (some C) (some C') $$ H
  ipureintro
  exact Option.some.inj Hv.2

/-- The whole token is the stop's two halves. -/
theorem recTokF_halves (γ : BNames) : recTokF (GF := GF) γ ⊢ recTok γ ∗ recTok γ := by
  unfold recTokF recTok recTokD
  iintro ⟨%gm, %gc, %gt, %t, %gk, %gic, %gout, #Hn, #Ht, Hk⟩
  have h := dghostVar_split (GF := GF) gk (none : Option Data) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at h
  icases h $$ Hk with ⟨Hk1, Hk2⟩
  isplitl [Hk1]
  · iexists gm, gc, gt, t, gk, gic, gout
    iframe Hn Ht Hk1
  · iexists gm, gc, gt, t, gk, gic, gout
    iframe Hn Ht Hk2

/-- (T1; B1, 2026-12-09) **`Close`'s commit at the data `C`**: the stop's two halves, set to `some C` and discarded,
give the closed witness at `C`. -/
theorem recTok_closeAt (γ : BNames) (C : Data) : recTok (GF := GF) γ ∗ recTok γ ⊢ |==> recClosedAt γ C := by
  unfold recTok recClosedAt recTokD
  iintro ⟨⟨%gm, %gc, %gt, %t, %gk, %gic, %gout, #Hn, #Ht, Hk⟩, ⟨%gm', %gc', %gt', %t', %gk', %gic', %gout', #Hn', #Ht', Hk'⟩⟩
  icombine Hn Hn' gives %Hag
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨-, rfl, rfl, rfl⟩ := Hag
  icombine Ht Ht' gives %Hag'
  simp only [Prod.mk.injEq] at Hag'
  obtain ⟨-, -, rfl, -, -⟩ := Hag'
  imod dghostVar_update_halves (some C) gk (none : Option Data) none $$ Hk Hk' with ⟨Hk, -⟩
  imod dghostVar_persist gk (1 : Qp).half (some C) $$ Hk with #Hk
  imodintro
  iexists gm, gc, gt, t, gk, gic, gout
  iframe Hn Ht Hk

/-- **A registration's entry** at the commit count `c` and the committed data `Dc`, of the
registration `e = (γR, γΨ, n)` (the saved `R`, the saved observation, the count it was made at): the
other halves of the saved `R` and observation, `R` itself, the wand, and, once a commit point came after
it, the observation of the committed data. -/
def regEntry (γ : BNames) (P : BParams) (W Pk : IProp GF) (c : Nat) (Dc : Data)
    (e : GName × GName × Nat) : IProp GF :=
  iprop(∃ (R : IProp GF) (Q : ObsQ), savedPropOwn e.1 (DFrac.own (1 : Qp).half) R ∗
    savedPredOwn e.2.1 (DFrac.own (1 : Qp).half) (fun D : Data => iprop(⌜obsAt P Q D⌝)) ∗
    R ∗ obsWand γ P W Pk R Q ∗ ⌜e.2.2 < c → obsAt P Q Dc⌝)

/-- **The registered observations at the committed data `Dc`**: the count of commit points `c`, the
registrations `M`, each one's entry. -/
def cmtRegs (γ : BNames) (P : BParams) (W Pk : IProp GF) (Dc : Data) : IProp GF :=
  iprop(∃ (gm gc : GName) (c : Nat) (M : GMap Nat (GName × GName × Nat)), cmtNames γ gm gc ∗
    monoNatAuthOwn gc 1 c ∗ ghostMapAuth gm 1 M ∗ [∗map] _i ↦ e ∈ M, regEntry γ P W Pk c Dc e)

/-- (#92 landing 2a) **A commit keeps the mark's facts**: with no safe-range delete since the last commit (the
session's safe-range deleted entries all absent from the committed data), the writer's contents keep the committed
safe-range entries and only add keys above them (`sbKeep`). -/
theorem markFacts_of_sbKeep {P : BParams} {st : BSess} (hP : P.Wf) (h : sbKeep P st)
    (hX : ∀ n k, (dlR P st.dl).lookup (n, k) ≠ none → (bktOf st.C n).lookup k = none) :
    markFacts P.SB st.C st.S := by
  intro n hsb
  obtain ⟨h1, h2, h3⟩ := h n hsb
  refine ⟨fun kk v hv => ?_, fun kk v hv hn k hk => ?_, h3⟩
  · rcases h1 kk v hv with h | h
    · exact h
    · exfalso
      have hd : (dlR P st.dl).lookup (n, kk) ≠ none := by
        rw [dlR_lookup]
        simp only [hsb, hP.2.2.2.2 n hsb, and_self, ↓reduceIte]
        exact h
      have := hX n kk hd
      change (bktOf st.C n).lookup kk = some v at hv
      rw [this] at hv; cases hv
  · cases hc : (bktOf st.C n).lookup k with
    | none => exact absurd hc hk
    | some vc => exact h2 kk v hv hn k vc hc

/-- (#92 landing 2a) **The mark's facts across a commit** from the committed data `st.C` to the writer's contents
`st.S`, the delete variable `some (dlR P st.dl)` at the last commit (`o = some X` with the batch lock's
`dlR P st.dl = X`): the new commit invariant's facts, the delete variable set to `some (dlR P st.dl)` again. -/
theorem dmarkFacts_commit {P : BParams} {st : BSess} (hP : P.Wf) (hk : sbKeep P st)
    (hS : ∀ n k, (dlR P st.dl).lookup (n, k) ≠ none → (bktOf st.S n).lookup k = none)
    {m : Option Data} {o : Option (GMap (GoString × GoString) GoString)}
    (hmo : m ≠ none → o ≠ none)
    (hX : ∀ X, o = some X → ∀ n k, X.lookup (n, k) ≠ none → (bktOf st.C n).lookup k = none)
    (hm : ∀ D0, m = some D0 → markFacts P.SB D0 st.C)
    (hb : ∀ X, o = some X → dlR P st.dl = X) :
    (m ≠ none → some (dlR P st.dl) ≠ none) ∧
    (∀ X, some (dlR P st.dl) = some X → ∀ n k, X.lookup (n, k) ≠ none → (bktOf st.S n).lookup k = none) ∧
    (∀ D0, m = some D0 → markFacts P.SB D0 st.S) := by
  refine ⟨fun _ h => (by cases h), fun X hX' n k hnk => ?_, fun D0 hD0 => ?_⟩
  · cases hX'; exact hS n k hnk
  · have ho : o ≠ none := hmo (by rw [hD0]; simp)
    obtain ⟨X, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    have hXd := hb X rfl
    refine markFacts_trans (hm D0 hD0) (markFacts_of_sbKeep hP hk ?_)
    intro n k hnk
    rw [hXd] at hnk
    exact hX X rfl n k hnk

/-- (#92 landing 2a) **The deleted entries `X` are absent from the data `D`** (on their buckets). -/
def dlAbsent (X : GMap (GoString × GoString) GoString) (D : Data) : Prop :=
  ∀ n k, X.lookup (n, k) ≠ none → (bktOf D n).lookup k = none

/-- (#92 landing 2a) **The mark's facts at the committed data `Dc`**, of the mark `m` and the delete variable `o`: a
set mark has `o` set; the deleted entries `o` records are absent from `Dc` (the last commit committed them); and a
mark set at the bulk read's data `D0` keeps its facts at `Dc` (`markFacts`). -/
def dmFacts (P : BParams) (m : Option Data) (o : Option (GMap (GoString × GoString) GoString)) (Dc : Data) : Prop :=
  (m ≠ none → o ≠ none) ∧ (∀ X, o = some X → dlAbsent X Dc) ∧ (∀ D0, m = some D0 → markFacts P.SB D0 Dc)

/-- (#92 landing 2a) **A commit's step of the mark's facts**: the commit from `D` to `S` with the session's safe-range
deleted entries `X'` (`dlR P st.dl`): they are absent from `S`, and, if absent from `D` (no safe-range delete since
the last commit), `S` keeps `D`'s safe-range entries and adds keys above them (`markFacts`). From the session's
`sbKeep` and `dlsS` (`mkStep_of_sess`). -/
def mkStep (P : BParams) (D S : Data) (X' : GMap (GoString × GoString) GoString) : Prop :=
  dlAbsent X' S ∧ (dlAbsent X' D → markFacts P.SB D S)

/-- The mark's facts across a commit: the delete variable set to `some X'`, the batch lock's `o` agreeing with it
when set. -/
theorem dmFacts_commit {P : BParams} {m : Option Data} {o : Option (GMap (GoString × GoString) GoString)}
    {D S : Data} {X' : GMap (GoString × GoString) GoString} (h : dmFacts P m o D) (hs : mkStep P D S X')
    (hb : ∀ X, o = some X → X = X') : dmFacts P m (some X') S := by
  obtain ⟨hmo, hX, hm⟩ := h
  refine ⟨fun _ h => (by cases h), fun X hX' => ?_, fun D0 hD0 => ?_⟩
  · cases hX'; exact hs.1
  · have ho : o ≠ none := hmo (by rw [hD0]; simp)
    obtain ⟨X, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    have := hb X rfl
    subst this
    exact markFacts_trans (hm D0 hD0) (hs.2 (hX X rfl))

/-- The mark's facts at unchanged data with the delete variable set to `some X'`, `X'` absent from it. -/
theorem dmFacts_same {P : BParams} {m : Option Data} {o : Option (GMap (GoString × GoString) GoString)}
    {D : Data} {X' : GMap (GoString × GoString) GoString} (h : dmFacts P m o D) (hs : dlAbsent X' D) :
    dmFacts P m (some X') D :=
  ⟨fun _ h => (by cases h), fun X hX => by cases hX; exact hs, h.2.2⟩

/-- The session's deleted entries are absent from the writer's contents (`dlsS`). -/
theorem dlAbsent_of_dlsS {P : BParams} {st : BSess} (h : dlsS P st) : dlAbsent (dlR P st.dl) st.S := by
  intro n k hnk
  rw [dlR_lookup] at hnk
  split at hnk
  · rename_i hc
    have h' := h (n, k) hc.1 hc.2 hnk
    rw [sData_lookupD] at h'
    simp only [hc.2, Bool.false_eq_true, ↓reduceIte] at h'
    rw [← dget_bktOf]; exact h'
  · exact absurd rfl hnk

/-- The session's `sbKeep` (`safeSt`'s). -/
theorem sessWf_sbKeep {P : BParams} {st : BSess} (h : sessWf P st) : sbKeep P st :=
  h.2.2.2.2.2.2.2.2.2.2.1.2.2

/-- A commit's step of the mark from the session: `sbKeep` and `dlsS`. -/
theorem mkStep_of_sess {P : BParams} {st : BSess} (hP : P.Wf) (hk : sbKeep P st) (hS : dlsS P st) :
    mkStep P st.C st.S (dlR P st.dl) :=
  ⟨dlAbsent_of_dlsS hS, fun h => markFacts_of_sbKeep hP hk h⟩

/-- (#92 landing 2a, ledger 2026-12-18; landing 2a-bis, B2) **The defragmentation mark at the committed data `Dc`**
(the plain commit invariant's; a separate definition, so that each case of the commit invariant with a committed
data holds it): the mark's half `m` (the other half is the safe-range delete right's, `srdRight`, or, once set, the
defragmentation's), the half of the "no safe-range delete since the last commit" variable `o` (the other half the
batch lock's, `dpdHalf`), and their facts (`dmFacts`). The mark names no generation (2a-bis, B2): the generation's
pin is `defragMu`'s resource's (`defragRes`). -/
def dmarkOk (γ : BNames) (P : BParams) (Dc : Data) : IProp GF :=
  iprop(∃ (m : Option Data) (o : Option (GMap (GoString × GoString) GoString)),
    ghostVar γ.dmark (1 : Qp).half m ∗ ghostVar γ.dpd (1 : Qp).half o ∗ ⌜dmFacts P m o Dc⌝)

instance dmarkOk_timeless (γ : BNames) (P : BParams) (Dc : Data) : Timeless (dmarkOk (GF := GF) γ P Dc) := by
  unfold dmarkOk; infer_instance

/-- (#92 landing 2a) **The stopped backend's halves of the mark and the delete variable** (no facts: no commit
follows, and a defragmentation does not run on a closed backend). -/
def dmarkStop (γ : BNames) : IProp GF :=
  iprop(∃ (m : Option Data) (o : Option (GMap (GoString × GoString) GoString)),
    ghostVar γ.dmark (1 : Qp).half m ∗ ghostVar γ.dpd (1 : Qp).half o)

instance dmarkStop_timeless (γ : BNames) : Timeless (dmarkStop (GF := GF) γ) := by
  unfold dmarkStop; infer_instance

/-- A mark's facts give a stopped backend's halves. -/
theorem dmarkOk_stop (γ : BNames) (P : BParams) (Dc : Data) : dmarkOk (GF := GF) γ P Dc ⊢ dmarkStop γ := by
  unfold dmarkOk dmarkStop
  iintro ⟨%m, %o, H1, H2, -⟩
  iexists m, o
  iframe H1 H2

/-- (#92 landing 2a) **A safe-range delete in plain mode**: the delete right's share proves the mark unset (the
invariant's half `m` and the share at `none` agree), so the delete may set the "no delete since the last commit"
variable to `none`, with the batch lock's half. -/
theorem dmarkOk_del (γ : BNames) (P : BParams) (Dc : Data) (b : Loc) (q : Qp)
    (o' : Option (GMap (GoString × GoString) GoString)) :
    ⊢ dmarkOk (GF := GF) γ P Dc -∗ srdRight γ b q -∗ ghostVar γ.dpd (1 : Qp).half o' ==∗
      dmarkOk γ P Dc ∗ srdRight γ b q ∗
        ghostVar γ.dpd (1 : Qp).half (none : Option (GMap (GoString × GoString) GoString)) := by
  unfold dmarkOk srdRight
  iintro ⟨%m, %o, H1, H2, -⟩ G Hb
  icombine H1 G gives %he
  have he := he.2
  subst he
  imod ghostVar_update_halves (none : Option (GMap (GoString × GoString) GoString)) γ.dpd _ _ $$ H2 Hb
    with ⟨H2, Hb⟩
  imodintro
  isplitl [H1 H2]
  · iexists none, none
    iframe H1 H2
    ipureintro
    refine ⟨fun h => absurd rfl h, ?_, ?_⟩
    · intro X hX; cases hX
    · intro D0 hD; cases hD
  iframe Hb G

/-- (#92 landing 2a) **A safe-range delete on a stopped backend** (the stopped halves). -/
theorem dmarkStop_del (γ : BNames) (o' : Option (GMap (GoString × GoString) GoString)) :
    ⊢ dmarkStop (GF := GF) γ -∗ ghostVar γ.dpd (1 : Qp).half o' ==∗
      dmarkStop γ ∗ ghostVar γ.dpd (1 : Qp).half (none : Option (GMap (GoString × GoString) GoString)) := by
  unfold dmarkStop
  iintro ⟨%m, %o, H1, H2⟩ Hb
  imod ghostVar_update_halves (none : Option (GMap (GoString × GoString) GoString)) γ.dpd _ _ $$ H2 Hb
    with ⟨H2, Hb⟩
  imodintro
  isplitl [H1 H2]
  · iexists m, none
    iframe H1 H2
  iexact Hb

/-- The stopped halves: the delete variable set to any value, with the batch lock's half. -/
theorem dmarkStop_set (γ : BNames) (o' v : Option (GMap (GoString × GoString) GoString)) :
    ⊢ dmarkStop (GF := GF) γ -∗ ghostVar γ.dpd (1 : Qp).half o' ==∗
      dmarkStop γ ∗ ghostVar γ.dpd (1 : Qp).half v := by
  unfold dmarkStop
  iintro ⟨%m, %o, H1, H2⟩ Hb
  imod ghostVar_update_halves v γ.dpd _ _ $$ H2 Hb with ⟨H2, Hb⟩
  imodintro
  isplitl [H1 H2]
  · iexists m, v
    iframe H1 H2
  iexact Hb

/-- (#92 landing 2a) **A commit's step of the mark**: from the committed data `D` to `S`, the batch lock's half of
the delete variable at `o'` (`some X` only at the session's deleted entries `X'`) set to `some X'`. -/
theorem dmarkOk_commit (γ : BNames) (P : BParams) (D S : Data)
    (X' : GMap (GoString × GoString) GoString) (o' : Option (GMap (GoString × GoString) GoString))
    (hs : mkStep P D S X') (hb : ∀ X, o' = some X → X = X') :
    ⊢ dmarkOk (GF := GF) γ P D -∗ ghostVar γ.dpd (1 : Qp).half o' ==∗
      dmarkOk γ P S ∗ ghostVar γ.dpd (1 : Qp).half (some X') := by
  unfold dmarkOk
  iintro ⟨%m, %o, H1, H2, %hf⟩ Hb
  icombine H2 Hb gives %he
  have he := he.2
  subst he
  imod ghostVar_update_halves (some X') γ.dpd _ _ $$ H2 Hb with ⟨H2, Hb⟩
  imodintro
  isplitl [H1 H2]
  · iexists m, some X'
    iframe H1 H2
    ipureintro
    exact dmFacts_commit hf hs hb
  iexact Hb

/-- Three halves of a ghost variable are contradictory. -/
theorem gv_three_halves {A : Type} [Pos.Countable A] (γg : GName) (a b c : A) :
    ghostVar (GF := GF) γg (1 : Qp).half a ∗ ghostVar γg (1 : Qp).half b ∗ ghostVar γg (1 : Qp).half c ⊢ False := by
  iintro ⟨H1, H2, H3⟩
  icombine H1 H2 gives %h12
  obtain ⟨-, rfl⟩ := h12
  ihave H := (ghostVar_split_half (GF := GF) γg 1 a).2 $$ [H1 H2]
  · iframe H1 H2
  ihave %hv := ghostVar_valid_2 γg a 1 c (1 : Qp).half $$ H H3
  exfalso
  have h := hv.1
  rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h
  have := ((1 : Qp).half).2
  grind

/-- (#92 landing 2a) **A share of the mark beside the invariant's**: a set mark's facts hold at the committed data. -/
theorem dmarkOk_facts (γ : BNames) (P : BParams) (D : Data) (m0 : Option Data) :
    dmarkOk (GF := GF) γ P D ∗ ghostVar γ.dmark (1 : Qp).half m0 ⊢
      dmarkOk γ P D ∗ ghostVar γ.dmark (1 : Qp).half m0 ∗ ⌜∀ D0, m0 = some D0 → markFacts P.SB D0 D⌝ := by
  unfold dmarkOk
  iintro ⟨⟨%m, %o, H1, H2, %hf⟩, Hm⟩
  icombine H1 Hm gives %he
  have he2 := he.2
  subst he2
  isplitl [H1 H2]
  · iexists m, o
    iframe H1 H2
    ipureintro; exact hf
  iframe Hm
  ipureintro
  exact hf.2.2

/-- **The commit invariant's content**: the committed data's other half (`dbHalf`) with the
registrations at it, or the backend stopped (`Close` has taken the half). (B4, 2026-11-21) With a
reader's lower bound of the compaction keys' flag at the committed data, with no read buffer (`fkRd`, what
a snapshot's read transaction gets).
(#92 landing 2a) **The swap case**: in place of the half, the backend swapping its database (`finishDefrag`, between
its swap stop and `swap_back`/`swap_advance`): the commit invariant's half of the current generation at `none`, and
half of the swap's data at `Dc` (`swpTok`), the registrations and the readers' lower bound as in the open case (they
are data only: a snapshot may register during the swap). Every other opener holds a share of the current generation
at `some _` (the batch lock's, `b.mu`'s guard's, `defragMu`'s resource's: 2a-bis B1), which refutes it
(`genCur_agree`); a registration works on it as on the open case.
(#92 landing 2a; 2a-bis B2) **The mark** (`dmarkOk`) in both cases. In the open case the generation `gd` is named
(`dbHalfAt`), for the openers that agree it with their share. In the stopped case, the mark's and the delete
variable's halves (`dmarkStop`). -/
def cmtBody (γ : BNames) (P : BParams) (W Pk : IProp GF) : IProp GF :=
  iprop((∃ (Dc : Data) (gd : Gen), (dbHalfAt γ.db gd Dc ∨
      (genCur γ.db (1 : Qp).half none ∗ swpTok γ.db (1 : Qp).half Dc)) ∗
    fkRd γ P (Dc, ⟨∅, W64 0⟩) ∗ cmtRegs γ P W Pk Dc ∗ dmarkOk γ P Dc) ∨ (bStopped γ ∗ dmarkStop γ))

/-- **A commit point came after the count `n`** (persistent): a lower bound of the commit counter. -/
def cntLb (γ : BNames) (n : Nat) : IProp GF :=
  iprop(⌜n = 0⌝ ∨ ∃ gm gc : GName, cmtNames γ gm gc ∗ monoNatLbOwn gc n)

/-- The trivial lower bound. -/
theorem cntLb_zero (γ : BNames) : ⊢ cntLb (GF := GF) γ 0 := by
  unfold cntLb; ileft; ipureintro; rfl

instance cntLb_persistent (γ : BNames) (n : Nat) : Persistent (cntLb (GF := GF) γ n) := by
  unfold cntLb; infer_instance

/-- **The registration `i` of `R` and `Q`** (exclusive; the snapshot's): its map element, its halves
of the saved `R` and observation, made at the count `n`. -/
def regTok (γ : BNames) (P : BParams) (i : Nat) (n : Nat) (R : IProp GF) (Q : ObsQ) : IProp GF :=
  iprop(∃ (gm gc γR γΨ : GName), cmtNames γ gm gc ∗ ghostMapElem gm i (DFrac.own 1) (γR, γΨ, n) ∗
    savedPropOwn γR (DFrac.own (1 : Qp).half) R ∗
    savedPredOwn γΨ (DFrac.own (1 : Qp).half) (fun D : Data => iprop(⌜obsAt P Q D⌝)))

/-- **The backend's commit invariant** (persistent; see the section header). -/
def cmtInv (γ : BNames) (P : BParams) (W Pk : IProp GF) : IProp GF :=
  inv cmtN (cmtBody γ P W Pk)

/-- The namespace of the plain mode's quarter of `inoCur` (`inoInvP`). -/
abbrev inoN : Namespace := bN.@"ino"

/-- (#92 landing 2b-1, 2026-12-18) **The plain mode's quarter of the current file** (`inoCur γv ¼`): in crash mode the
commit invariant's cases hold it, beside the crash record at that file; in plain mode no record needs it, and it sits
in this invariant, which only `finishDefrag` opens (to move the current file to the renamed one, with the path claim's
half and `dbRestF`'s quarter). -/
def inoInvP (γv : VDB) : IProp GF := inv inoN iprop(∃ i : Fs.Ino, inoCur γv (1 : Qp).half.half i)

instance inoInvP_persistent (γv : VDB) : Persistent (inoInvP (GF := GF) γv) := by
  unfold inoInvP; infer_instance

instance cmtInv_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) :
    Persistent (cmtInv (GF := GF) γ P W Pk) := by
  unfold cmtInv; infer_instance

/-- **A stopping commit's payment** (`payIn`'s stop case): the clients' half and the `run`
goroutine's quarter of the open flag. With the batch lock's quarter they make the backend stopped
(`opn_stop_cmt`), at the stop's commit point, where the commit takes the commit invariant's half
out for `Close` and leaves `bStopped` in its place (backend-snapshot B1). -/
def stopPay (γ : BNames) : IProp GF :=
  iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗
    dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false)

/-- The open flag's shares make the backend stopped (`InvBatch.lean`'s `opn_stop`, over
`stopPay`). -/
theorem opn_stop_cmt (γ : BNames) :
    dghostVar (GF := GF) γ.opn (DFrac.own (1 : Qp).half.half) false ∗ stopPay γ ==∗ bStopped γ := by
  unfold stopPay
  iintro ⟨H1, Ho, H2⟩
  icombine H1 H2 as H
  unfold bStopped
  imod dghostVar_update_halves true γ.opn false false $$ H Ho with ⟨H, -⟩
  iapply dghostVar_persist $$ H

/-- The commit invariant's namespace is not the database's (`dbFile`: `γ.ns = dbNs path`). -/
theorem cmtN_dbNs (p : GoString) : (↑cmtN : CoPset) ⊆ ⊤ \ ↑(dbNs p) := by
  intro x hx
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h' => ?_⟩
  have h1 : x ∈ (↑(nroot.@"backend") : CoPset) := nclose_subseteq (nroot.@"backend") "cmt" x hx
  have h2 : x ∈ (↑(nroot.@"etcdBackendDb") : CoPset) := by
    unfold dbNs at h'
    exact nclose_subseteq _ _ x h'
  exact ndot_ne_disjoint nroot (show ("backend" : String) ≠ "etcdBackendDb" by decide) x ⟨h1, h2⟩

/-! ## (G1, 2026-11-28) The crash mode

`notes/etcd-dist-d6.md`, "G1"; decision 4a (i), coordinator-E (#50, 2026-11-28 18:01Z). In crash mode the
committed data's other half is not `dbHalf` but bbolt's crash record `dbCrashKeep γ.db i0 Dl Dc` (C-I1: the
half, lent by `_take` for a commit and given back by `_putStep`/`_putSame`, and what a power loss leaves:
`dbCrash`), with the client's payload `KB Dl Dc` beside it (T10's `kbStep.law`/`kbSync.law` move it). The
record stays in the backend's own commit invariant, so the commits remain backend-internal and the apply path's
specs are instances. A stopping commit keeps the record there (`bStopped` beside it): `Close` (bbolt's W5
`DB.Close.spec` at `inv`) reaches it in the invariant.

`isBackend` is `isBackendX` (the backend's text, its last conjunct the commit invariant) at today's (plain)
`cmtInv`; `isBackend … md` is `isBackendX` at the mode's (`cmtInvM`: `cmtInv` or `cmtInvKc`), the mode defaulting
to `plain`, so that every spec stating `isBackend γ P W Pk b` is the plain one and a spec generic in the mode binds
`md`. **The default is to be retired** once every backend user is in
crash mode (the clean end state): the mode is then the one the opens choose. -/

open Classical in
/-- **The client payload's step at a commit point** (G1; K-15, 2026-12-03: T10's `kbStep.law` as a persistent
resource, with an explicit image certificate `IC S` of the new committed data `S`): the fallback becomes the old
committed data unless the commit kept it, the committed data the new one. The opener supplies it (`newFileM`'s
crash case), and the commit invariant keeps it (`cmtInvKc`). -/
def kbStepI (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data), KB Dl Dn -∗ □ IC Dn S ==∗ KB (if S = Dn then Dl else Dn) S)

instance kbStepI_persistent (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) :
    Persistent (kbStepI KB IC) := by
  unfold kbStepI; infer_instance

/-- (d6 (3b), 2026-12-07) **The payload's resync after a commit**: once the commit's data `Dn` is durable (the record
resynced to `(Dn, Dn)` by the batch transaction's live writer, `dbCrashKeep_syncTx`), the payload at `(Dl, Dn)` becomes
the payload at `(Dn, Dn)`, with the client's persistent output `Out Dn`. The opener supplies it, the commit invariant
keeps it. -/
def kbSyncI (KB : Data → Data → IProp GF) (Out : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn : Data), KB Dl Dn ==∗ KB Dn Dn ∗ □ Out Dn)

instance kbSyncI_persistent (KB : Data → Data → IProp GF) (Out : Data → IProp GF) :
    Persistent (kbSyncI KB Out) := by
  unfold kbSyncI; infer_instance

/-- (B1, 2026-12-05, d6 §13.4) **The batch lock's inputs at `S` with the deleted entries' view `X` named**
(`obsIn`'s existential opened, `obsIn_of_X`), and (#102 item 11 stage 2, 2026-12-22) `S` well formed at
the value-checked keys where `P` checks the stored storage version (`obsInX_hvWf`): what a client's certificate of `S`
says of the stored storage version comes from here. -/
def obsInX (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) (X : VData) : IProp GF :=
  iprop(W ∗ Pk ∗ viewAtD γ P (sData P S) X ∗ dlsOwn γ X ∗
    hkOwn γ (hkData P S) ∗ rbOwn γ (rbData P S) ∗ fkdOwn γ (fkVals S) ∗
    ⌜P.VK = true → hvWfD P S⌝)

/-- (#102 item 11 stage 2, 2026-12-22) **The committed data is well formed at the value-checked keys**, at a backend
whose parameters check the stored storage version. -/
theorem obsInX_hvWf (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) (X : VData) (hV : P.VK = true) :
    obsInX (GF := GF) γ P W Pk S X ⊢ ⌜hvWfD P S⌝ := by
  unfold obsInX
  iintro ⟨-, -, -, -, -, -, -, %H⟩
  ipureintro; exact H hV

theorem obsIn_of_X (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) :
    (∃ X : VData, obsInX (GF := GF) γ P W Pk S X) ⊢ obsIn γ P W Pk S := by
  unfold obsIn obsInX
  iintro ⟨%X, HW, HPk, Hv, Hd, Hh, Hr, Hf, -⟩
  iframe HW HPk Hh Hr Hf
  iexists X
  iframe

/-- (I-B; D67 step 2, ledger 02e20d94b30) **`hook_fresh_false` from the batch lock's parts** that a paid commit holds
(the write-back tokens' authority, the write-back counter, the budget `bgOk` of any state `st`, not stopping): every
write-back token is one too many. What `unsafeCommit` lends the client's law of the committed hook keys (`hkcLaw`'s
frame). -/
theorem fresh_false_parts (γ : BNames) (P : BParams) (st st0 : BSess) (free : Bool) (m u n w u0 : Nat)
    (hbg : bgOk P st free n w u0) :
    ownTokAuth (GF := GF) γ.wb n ∗ monoNatAuthOwn γ.wbc 1 w ∗ payIn γ st0 false m u ∗ ownToks γ.wb wbInit ⊢ False := by
  iintro ⟨Ha, Hmo, Hpay, Htoks⟩
  icombine Ha Htoks gives %Hle
  have h1 := hbg.1
  have hwv := hbg.2.2.2.2.2.2.2.2.2
  have hv0 : 0 ≤ uint.Z st.R.ver := by word
  have hwi : wbInit = 2 ^ 62 - 1 := rfl
  iunfold payIn at Hpay
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hm0 : m = 0
  · rw [if_pos hm0]
    iunfold wbTok at Hpay
    icombine Htoks Hpay as Ht
    icombine Ha Ht gives %Hle2
    exfalso
    omega
  by_cases hm1 : m = 1
  · rw [if_neg hm0, if_pos hm1]
    icases Hpay with ⟨-, #Hlb⟩
    ihave %Hlw := monoNatLbOwn_valid γ.wbc 1 w (u + 1) $$ Hmo Hlb
    exfalso
    omega
  · rw [if_neg hm0, if_neg hm1]
    icases Hpay with ⟨-, #Hlb⟩
    ihave %Hlw := monoNatLbOwn_valid γ.wbc 1 w 1 $$ Hmo Hlb
    exfalso
    omega

/-- (D67 step 2) A stopped backend's open flag refutes the clients' half at `false`. -/
theorem stopped_fresh_false (γ : BNames) :
    bStopped (GF := GF) γ ∗ ownToks γ.wb wbInit ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half) false ⊢ False := by
  unfold bStopped
  iintro ⟨Hs, -, Hop⟩
  icombine Hs Hop gives %Hv
  exact absurd Hv.2 (by decide)

/-- (I-B; D67 step 1b, ledger 3a9d5e67cd4) **The mask the client's law of the committed hook keys runs at**: every
database namespace (`dbNs p`, under `nroot.@"etcdBackendDb"`) and the commit invariant's out. It names no ghost name,
so a client proves the law for every `γ` (`hkcLaw_inv`); at a commit point (`γ.db.ns = dbNs path`) it is within
`(⊤ \ ↑γ.db.ns) \ ↑cmtN` (`hkcMask_sub`). -/
def hkcMask : CoPset := (⊤ \ ↑(nroot.@"etcdBackendDb")) \ ↑cmtN

/-- (I-B; D67 step 1b) **The client's law of the committed data's hook keys**: given `readTx.mu`'s half at the old
committed data `C` (`hkcOwn`) and the batch lock's inputs at the new one `S` (`obsInX`), the half back at `S`. A
commit applies it under `readTx`'s write lock, before the readers' state moves to `S` (`unsafeCommit`), so the
client's half follows what readers see; a client that reads none of it keeps its half in an invariant of its own
(`hkcLaw_inv`). From `New`'s fresh-names update; kept by `isBackendX`/`isBackendXH`. (D67 step 2, ledger 02e20d94b30)
The commit also lends a frame `R` that refutes the backend's fresh payment rights (`fresh_false_parts`, or a stop's
`bStopped`): a client whose half sits with a future backend's deposited rights (the server's `futStash`) refutes the
law's use there, as `fut_resolve` refutes a hook's. -/
def hkcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) : IProp GF :=
  iprop(□ ∀ (C S : Data) (X : VData) (R : IProp GF), hkcOwn γ (hkData P C) -∗ obsInX γ P W Pk S X -∗ R -∗
    □ (R ∗ ownToks γ.wb wbInit ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half) false -∗ False) -∗
    |={hkcMask}=> hkcOwn γ (hkData P S) ∗ obsInX γ P W Pk S X ∗ R)

instance hkcLaw_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) :
    Persistent (hkcLaw (GF := GF) γ P W Pk) := by
  unfold hkcLaw; infer_instance

/-- (I-B; D67 step 1b) The namespace of a client's own invariant of its half (`hkcLaw_inv`). -/
abbrev hkcN : Namespace := bN.@"hkc"

theorem hkcN_mask : (↑hkcN : CoPset) ⊆ hkcMask := by
  intro x hx
  unfold hkcMask
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  have h1 : x ∈ (↑(nroot.@"backend") : CoPset) := nclose_subseteq (nroot.@"backend") "hkc" x hx
  refine ⟨⟨CoPset.mem_full, fun h' => ?_⟩, fun h' => ?_⟩
  · exact ndot_ne_disjoint nroot (show ("backend" : String) ≠ "etcdBackendDb" by decide) x ⟨h1, h'⟩
  · exact ndot_ne_disjoint bN (show ("hkc" : String) ≠ "cmt" by decide) x ⟨hx, h'⟩

/-- `hkcMask` is within a commit point's mask at a database namespace `dbNs p`. -/
theorem hkcMask_sub (p : GoString) : hkcMask ⊆ (⊤ \ ↑(dbNs p)) \ (↑cmtN : CoPset) := by
  intro x hx
  unfold hkcMask at hx
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff] at hx ⊢
  refine ⟨⟨CoPset.mem_full, fun h' => hx.1.2 ?_⟩, hx.2⟩
  unfold dbNs at h'
  exact nclose_subseteq _ _ x h'

/-- (I-B; D67 step 1b) **A client that reads nothing of the committed hook keys**: its half in an invariant of its
own (`hkcN`), the law from it. -/
theorem hkcLaw_inv (γ : BNames) (P : BParams) (W Pk : IProp GF) (d : GMap (GoString × GoString) GoString) :
    hkcOwn (GF := GF) γ d ⊢ |={⊤}=> hkcLaw γ P W Pk := by
  iintro H
  imod inv_alloc hkcN ⊤ iprop(∃ d' : GMap (GoString × GoString) GoString, hkcOwn γ d') $$ [H] with #Hi
  · inext; iexists d; iexact H
  imodintro
  iunfold hkcLaw
  imodintro
  iintro %C %S %X %R Hr Ho HR -
  iinv Hi with Hb Hclose
  all_goals try exact hkcN_mask
  imod Hb with ⟨%d', Hc⟩
  unfold hkcOwn
  imod ghostVar_update_halves (hkData P S) γ.hkc _ _ $$ Hr Hc with ⟨Hr, Hc⟩
  imod Hclose $$ [Hc] with -
  · inext; iexists hkData P S; iexact Hc
  imodintro
  iframe Hr Ho HR

/-- (D67 step 1b) The batch lock's inputs at the hooks' held resource `Pkh`, given back at `Pk`. -/
theorem obsInX_gb (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (S : Data) (X : VData) :
    obsInX (GF := GF) γ P W Pkh S X ∗ Sv ∗ □ (Sv -∗ Pkh -∗ Pk) ⊢ obsInX γ P W Pk S X := by
  unfold obsInX
  iintro ⟨⟨HW, HPkh, Ho⟩, HSv, #Hgb⟩
  ihave HPk := Hgb $$ HSv HPkh
  iframe HW HPk Ho

/-- (K-15; B1, 2026-12-05, d6 §13.4) **The client law of the certificate**: the batch lock's inputs at `S`, with the
deleted entries' view `X` named (`obsInX`), give the certificate of `S` by an update at the commit point's mask
(bbolt's and the commit invariant's names open), which gives the inputs back as they were. The opener's fresh-names
update supplies it at the backend's names (`kbIcM`), the commit invariant keeps it. The certificate is persistent,
and a commit point derives it from a frame that splits into the inputs and a rest (`certK_get`). (Until B1: no update
and the inputs consumed, `kbIcLawOld`'s text with `obsIn ∨ obsInW` on the left; (W-real), 2026-12-05, deleted
`obsInW`, the inputs at an `Unlock` window's commit point, since the window's commit applies the caller's wand for
real and its frame holds `W`.) -/
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF)
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗ □ Hk S -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB Dl Dn ∗ obsInX γ P W Pk S X ∗ □ IC Dn S)

instance kbIcLaw_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Hk : Data → IProp GF) :
    Persistent (kbIcLaw γ P W Pk KB IC Hk) := by
  unfold kbIcLaw; infer_instance

/-- (D11 (b), R-bk, ledger 2026-12-11) **The client law at the view-indexed resource `Pr`**: `kbIcLaw` with the
client's `Pr` at the committed data's rest view (`rbData P S`) beside the inputs, given back. I-L's rest-bucket half:
what a commit point reads of the rest buckets' tie to the log (the server's `Pr`). -/
def kbIcLawR (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF)
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗ Pr (rbData P S) -∗ □ Hk S -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB Dl Dn ∗ obsInX γ P W Pk S X ∗ Pr (rbData P S) ∗ □ IC Dn S)

instance kbIcLawR_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Hk : Data → IProp GF) :
    Persistent (kbIcLawR γ P W Pk Pr KB IC Hk) := by
  unfold kbIcLawR; infer_instance

/-- (D11 (b) layer 2) **At the trivial `Pr` the law is `kbIcLaw`** (`kbIcLawR_of`'s converse there). -/
theorem kbIcLaw_of_R_true (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) {Hk : Data → IProp GF} :
    kbIcLawR (GF := GF) γ P W Pk (fun _ => iprop(True)) KB IC Hk ⊢ kbIcLaw γ P W Pk KB IC Hk := by
  iintro #Hl
  iunfold kbIcLawR at Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho #HHk
  imod Hl $$ %Dl %Dn %S %X HK Ho [] HHk with ⟨HK, Ho, -, #Hic⟩
  · itrivial
  imodintro
  iframe HK Ho Hic

/-- A law that does not read `Pr` is one at every `Pr`. -/
theorem kbIcLawR_of (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) {Hk : Data → IProp GF} :
    kbIcLaw (GF := GF) γ P W Pk KB IC Hk ⊢ kbIcLawR γ P W Pk Pr KB IC Hk := by
  iintro #Hl
  iunfold kbIcLaw at Hl
  iunfold kbIcLawR
  iintro !> %Dl %Dn %S %X HK Ho HPr #HHk
  imod Hl $$ %Dl %Dn %S %X HK Ho HHk with ⟨HK, Ho, #Hic⟩
  imodintro
  iframe HK Ho HPr Hic

/-- (d6 (3b)) **A unary producer lifts**: the certificate law in its form before d6 (3b) (the certificate of `S`
alone, the payload not seen) proves the law at `fun _ S => IC S`, at any payload. -/
theorem kbIcLaw_lift (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → IProp GF) {Hk : Data → IProp GF} :
    iprop(□ ∀ (S : Data) (X : VData), obsInX (GF := GF) γ P W Pk S X -∗
      |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> obsInX γ P W Pk S X ∗ □ IC S) ⊢
      kbIcLaw γ P W Pk KB (fun _ S => IC S) Hk := by
  iintro #Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho -
  imod Hl $$ %S %X Ho with ⟨Ho, #Hic⟩
  imodintro
  iframe HK Ho Hic

/-- (d6 (3b) step 4c, 2026-12-07) **Two certificate laws at one payload conjoin**: the laws at `IC1` and `IC2` (the
same `KB`) give the law at their pointwise `∗`, the two updates run in sequence, each giving the inputs back. -/
theorem kbIcLaw_conj (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC1 IC2 : Data → Data → IProp GF) {Hk : Data → IProp GF} :
    kbIcLaw (GF := GF) γ P W Pk KB IC1 Hk ∗ kbIcLaw γ P W Pk KB IC2 Hk ⊢
      kbIcLaw γ P W Pk KB (fun Dn S => iprop(IC1 Dn S ∗ IC2 Dn S)) Hk := by
  iintro ⟨#H1, #H2⟩
  iunfold kbIcLaw at H1 H2
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho #HHk
  imod H1 $$ %Dl %Dn %S %X HK Ho HHk with ⟨HK, Ho, #Hc1⟩
  imod H2 $$ %Dl %Dn %S %X HK Ho HHk with ⟨HK, Ho, #Hc2⟩
  imodintro
  iframe HK Ho
  dsimp only
  iintro !>
  iframe Hc1 Hc2

/-- (B1) **The client law in its form before B1** (without its `obsInW` disjunct, which (W-real) deleted): the
inputs at `S` give the certificate with no update. It implies the law (`kbIcLaw_old_new`), so a proof of it is a
proof of the law. -/
def kbIcLawOld (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data), KB Dl Dn -∗ obsIn γ P W Pk S -∗ □ IC Dn S)

instance kbIcLawOld_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) :
    Persistent (kbIcLawOld γ P W Pk KB IC) := by
  unfold kbIcLawOld; infer_instance

/-- (B1) **The old law implies the new**: from `obsInX`, `obsIn` by `obsIn_of_X`, the certificate by the old law, the
inputs kept since the certificate is persistent. -/
theorem kbIcLaw_old_new (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) {Hk : Data → IProp GF} :
    kbIcLawOld (GF := GF) γ P W Pk KB IC ⊢ kbIcLaw γ P W Pk KB IC Hk := by
  have h : ∀ (Dl Dn S : Data) (X : VData),
      kbIcLawOld (GF := GF) γ P W Pk KB IC ∗ (KB Dl Dn ∗ obsInX γ P W Pk S X) ⊢ □ IC Dn S := by
    intro Dl Dn S X
    iintro ⟨#Hl, HK, Ho⟩
    ihave Ho := obsIn_of_X γ P W Pk S $$ [Ho]
    · iexists X; iexact Ho
    iunfold kbIcLawOld at Hl
    icases Hl with #Hl
    iapply Hl $$ %Dl %Dn %S HK Ho
  iintro #Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho -
  ihave Hr := persistent_entails_left (h Dl Dn S X) $$ [Hl HK Ho]
  · isplitl []
    · iexact Hl
    · iframe HK Ho
  icases Hr with ⟨⟨_, HK, Ho⟩, #Hic⟩
  imodintro
  iframe HK Ho Hic

open Classical in
/-- (I-L, I-B; backend-il lead 12, #92, ledger 2026-12-12 "CommitK in one update") **The client law of a commit, one
update**: the payload `KB Dl Dn`, the batch lock's inputs at the new committed data `S` (the deleted entries' view `X`
named) and the hook's certificate `□ Hk S` step the payload to `(if S = Dn then Dl else Dn, S)` by an update at the
commit point's mask, which gives the inputs back. Nothing persistent about `S` leaves the update: the client consumes
its stage-specific evidence in the very update that steps its payload (`kbStageB_step_obs`), where `kbIcLaw` returned a
reusable `□ IC Dn S` (refuted for the born store: `kbStageIC_before_finalize`). The commit invariant keeps it
(`cmtInvKc`); old clients give it from `kbStepI` and `kbIcLaw` (`kbCmtLaw_of_ic`). -/
def kbCmtLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗ □ Hk S -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB (if S = Dn then Dl else Dn) S ∗ obsInX γ P W Pk S X)

instance kbCmtLaw_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Hk : Data → IProp GF) : Persistent (kbCmtLaw γ P W Pk KB Hk) := by
  unfold kbCmtLaw; infer_instance

open Classical in
/-- (I-L; backend-il lead 12) **`kbCmtLaw` at the view-indexed resource `Pr`** (`kbIcLawR`'s analogue): `Pr` at the
new data's rest view beside the inputs, given back. -/
def kbCmtLawR (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗ Pr (rbData P S) -∗ □ Hk S -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB (if S = Dn then Dl else Dn) S ∗ obsInX γ P W Pk S X ∗ Pr (rbData P S))

instance kbCmtLawR_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk : Data → IProp GF) : Persistent (kbCmtLawR γ P W Pk Pr KB Hk) := by
  unfold kbCmtLawR; infer_instance

/-- (I-L) A law that does not read `Pr` is one at every `Pr`. -/
theorem kbCmtLawR_of (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) {Hk : Data → IProp GF} :
    kbCmtLaw (GF := GF) γ P W Pk KB Hk ⊢ kbCmtLawR γ P W Pk Pr KB Hk := by
  iintro #Hl
  iunfold kbCmtLaw at Hl
  iunfold kbCmtLawR
  iintro !> %Dl %Dn %S %X HK Ho HPr #HHk
  imod Hl $$ %Dl %Dn %S %X HK Ho HHk with ⟨HK, Ho⟩
  imodintro
  iframe HK Ho HPr

/-- (I-L) At the trivial `Pr` the law is `kbCmtLaw`. -/
theorem kbCmtLaw_of_R_true (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (KB : Data → Data → IProp GF) {Hk : Data → IProp GF} :
    kbCmtLawR (GF := GF) γ P W Pk (fun _ => iprop(True)) KB Hk ⊢ kbCmtLaw γ P W Pk KB Hk := by
  iintro #Hl
  iunfold kbCmtLawR at Hl
  iunfold kbCmtLaw
  iintro !> %Dl %Dn %S %X HK Ho #HHk
  imod Hl $$ %Dl %Dn %S %X HK Ho [] HHk with ⟨HK, Ho, -⟩
  · itrivial
  imodintro
  iframe HK Ho

/-- (I-L) **An old client's law gives the one-update law**: the certificate `kbIcLaw` returns, used at once by the
step law `kbStepI` inside the same update. -/
theorem kbCmtLaw_of_ic (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) {Hk : Data → IProp GF} :
    kbStepI (GF := GF) KB IC ∗ kbIcLaw γ P W Pk KB IC Hk ⊢ kbCmtLaw γ P W Pk KB Hk := by
  iintro ⟨#Hs, #Hl⟩
  iunfold kbStepI at Hs
  iunfold kbIcLaw at Hl
  iunfold kbCmtLaw
  iintro !> %Dl %Dn %S %X HK Ho #HHk
  imod Hl $$ %Dl %Dn %S %X HK Ho HHk with ⟨HK, Ho, #Hic⟩
  imod Hs $$ %Dl %Dn %S HK Hic with HK
  imodintro
  iframe HK Ho

/-- **The backend's mode** (G1): `plain` (today's: `dbHalf` in the commit invariant), or `crash i0 KB`: bbolt's
crash record of the file `i0` holds the half, with the client's payload `KB Dl Dn`: timeless (the invariant's
content is opened under a later), with its step law, at the program's later credits (the crash laws'); and the
name `γt` of the token that closes the commit invariant on its crashed side (`cmtInvKc`; K-10: the generation's
crash handler holds it, the caller chooses the name). (d6 (3b), 2026-12-07) The certificate `IC Dn S` relational, and
the client's sync output `Out` (`kbSyncI`) saved at `gout`. -/
inductive BMode (hlc : HasLC) (GF : BundledGFunctors) where
  | plain : BMode hlc GF
  | crash (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
      (gic gout : GName) (γt : GName) (gq : GName)
      (hlc_eq : hlc = HasLC.hasLC) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) : BMode hlc GF

/-- (hNS H7, N4, 2026-12-08) **A backend open's mode before the file's inode is known**: `BMode` without the crash
mode's inode, which the open fixes (the file the name holds, or the one `os.OpenFile` creates). `at i0`: the mode at
the inode. -/
inductive BModeF (hlc : HasLC) (GF : BundledGFunctors) where
  | plain : BModeF hlc GF
  | crash (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
      (gic gout : GName) (γt : GName) (gq : GName) (hlc_eq : hlc = HasLC.hasLC)
      (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) : BModeF hlc GF

/-- The mode at the inode `i0`. (#92 landing 2b-1, 2026-12-18) **The inode is vestigial in the mode**: `BMode.crash`'s
`i0` is the file the open opened, which nothing in the mode or the commit invariant reads as the backend's current file
any more. Until 2b-1 the commit invariant's crash cases were at this inode for the backend's whole life
(`cmtBodyK … i0`); the current file is now the generation's (`inoCur`, Amendment 3 (a)). The field and the argument
are kept only so that the ~270 `md.at i0` sites keep their text. (#92 landing 2b-2 stage 1) What names the opened
file is the opener's parked quarter (`inoPark γ.db i0 gq`, at the mode's token name `gq`), which the opener's share
(`inoHold`) agrees with. Cleanup task (`notes/defrag-proof/plan.md`, "Landing 2b-1"): remove the mode's field
(`BModeF` the mode). -/
def BModeF.at : BModeF hlc GF → Fs.Ino → BMode hlc GF
  | .plain, _ => .plain
  | .crash KB IC Out gic gout γt gq h hK, i0 => .crash i0 KB IC Out gic gout γt gq h hK

/-- (#92 landing 2b-3 stage 2, amendment 1) **The swap's data with the swapped generation** (crash mode): the swap's
ghost variable (`swpTok`'s, whole in `dbRestF`) retyped at the crash swap's entry to the pair of the data the commit
invariant was left at and the generation whose record the swapping case keeps (`ghostVar_retype`), half in the case
and half the swapper's; retyped back to `swpTok` when the swap ends. (Amendment 2) With the swap's closed bit `c`:
`false` until the swap's `Close`, `true` after (the swapping case's record, or the old file). -/
def swpGen (γv : VDB) (q : Qp) (D : Data) (gd : Gen) (c : Bool) : IProp GF :=
  ghostVar γv.swp q ((D, gd, c) : Data × Gen × Bool)

instance swpGen_timeless (γv : VDB) (q : Qp) (D : Data) (gd : Gen) (c : Bool) :
    Timeless (swpGen (GF := GF) γv q D gd c) := by
  unfold swpGen; infer_instance

omit package_sem in
open OFE ORA DFracAgree in
/-- A whole `ghostVar` may change its value's type: both are stored as their encoding, and the full fraction is
exclusive (`ghostVar_update`'s proof, at two types; `RecTokL2.lean`'s `dghostVar_retype` for `dghostVar`). -/
theorem ghostVar_retype {A B : Type} [Pos.Countable A] [Pos.Countable B] (γg : GName) (a : A) (b : B) :
    ⊢ ghostVar (GF := GF) γg 1 a ==∗ ghostVar γg 1 b := by
  unfold ghostVar
  haveI : Exclusive (Frac.mk (1 : Qp) (encodeO a)) := mk_exclusive
  iapply own_update γg _ (Frac.mk 1 (encodeO b)) (.exclusive (mk_valid.mpr DFrac.valid_own_one))

/-- (#92 landing 2b-3 stage 2, amendment 1) **The crash commit invariant's swapping case** (with the private row's
certificate `Last`): the backend swapping its database (`finishDefrag`, between the keep-open stop's swap entry and
`swap_back_own`/`swap_advance`). The commit invariant's half of the current generation is at `none` (every other opener
holds a share at `some _`, which refutes the case), the stop's half of the record's token (`recTok`: no commit sees a
live record), and at the data `Dc` the current file's quarter, bbolt's record of the swapped generation `gd`
(`dbSwapRec`) or, after the swap's `Close`, the old file durable at `Dc` (`dbFileDurC`), each with the swap's data at
the generation and its closed bit (`swpGen`, amendment 2), the payload, the certificate, the readers' lower bound, the
registrations and the mark. (#92 landing 2b-3 stage 3a, ledger) The closed arm's file in the form a crash leaves it
(`dbFileDurCI`): the reopen lends it to bbolt's crash `Open`, whose aborts hand it back in that form; after the reopen's
commit the record arm holds the new database's record (at a generation carrying its bbolt names). -/
def cmtSwapL (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Last : Data → IProp GF) : IProp GF :=
  iprop(genCur γ.db (1 : Qp).half none ∗ recTok γ ∗ ∃ (Dc Dl : Data) (i : Fs.Ino) (gd : Gen),
    inoCur γ.db (1 : Qp).half.half i ∗
    ((swpGen γ.db (1 : Qp).half Dc gd false ∗ dbSwapRec γ.db gd i Dl Dc) ∨
      (swpGen γ.db (1 : Qp).half Dc gd true ∗ dbFileDurCI i Dc)) ∗ KB Dl Dc ∗ Last Dc ∗ fkRd γ P (Dc, ⟨∅, W64 0⟩) ∗
    cmtRegs γ P W Pk Dc ∗ dmarkOk γ P Dc)

/-- The swapping case without the certificate (`cmtBodyK`'s). -/
def cmtSwapK (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF) : IProp GF :=
  cmtSwapL γ P W Pk KB (fun _ => iprop(True))

omit package_sem in
/-- The swapping case forgets its certificate. -/
theorem cmtSwapL_forget (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Last : Data → IProp GF) : cmtSwapL (GF := GF) γ P W Pk KB Last ⊢ cmtSwapK γ P W Pk KB := by
  unfold cmtSwapK cmtSwapL
  iintro ⟨Hg, Hr, %Dc, %Dl, %i, %gd, Hi, Hrec, HK, -, Hrest⟩
  iframe Hg Hr
  iexists Dc, Dl, i, gd
  iframe Hi Hrec HK Hrest

omit package_sem in
/-- A share of the current generation at `some _` refutes the swapping case. -/
theorem cmtSwapL_gen (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Last : Data → IProp GF) (q : Qp) (gd : Gen) :
    ▷ cmtSwapL (GF := GF) γ P W Pk KB Last ∗ genCur γ.db q (some gd) ⊢ ◇ False := by
  unfold cmtSwapL
  iintro ⟨⟨>Hn, -⟩, Hg⟩
  ihave %h := genCur_agree γ.db _ _ _ _ $$ [$Hn $Hg]
  exact absurd h (by simp)

/-- The closed witness refutes the swapping case (its `recTok`). -/
theorem cmtSwapL_closed (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Last : Data → IProp GF) :
    ▷ cmtSwapL (GF := GF) γ P W Pk KB Last ∗ recClosed γ ⊢ ◇ False := by
  unfold cmtSwapL
  iintro ⟨⟨-, >Hr, -⟩, Hc⟩
  iexfalso
  iapply recTok_recClosed γ
  iframe Hr Hc

/-- The whole token refutes the swapping case (its `recTok`). -/
theorem cmtSwapL_tokF (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Last : Data → IProp GF) :
    ▷ cmtSwapL (GF := GF) γ P W Pk KB Last ∗ recTokF γ ⊢ ◇ False := by
  unfold cmtSwapL
  iintro ⟨⟨-, >Hr, -⟩, Hc⟩
  iexfalso
  iapply recTok_recTokF γ
  iframe Hr Hc

omit package_sem in
/-- **The payload in the swapping case**, taken out and put back at the same data (the other payload accesses: a
born store's `Finalize`, the writer's payload access). -/
theorem cmtSwapL_kb (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Last : Data → IProp GF) :
    cmtSwapL (GF := GF) γ P W Pk KB Last ⊢ ∃ Dl Dc : Data, KB Dl Dc ∗ ∀ KB' : Data → Data → IProp GF,
      (KB' Dl Dc -∗ cmtSwapL γ P W Pk KB' Last) := by
  unfold cmtSwapL
  iintro ⟨Hg, Hr, %Dc, %Dl, %i, %gd, Hi, Hrec, HK, Hrest⟩
  iexists Dl, Dc
  iframe HK
  iintro %KB' HK'
  iframe Hg Hr
  iexists Dc, Dl, i, gd
  iframe Hi Hrec HK' Hrest

omit package_sem in
/-- **A crash during the swap** (the crashed side's handler): the swapping case gives the current file's quarter, and
bbolt's record at its names or the old file durable, with the payload (as the stopped cases do). -/
theorem cmtSwapK_crash (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF) :
    cmtSwapK (GF := GF) γ P W Pk KB ⊢ ∃ (Dl Dc : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗
      ((∃ γr : DBNames, dbCrashKeepR γr i Dl Dc ∗ ⌜γr.ns = γ.db.ns⌝) ∨ dbFileDurCI i Dc) ∗ KB Dl Dc := by
  unfold cmtSwapK cmtSwapL
  iintro ⟨-, -, %Dc, %Dl, %i, %gd, Hi, Hrec, HK, -⟩
  iexists Dl, Dc, i
  iframe Hi HK
  icases Hrec with (⟨-, Hrec⟩ | ⟨-, Hf⟩)
  · ileft
    iapply dbSwapRec_R γ.db gd i Dl Dc $$ Hrec
  · iright; iexact Hf

/-- **The commit invariant's content in crash mode**: the record at the committed data `Dc` (fallback `Dl`) with
the payload, the readers' lower bound and the registrations, as `cmtBody`'s; or the backend stopped, the record
kept (for `Close`), and once `Close` took the record (bbolt's W5), the token back with the payload and the durable
file `Close` left, at the payload's committed data (K-20, option (a) decided by etcd-grove-03: a crash after `Close`
finds the file here; the closer gets only the inode, `bClosedM`). (B1, H7-D10e 2026-12-09) The closed side at the
data `Dn` `Close` recorded (`recClosedAt γ Dn`): the file and payload left there are at `Dn`. (#92 landing 2b-3 stage
2) The defragmentation mark as in plain mode (`cmtBody`): `dmarkOk` at the committed data in the live (and swapping)
case, `dmarkStop` in the stopped one, or `crashed` there (a crashed-side handler's take undone, `cmtKc_untake`, puts the
content back without the mark, which every opener with `notCrashed` refutes). -/
def cmtBodyK (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (γt : GName) : IProp GF :=
  iprop((∃ (Dc Dl : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbCrashKeep γ.db i Dl Dc ∗ KB Dl Dc ∗
      fkRd γ P (Dc, ⟨∅, W64 0⟩) ∗ cmtRegs γ P W Pk Dc ∗ recTokF γ ∗ dmarkOk γ P Dc) ∨ cmtSwapK γ P W Pk KB ∨
    (bStopped γ ∗ (dmarkStop γ ∨ crashed) ∗ ((∃ (Dl Dn : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbCrashKeep γ.db i Dl Dn ∗
        KB Dl Dn ∗ recTok γ) ∨
      (∃ Dn : Data, recClosedAt γ Dn ∗
        ((∃ (Dl : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbFileDurC i Dn ∗ KB Dl Dn) ∨ token γt)))))

open Classical in
/-- I-L, I-B. The live commit transforms the cell at Dn into the cell at S.
The caller's KB and the backend's private Last are separate. The same
Last is used at every commit in this generation. -/
def cmtLastLawR (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ Last Dn -∗ obsInX γ P W Pk S X -∗
    Pr (rbData P S) -∗ □ Hk S -∗ |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=>
      KB (if S = Dn then Dl else Dn) S ∗ Last S ∗ obsInX γ P W Pk S X ∗ Pr (rbData P S))

instance cmtLastLawR_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    Persistent (cmtLastLawR γ P W Pk Pr KB Hk Last) := by
  unfold cmtLastLawR; infer_instance

/-- Existing clients select True. They need no private resource. -/
theorem cmtLastLawR_of_kbCmtLawR (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk : Data → IProp GF) :
    kbCmtLawR γ P W Pk Pr KB Hk ⊢ cmtLastLawR γ P W Pk Pr KB Hk (fun _ => iprop(True)) := by
  unfold kbCmtLawR cmtLastLawR
  iintro #H !> %Dl %Dn %S %X HK - Ho Hr #Hh
  imod H $$ %Dl %Dn %S %X HK Ho Hr Hh with ⟨HK, Ho, Hr⟩
  imodintro
  iframe HK Ho Hr

/-- As in cmtInvKcH_Pk, a law needing no reader resource gives the held
law at every reader resource, with the very same private certificate. -/
theorem cmtLastLawR_frame (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    cmtLastLawR γ P W Pk (fun _ => iprop(True)) KB Hk Last ⊢ cmtLastLawR γ P W Pk Pr KB Hk Last := by
  unfold cmtLastLawR
  iintro #H !> %Dl %Dn %S %X HK Hl Ho Hr #Hh
  imod H $$ %Dl %Dn %S %X HK Hl Ho [] Hh with ⟨HK, Hl, Ho, -⟩
  · itrivial
  imodintro
  iframe HK Hl Ho Hr

open Classical in
/-- (Option B, #84 7708368646) **Credit-assisted live-certificate commit law**: identical to
`cmtLastLawR` with one later credit `£ 1` supplied at the backend commit point (manufactured from a
real Goose step inside `batchTx.commit` and returned on abort). Existing credit-free producers keep
`cmtLastLawR` and weaken once via `cmtLastLawRLC_of_cmtLastLawR`. -/
def cmtLastLawRLC (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), £ 1 -∗ KB Dl Dn -∗ Last Dn -∗ obsInX γ P W Pk S X -∗
    Pr (rbData P S) -∗ □ Hk S -∗ |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=>
      KB (if S = Dn then Dl else Dn) S ∗ Last S ∗ obsInX γ P W Pk S X ∗ Pr (rbData P S))

instance cmtLastLawRLC_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    Persistent (cmtLastLawRLC γ P W Pk Pr KB Hk Last) := by
  unfold cmtLastLawRLC; infer_instance

/-- Any credit-free `cmtLastLawR` immediately satisfies `cmtLastLawRLC` (Option B weakening). -/
theorem cmtLastLawRLC_of_cmtLastLawR (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    cmtLastLawR γ P W Pk Pr KB Hk Last ⊢ cmtLastLawRLC γ P W Pk Pr KB Hk Last := by
  unfold cmtLastLawR cmtLastLawRLC
  iintro #H !> %Dl %Dn %S %X - HK Hl Ho Hr #Hh
  iapply H $$ %Dl %Dn %S %X HK Hl Ho Hr Hh

/-- Frame an arbitrary reader resource `Pr` into `cmtLastLawRLC` without changing `Last`. -/
theorem cmtLastLawRLC_frame (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    cmtLastLawRLC γ P W Pk (fun _ => iprop(True)) KB Hk Last ⊢ cmtLastLawRLC γ P W Pk Pr KB Hk Last := by
  unfold cmtLastLawRLC
  iintro #H !> %Dl %Dn %S %X Hlc HK Hl Ho Hr #Hh
  imod H $$ %Dl %Dn %S %X Hlc HK Hl Ho [] Hh with ⟨HK, Hl, Ho, -⟩
  · itrivial
  imodintro
  iframe HK Hl Ho Hr

/-! The commit invariant with the private row. This replaces the live record
of cmtBodyK at the same namespace. The stopped, closed and crashed cases
keep their original resources. -/

/-- I-L. A live record has a certificate at its committed data, never
at the fallback. Stop is the last possible update. -/
def cmtBodyLast (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (γt : GName) (Last : Data → IProp GF) : IProp GF :=
  iprop((∃ (Dc Dl : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbCrashKeep γ.db i Dl Dc ∗ KB Dl Dc ∗
      Last Dc ∗ fkRd γ P (Dc, ⟨∅, W64 0⟩) ∗ cmtRegs γ P W Pk Dc ∗ recTokF γ ∗ dmarkOk γ P Dc) ∨
    cmtSwapL γ P W Pk KB Last ∨
    (bStopped γ ∗ (dmarkStop γ ∨ crashed) ∗ ((∃ (Dl Dn : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbCrashKeep γ.db i Dl Dn ∗
        KB Dl Dn ∗ recTok γ) ∨
      (∃ Dn : Data, recClosedAt γ Dn ∗
        ((∃ (Dl : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbFileDurC i Dn ∗ KB Dl Dn) ∨ token γt)))))

/-- I-L. Exactly the live certificate's law and the commit invariant,
as used by the atomic update. The existing saved predicates and mode
claims stay with the client. -/
def cmtInvLastR (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) : IProp GF :=
  iprop(∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗
    cmtLastLawRLC γ P W Pkh Pr KB Hk Last ∗
    inv cmtN iprop(cmtBodyLast γ P W Pk KB γt Last ∨ (crashed ∗ token γt)))

instance cmtInvLastR_persistent (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) :
    Persistent (cmtInvLastR γ P W Pk Pkh Pr KB γt Hk) := by
  unfold cmtInvLastR; infer_instance

/-- Recover the held form without changing the witness under the
commit invariant. -/
theorem cmtInvLastR_frame (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) :
    cmtInvLastR γ P W Pk Pk (fun _ => iprop(True)) KB γt Hk ⊢
      cmtInvLastR γ P W Pk Pk Pr KB γt Hk := by
  unfold cmtInvLastR
  iintro ⟨%Last, %ht, #Hl, #Hi⟩
  iexists Last
  iframe Hi
  isplitr
  · ipureintro; exact ht
  iapply cmtLastLawRLC_frame γ P W Pk Pr KB Hk Last $$ Hl

/-- On crash, the handler can take the original crash record without
knowing the generation or retaining a certificate across generations. -/
theorem cmtBodyLast_forget (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (Last : Data → IProp GF) :
    cmtBodyLast γ P W Pk KB γt Last ⊢ cmtBodyK γ P W Pk KB γt := by
  unfold cmtBodyLast cmtBodyK
  iintro (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, Hrd, Hregs, Hct⟩ | Hsw | Hstop)
  · ileft; iexists Dc, Dl, i; iframe
  · iright; ileft; iapply cmtSwapL_forget γ P W Pk KB Last $$ Hsw
  · iright; iright; iexact Hstop


/-- **The commit invariant in crash mode** (K-10, 2026-12-03): the content, or the crashed side `crashed ∗ token γt`
(`srvKeepInv`'s P4-4 option 1): the generation's crash handler, which holds `token γt`, takes the content and closes
the invariant on the crashed side; every opener in the generation refutes that side with `notCrashed` (the commit
points through bbolt's crash-aware updates, `ncAU true`; the ghost steps as `|NC=>` updates). -/
def cmtInvKc (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName)
    (Hk : Data → IProp GF := fun _ => iprop(True))
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(kbStepI KB IC ∗ kbSyncI KB Out ∗
    bModeGic γ gic ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
    bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗
    cmtInvLastR γ P W Pk Pk Pr KB γt Hk)

instance cmtInvKc_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
    (γt : GName) (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) :
    Persistent (cmtInvKc (GF := GF) γ P W Pk KB IC Out gic gout γt Hk Pr) := by
  unfold cmtInvKc; infer_instance

/-- **The commit invariant in the mode `md`** (G1). (backend-il item (i), ledger 2026-12-12 "the backend opener at a
caller's `Pr` and `Hk`"; I-B, I-L) In crash mode the private row's law at the lock's view-indexed resource `Pr`. -/
def cmtInvM (γ : BNames) (P : BParams) (W Pk : IProp GF) (md : BMode hlc GF) (Hk : Data → IProp GF := fun _ => iprop(True))
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(cmtInv γ P W Pk ∗ inoInvP γ.db)
  | .crash _ KB IC Out gic gout γt _ _ _ => cmtInvKc γ P W Pk KB IC Out gic gout γt Hk Pr

instance cmtInvM_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (md : BMode hlc GF)
    (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) : Persistent (cmtInvM γ P W Pk md Hk Pr) := by
  cases md <;> unfold cmtInvM <;> infer_instance

/-- (D11 probe, F1) **The commit invariant in crash mode with the certificate law at the held resource `Pkh`**
(`hooksSpecH`'s post); the body, the registrations and `batchFree` stay at `Pk`. -/
def cmtInvKcH (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName)
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(kbStepI KB IC ∗ kbSyncI KB Out ∗
    bModeGic γ gic ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
    bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗
    cmtInvLastR γ P W Pk Pkh Pr KB γt Hk)

instance cmtInvKcH_persistent (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
    (γt : GName) (Hk : Data → IProp GF) :
    Persistent (cmtInvKcH (GF := GF) γ P W Pk Pkh Pr KB IC Out gic gout γt Hk) := by
  unfold cmtInvKcH; infer_instance

theorem cmtInvKcH_Pk (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) {Hk : Data → IProp GF} :
    cmtInvKc (GF := GF) γ P W Pk KB IC Out gic gout γt Hk ⊢
      cmtInvKcH γ P W Pk Pk Pr KB IC Out gic gout γt Hk := by
  unfold cmtInvKc cmtInvKcH
  iintro ⟨#H1, #H2, #Hg, #Hs, #Hgo, #Hso, #Hi⟩
  iframe H1 H2 Hg Hs Hgo Hso
  iapply cmtInvLastR_frame γ P W Pk Pr KB γt Hk $$ Hi

/-- (D11 (b) layer 2) `cmtInvKcH_Pk`'s converse at the trivial `Pr` (`kbIcLaw_of_R_true`). -/
theorem cmtInvKc_of_H_true (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) {Hk : Data → IProp GF} :
    cmtInvKcH (GF := GF) γ P W Pk Pk (fun _ => iprop(True)) KB IC Out gic gout γt Hk ⊢
      cmtInvKc γ P W Pk KB IC Out gic gout γt Hk := by
  unfold cmtInvKc cmtInvKcH
  iintro H
  iexact H

/-- (D11 probe, F1) **The commit invariant in the mode `md`, the law at `Pkh`**. -/
def cmtInvMH (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (md : BMode hlc GF) (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(cmtInv γ P W Pk ∗ inoInvP γ.db)
  | .crash _ KB IC Out gic gout γt _ _ _ => cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk

instance cmtInvMH_persistent (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (md : BMode hlc GF) (Hk : Data → IProp GF) :
    Persistent (cmtInvMH γ P W Pk Pkh Pr md Hk) := by
  cases md <;> unfold cmtInvMH <;> infer_instance

/-- (#92 landing 2b-1) The plain mode's commit invariant: `cmtInv` and the plain quarter's invariant (`inoInvP`). -/
theorem cmtInvMH_plain (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) :
    cmtInvMH (hlc := hlc) (GF := GF) γ P W Pk Pkh Pr .plain Hk ⊢ cmtInv γ P W Pk ∗ inoInvP γ.db := by
  unfold cmtInvMH; exact .rfl

/-- (#92 landing 2b-1) `cmtInvM`'s plain case (`cmtInvMH_plain`'s). -/
theorem cmtInvM_plain (γ : BNames) (P : BParams) (W Pk : IProp GF) (Hk : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) :
    cmtInvM (hlc := hlc) (GF := GF) γ P W Pk .plain Hk Pr ⊢ cmtInv γ P W Pk ∗ inoInvP γ.db := by
  unfold cmtInvM; exact .rfl

theorem cmtInvMH_Pk (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (md : BMode hlc GF) {Hk : Data → IProp GF} :
    cmtInvM (GF := GF) γ P W Pk md Hk ⊢ cmtInvMH γ P W Pk Pk Pr md Hk := by
  cases md with
  | plain => exact .rfl
  | crash _ KB IC Out gic gout γt _ _ _ => exact cmtInvKcH_Pk γ P W Pk Pr KB IC Out gic gout γt

/-- (backend-il item (i); I-B, I-L) **The commit invariant at the lock's `Pr` is the held one at that `Pr`**
(`cmtInvMH_Pk` at a non-trivial `Pr`: the private row's law is already at `Pr`). -/
theorem cmtInvMH_PkR (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (md : BMode hlc GF) {Hk : Data → IProp GF} :
    cmtInvM (GF := GF) γ P W Pk md Hk Pr ⊢ cmtInvMH γ P W Pk Pk Pr md Hk := by
  cases md with
  | plain => exact .rfl
  | crash _ KB IC Out gic gout γt _ _ _ => exact .rfl

/-- (D11 (b) layer 2) **The commit invariant held at `Pkh := Pk` and the trivial `Pr` is the plain one**
(`cmtInvMH_Pk`'s converse there: `kbIcLaw_of_R_true`). -/
theorem cmtInvM_of_MH_true (γ : BNames) (P : BParams) (W Pk : IProp GF) (md : BMode hlc GF) {Hk : Data → IProp GF} :
    cmtInvMH (GF := GF) γ P W Pk Pk (fun _ => iprop(True)) md Hk ⊢ cmtInvM γ P W Pk md Hk := by
  cases md with
  | plain => exact .rfl
  | crash _ KB IC Out gic gout γt _ _ _ => exact cmtInvKc_of_H_true γ P W Pk KB IC Out gic gout γt

/-- (G1 (β)) **The mode's tag**: `none` plain, `some i0` in crash mode (#92 landing 2b-1: the inode vestigial, see
`BModeF.at`; the tag is the crash flag). -/
def BMode.tagOf : BMode hlc GF → Option Fs.Ino
  | .plain => none
  | .crash i0 _ _ _ _ _ _ _ _ _ => some i0

/-- (#92 landing 2a) **The batch lock's half of the delete variable, for a commit in the mode `md`**: its half at `o'`
(the commit point moves it with the commit invariant's; #92 landing 2b-3 stage 2: in both modes), and back from a value
agreeing with the session's deleted entries. (The tag and the mode are unused since then: kept for the call sites.) -/
theorem dpdHalf_open (γ : BNames) (P : BParams) (st : BSess) (md : BMode hlc GF) :
    bModeTag γ md.tagOf ∗ dpdHalf γ P st ⊢
      ∃ o' : Option (GMap (GoString × GoString) GoString), ⌜∀ X, o' = some X → X = dlR P st.dl⌝ ∗
        ghostVar γ.dpd (1 : Qp).half o' ∗
        (∀ o'' : Option (GMap (GoString × GoString) GoString), ⌜∀ X, o'' = some X → X = dlR P st.dl⌝ -∗
          ghostVar γ.dpd (1 : Qp).half o'' -∗ dpdHalf γ P st) := by
  unfold dpdHalf
  iintro ⟨-, %o, H1, %ho⟩
  iexists o
  iframe H1
  isplitr
  · ipureintro; intro X hX; exact (ho X hX).symm
  iintro %o'' %ho'' H
  iexists o''
  iframe H
  ipureintro; intro X hX; exact (ho'' X hX).symm

/-- (K-16) **The mode's certificate predicate's name** (`bModeGic`): the crash mode's `gic`; in plain mode the
default `g` (the constructor passes the record token's name: nothing reads it). -/
def BMode.gicOr : BMode hlc GF → GName → GName
  | .plain, g => g
  | .crash _ _ _ _ gic _ _ _ _ _, _ => gic

/-- (d6 (3b)) **The mode's sync output's name** (`bModeGout`): the crash mode's `gout`; in plain mode the default `g`
(nothing reads it). -/
def BMode.goutOr : BMode hlc GF → GName → GName
  | .plain, g => g
  | .crash _ _ _ _ _ gout _ _ _ _, _ => gout

/-- (K-15; B1, 2026-12-05, d6 §13.4; backend-il lead 12, #92) **A commit point's certificate input in crash mode**, for
the new committed data `S` with the frame `F`: the frame splits into the batch lock's inputs at `S` (with the deleted
entries' view `X` named, `obsInX`) and a rest `R`, both ways (the commit point applies the client law `kbCmtLaw` to the
inputs, which gives them back, and puts the frame together again), with the hook's certificate `□ Hk S`. (Until lead 12
also the certificate `□ IC Dn S` itself, a disjunct no commit produced.) -/
def certK (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (S : Data)
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ (X : VData) (R : IProp GF),
      ⌜(F ⊢ obsInX γ P W Pk S X ∗ R) ∧ (obsInX γ P W Pk S X ∗ R ⊢ F)⌝ ∗ □ Hk S)

open Classical in
/-- (I-L; lead 12) The payload stepped by the client law and a commit point's certificate input, the frame kept: one
update at the commit point's mask. -/
theorem certK_step (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) {Hk : Data → IProp GF} :
    kbCmtLaw (GF := GF) γ P W Pk KB Hk ∗ certK γ P W Pk F S Hk ∗ KB Dl Dn ∗ F
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB (if S = Dn then Dl else Dn) S ∗ F := by
  iintro ⟨#Hl, Hc, HK, HF⟩
  unfold certK
  icases Hc with ⟨%X, %R, %Hs, #HHk⟩
  ihave HF := Hs.1 $$ HF
  icases HF with ⟨Ho, HR⟩
  iunfold kbCmtLaw at Hl
  icases Hl with #Hl
  imod Hl $$ %Dl %Dn %S %X HK Ho HHk with ⟨HK, Ho⟩
  imodintro
  iframe HK
  iapply Hs.2
  iframe

/-- (D11 (b), R-bk) **`certK` with the view-indexed resource `Pr`**: the frame splits into the batch lock's inputs at
`S`, `Pr` at `S`'s rest view and a rest `R`, both ways. -/
def certKR (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (F : IProp GF)
    (S : Data) (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ (X : VData) (R : IProp GF),
      ⌜(F ⊢ obsInX γ P W Pk S X ∗ Pr (rbData P S) ∗ R) ∧ (obsInX γ P W Pk S X ∗ Pr (rbData P S) ∗ R ⊢ F)⌝ ∗
      □ Hk S)

open Classical in
/-- I-L. One commit at CommitK's actual mask. Only the two record rows are
under a later, as they come from opening cmtN. The new hook certificate
comes from the live frame, so Hk needs no Timeless instance. -/
theorem certKR_step_last (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (F : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) {Hk Last : Data → IProp GF} [Timeless (KB Dl Dn)] [Timeless (Last Dn)] :
    cmtLastLawRLC γ P W Pk Pr KB Hk Last ∗ certKR γ P W Pk Pr F S Hk ∗ £ 1 ∗ ▷ KB Dl Dn ∗ ▷ Last Dn ∗ F
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB (if S = Dn then Dl else Dn) S ∗ Last S ∗ F := by
  unfold certKR cmtLastLawRLC
  iintro ⟨#Hl, ⟨%X, %R, %Hs, #Hh⟩, Hlc, >HK, >Hlast, HF⟩
  icases Hs.1 $$ HF with ⟨Ho, HPr, HR⟩
  imod Hl $$ %Dl %Dn %S %X Hlc HK Hlast Ho HPr Hh with ⟨HK, Hlast, Ho, HPr⟩
  imodintro
  iframe HK Hlast
  iapply Hs.2
  iframe Ho HPr HR

/-- A sync changes only the fallback slot. The private certificate is
framed, even if the caller's output has no information about the index. -/
theorem cmtLast_sync (KB : Data → Data → IProp GF) (Out Last : Data → IProp GF)
    (Dl Dn : Data) (E : CoPset) [Timeless (KB Dl Dn)] :
    kbSyncI KB Out ∗ ▷ KB Dl Dn ∗ ▷ Last Dn ={E}=∗ KB Dn Dn ∗ ▷ Last Dn ∗ □ Out Dn := by
  unfold kbSyncI
  iintro ⟨#H, >HK, Hl⟩
  imod H $$ %Dl %Dn HK with ⟨HK, #Ho⟩
  imodintro
  iframe HK Hl Ho

open Classical in
/-- (I-L; lead 12) `certK_step` at `Pr`. -/
theorem certKR_step (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (F : IProp GF) (KB : Data → Data → IProp GF) (Dl Dn S : Data) {Hk : Data → IProp GF} :
    kbCmtLawR (GF := GF) γ P W Pk Pr KB Hk ∗ certKR γ P W Pk Pr F S Hk ∗ KB Dl Dn ∗ F
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB (if S = Dn then Dl else Dn) S ∗ F := by
  iintro ⟨#Hl, Hc, HK, HF⟩
  unfold certKR
  icases Hc with ⟨%X, %R, %Hs, #HHk⟩
  ihave HF := Hs.1 $$ HF
  icases HF with ⟨Ho, HPr, HR⟩
  iunfold kbCmtLawR at Hl
  icases Hl with #Hl
  imod Hl $$ %Dl %Dn %S %X HK Ho HPr HHk with ⟨HK, Ho, HPr⟩
  imodintro
  iframe HK
  iapply Hs.2
  iframe

/-- At `Pr` true, `certK`'s input is `certKR`'s. -/
theorem certKR_true (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (S : Data)
    {Hk : Data → IProp GF} :
    certK (GF := GF) γ P W Pk F S Hk ⊢ certKR γ P W Pk (fun _ => iprop(True)) F S Hk := by
  unfold certK certKR
  iintro ⟨%X, %R, %Hs, #HHk⟩
  iexists X, R
  iframe HHk
  ipureintro
  constructor
  · refine Hs.1.trans ?_
    iintro ⟨Ho, HR⟩
    iframe Ho HR
  · refine (?_ : _ ⊢ obsInX γ P W Pk S X ∗ R).trans Hs.2
    iintro ⟨Ho, -, HR⟩
    iframe Ho HR

/-- (D11 (b)) **A commit point's certificate input in the mode `md`, at the held resource `Pkh` and `Pr`**. -/
def cmtCertR (γ : BNames) (P : BParams) (W Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (F : IProp GF)
    (Dn S : Data) (md : BMode hlc GF) (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(True)
  | .crash _ _ _ _ _ _ _ _ _ _ => certKR γ P W Pkh Pr F S Hk

/-- (K-15) **What the opener's fresh-names update gives beyond `W γ ∗ Pk γ ∗ K γ`, in the mode `md`**: nothing in
plain mode, the client's one-update commit law at the backend's names in crash mode (`kbCmtLaw`, lead 12; `cmtInvKc`
keeps it). -/
def kbIcM (P : BParams) (W Pk : BNames → IProp GF) (md : BMode hlc GF) (γ : BNames) (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(emp)
  | .crash _ KB _ _ _ _ _ _ _ _ => kbCmtLaw γ P (W γ) (Pk γ) KB Hk

/-- (backend-il item (i), ledger 2026-12-12 "the backend opener at a caller's `Pr` and `Hk`"; I-B, I-L) **What the
opener's fresh-names update gives beyond `W γ ∗ Pk γ ∗ K γ`, at the lock's view-indexed resource `Pr` and the hook's
certificate `Hk`**: nothing in plain mode; in crash mode the private commit row `Last` seeded at the opened data `D`
with its law (`cmtLastLawR`, what `cmt_alloc_crash_last` installs; the server's is `srvFloor_seed`'s). -/
def kbIcMR (P : BParams) (W Pk : BNames → IProp GF) (md : BMode hlc GF) (γ : BNames) (D : Data)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) : IProp GF :=
  match md with
  | .plain => iprop(emp)
  | .crash _ KB _ _ _ _ _ _ _ _ => iprop(∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗ Last D ∗
      □ (⌜∃ path : GoString, γ.db.ns = dbNs path⌝ -∗ cmtLastLawRLC γ P (W γ) (Pk γ) Pr KB Hk Last))

/-- The crash opener provides its commit law for the state after the hook.
The mutex and the crash record still use the idle predicate. -/
def kbIcMRH (P : BParams) (W _Pk Pkh : BNames → IProp GF) (md : BMode hlc GF) (γ : BNames) (D : Data)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) : IProp GF :=
  kbIcMR P W Pkh md γ D Pr Hk

/-- (backend-il item (i)) `kbIcM`'s law gives `kbIcMR` at every `Pr`, with the trivial private row. -/
theorem kbIcM_R (P : BParams) (W Pk : BNames → IProp GF) (md : BMode hlc GF) (γ : BNames) (D : Data)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    kbIcM (GF := GF) P W Pk md γ Hk ⊢ kbIcMR P W Pk md γ D Pr Hk := by
  cases md with
  | plain => exact .rfl
  | crash i0 KB IC Out gic gout γt _ _ _ =>
    simp only [kbIcM, kbIcMR]
    iintro #Hl
    iexists (fun _ : Data => (iprop(True) : IProp GF))
    isplitr
    · ipureintro; intro D; infer_instance
    isplitr
    · itrivial
    iintro !> -
    iapply cmtLastLawRLC_of_cmtLastLawR
    iapply cmtLastLawR_of_kbCmtLawR
    iapply kbCmtLawR_of
    iexact Hl

/-- (K-15) **A commit point's certificate input in the mode `md`**: nothing in plain mode, `certK` in crash mode, at
the committed data `Dn` the commit starts from (d6 (3b)). -/
def cmtCert (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (Dn S : Data) (md : BMode hlc GF)
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(True)
  | .crash _ _ _ _ _ _ _ _ _ _ => certK γ P W Pk F S Hk

/-- (d6 (3b), 2026-12-07) **The data `D` synced, as the backend's mode says** (persistent): nothing at the plain tag;
the client's output `Out D` in crash mode (`kbSyncI`), at the output saved at the tag's `gout`. -/
def bSynced (γ : BNames) (D : Data) : IProp GF :=
  iprop(bModeTag γ none ∨ ∃ (gout : GName) (Out : Data → IProp GF),
    bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗ □ Out D)

instance bSynced_persistent (γ : BNames) (D : Data) : Persistent (bSynced (GF := GF) γ D) := by
  unfold bSynced; infer_instance

/-- **What a stopping commit hands out at the mode tag `t`** (G1 (β): the tag, not the mode): the commit invariant's half at the closed data
(plain: `Close` closes bbolt with it), or the record's token (crash: the record stays in the invariant, `Close`
reaches it there with the token, `recTok`). -/
def stopOutM (γ : BNames) : Option Fs.Ino → Data → IProp GF
  | none, S => dbHalf γ.db S
  | some _, _ => recTok γ

/-- (G1) **What the stopped batch transaction gives up, in the mode `md`** (`bDBOutG` at `plain`). -/
def bDBOutGM (γ : BNames) (P : BParams) (t : Option Fs.Ino) : IProp GF :=
  bDBOutGX γ P (stopOutM γ t)

/-- (G1) **What `CommitAndStop` gives up, in the mode `md`** (`bDBOut` at `plain`). -/
def bDBOutM (γ : BNames) (P : BParams) (W Pk : IProp GF) (t : Option Fs.Ino) : IProp GF :=
  iprop(bDBOutGM γ P t ∗ W ∗ Pk)

/-- At the plain tag, `bDBOutM` is `bDBOut`. -/
theorem bDBOutM_none (γ : BNames) (P : BParams) (W Pk : IProp GF) :
    bDBOutM (hlc := hlc) (GF := GF) γ P W Pk none = bDBOut γ P W Pk := rfl

/-- `b` is a backend with parameters `P`, ghost names `γ`, the client's batch-lock resources
`W` (the lock holder's) and `Pk` (the hooks') (persistent). (Sweep repairs 1, B4, 2026-11-07) With
`ETCD_VERIFY` off (`EtcdVerifyOff`): what its batch transaction's lock checks
(`ValidateCalledInsideApply` and the others) take; from the opener's precondition. -/
def isBackendX (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (C : IProp GF) : IProp GF :=
  iprop(□ ∃ (t rt tm db lg : Loc) (h : GoInterface),
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗
    rtmuOf (baseOf rt) ↦□ tm ∗ hooksSpec γ P Pk b t h ∗
    sync.isMutex γ.mu (muOf t) (batchFree γ P W Pk b t) ∗
    sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    (∃ γm, sync.isMutex γm (cmuOf b) (cacheRes γ P b)) ∗ cacheInv γ ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γ.db b) ∗
    bDB γ db ∗ ⌜P.Wf⌝ ∗
    -- (2026-11-04, R2b-3c) the database and its file
    (∃ path : GoString, bFile γ path ∗ dbFile db γ.db path ∗ defragMuOk γ P b ∗ defragFldOk γ b) ∗
    -- (sweep repairs 1, B4) `ETCD_VERIFY` off
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    -- (I-B; D67 step 1b) the client's law of the committed hook keys
    hkcLaw γ P W Pk ∗
    -- (backend-snapshot B1) the commit invariant
    C)

instance isBackendX_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (C : IProp GF) :
    Persistent (isBackendX γ P W Pk b C) := by
  unfold isBackendX; infer_instance

/-- `b` is a backend with parameters `P`, ghost names `γ`, the client's batch-lock resources
`W` (the lock holder's) and `Pk` (the hooks') (persistent): `isBackendX` at the (plain) commit invariant.
(G1, 2026-11-28: the text moved to `isBackendX`, whose last conjunct is the commit invariant `C`, so that the
crash mode is the same predicate at `cmtInvKc`: the mode `md`, default `plain`.) -/
def isBackend0 (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) : IProp GF :=
  isBackendX γ P W Pk b iprop(∃ md : BMode hlc GF, cmtInvM γ P W Pk md ∗ bModeTag γ md.tagOf)

/-- (D11 probe, WIP, 2026-12-11; F1 of `d4-hsc-4d`, E OK #92 7623537987) **`isBackendX` with the hooks' held
resource**: the held resource `Pkh` and the give-back resource `Sv` under the same existential as the hooks'
contract (`hooksSpecH … Pkh Sv`), the give-back `Sv -∗ Pkh -∗ Pk`, and the commit invariant at `Pkh` (`C Pkh`).
The certificate law (`kbIcLaw`, in `cmtInvKcH`) is then applied only at a commit point's frame after the
pre-commit hook of the same lock session: I-L's commit-time consequence (design REPORT-v2 §2, "Consequence, I-B";
Go: `unsafeCommit`, batch_tx.go:381-400). -/
def isBackendXH (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (Pr : GMap GoString BktData → IProp GF)
    (C : IProp GF → (Data → IProp GF) → IProp GF) : IProp GF :=
  iprop(□ ∃ (t rt tm db lg : Loc) (h : GoInterface) (Pkh Sv : IProp GF) (Hk : Data → IProp GF),
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗
    rtmuOf (baseOf rt) ↦□ tm ∗ hooksSpecH γ P Pk Pkh Sv b t h Pr Hk ∗ □ (Sv -∗ Pkh -∗ Pk) ∗
    sync.isMutex γ.mu (muOf t) (batchFree γ P W Pk b t Pr) ∗
    sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    (∃ γm, sync.isMutex γm (cmuOf b) (cacheRes γ P b)) ∗ cacheInv γ ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γ.db b) ∗
    bDB γ db ∗ ⌜P.Wf⌝ ∗
    (∃ path : GoString, bFile γ path ∗ dbFile db γ.db path ∗ defragMuOk γ P b ∗ defragFldOk γ b) ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    -- (I-B; D67 step 1b) the client's law of the committed hook keys
    hkcLaw γ P W Pk ∗
    C Pkh Hk)

instance isBackendXH_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF)
    (C : IProp GF → (Data → IProp GF) → IProp GF) : Persistent (isBackendXH γ P W Pk b Pr C) := by
  unfold isBackendXH; infer_instance

/-- `b` is a backend (D11 probe: F1's text, the commit invariant at the hooks' held resource). -/
def isBackend (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  isBackendXH γ P W Pk b Pr
    (fun Pkh Hk => iprop(∃ md : BMode hlc GF, cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf))

instance isBackend_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isBackend γ P W Pk b Pr) := by
  unfold isBackend isBackendXH; infer_instance

/-- (D11 (b) layer 2, fix S; ledger 2026-12-11, "the backend's commit chain") **`isBackend` at named held resources**
`Pkh Sv`: `isBackend`'s text with its hooks' held resource and give-back resource fixed instead of existential. A
commit's request served by the hooks (`commitReqD … Pkh Sv`) names them, so the specs that take a request take
the backend at them (`isBackendS_isBackend`, `isBackend_S`). -/
def isBackendS (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∃ (t rt tm db lg : Loc) (h : GoInterface),
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗
    rtmuOf (baseOf rt) ↦□ tm ∗ hooksSpecH γ P Pk Pkh Sv b t h Pr Hk ∗ □ (Sv -∗ Pkh -∗ Pk) ∗
    sync.isMutex γ.mu (muOf t) (batchFree γ P W Pk b t Pr) ∗
    sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    (∃ γm, sync.isMutex γm (cmuOf b) (cacheRes γ P b)) ∗ cacheInv γ ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γ.db b) ∗
    bDB γ db ∗ ⌜P.Wf⌝ ∗
    (∃ path : GoString, bFile γ path ∗ dbFile db γ.db path ∗ defragMuOk γ P b ∗ defragFldOk γ b) ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    hkcLaw γ P W Pk ∗
    (∃ md : BMode hlc GF, cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf))

instance isBackendS_persistent (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (isBackendS γ P W Pk Pkh Sv b Pr Hk) := by
  unfold isBackendS; infer_instance

/-- The backend at named held resources is a backend. -/
theorem isBackendS_isBackend (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) {Hk : Data → IProp GF} :
    isBackendS (hlc := hlc) (GF := GF) γ P W Pk Pkh Sv b Pr Hk ⊢ isBackend γ P W Pk b Pr := by
  iintro #Hb
  unfold isBackendS at *
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12,
    #H13, #H14, #H15, #H16, #H17, #H18, %H19, #H20, %H21, #Hhkc, #H22⟩
  iintro !>
  iexists t, rt, tm, db, lg, h, Pkh, Sv, Hk
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H20 Hhkc H22
  isplitr
  · ipureintro; exact H19
  ipureintro; exact H21

/-- A backend is one at some named held resources. -/
theorem isBackend_S (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend (hlc := hlc) (GF := GF) γ P W Pk b Pr ⊢
      ∃ (Pkh Sv : IProp GF) (Hk : Data → IProp GF), isBackendS γ P W Pk Pkh Sv b Pr Hk := by
  iintro #Hb
  unfold isBackend isBackendXH at *
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %Hk, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11,
    #H12, #H13, #H14, #H15, #H16, #H17, #H18, %H19, #H20, %H21, #Hhkc, #H22⟩
  iexists Pkh, Sv, Hk
  unfold isBackendS
  iintro !>
  iexists t, rt, tm, db, lg, h
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H20 Hhkc H22
  isplitr
  · ipureintro; exact H19
  ipureintro; exact H21

/-- (#92 landing 2a-bis, B1) **`b.defragMu` guards `defragRes`**: `isBackendS`'s file conjunct's `defragMuOk`. -/
theorem isBackendS_defragMuOk (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    isBackendS (hlc := hlc) (GF := GF) γ P W Pk Pkh Sv b Pr Hk ⊢ defragMuOk γ P b := by
  iintro #Hb
  unfold isBackendS
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%path, -, -, #Hm, -⟩, -⟩
  iexact Hm

/-- (#92 landing 2a-bis, B1) `isBackend_defragMuOk`: `isBackend`'s. -/
theorem isBackend_defragMuOk (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) :
    isBackend (hlc := hlc) (GF := GF) γ P W Pk b Pr ⊢ defragMuOk γ P b := by
  iintro #Hb
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %Hk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, ⟨%path, -, -, #Hm, -⟩, -⟩
  iexact Hm

/-- (#92 landing 2a-bis, B4 (b)) **The fields the defragmentation reads**: `isBackendS`'s file conjunct's
`defragFldOk`. -/
theorem isBackendS_defragFldOk (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    isBackendS (hlc := hlc) (GF := GF) γ P W Pk Pkh Sv b Pr Hk ⊢ defragFldOk γ b := by
  iintro #Hb
  unfold isBackendS
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%path, -, -, -, #Hm⟩, -⟩
  iexact Hm

/-- (#92 landing 2a-bis, B4 (b)) `isBackend_defragFldOk`: `isBackend`'s. -/
theorem isBackend_defragFldOk (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) :
    isBackend (hlc := hlc) (GF := GF) γ P W Pk b Pr ⊢ defragFldOk γ b := by
  iintro #Hb
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %Hk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, ⟨%path, -, -, -, #Hm⟩, -⟩
  iexact Hm

instance isBackend0_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) :
    Persistent (isBackend0 γ P W Pk b) := by
  unfold isBackend0 isBackendX; infer_instance

/-- (D11 probe) **Today's text gives the new one** at `Pkh := Pk`, `Sv := True`, the give-back `fun _ => id`. -/
theorem isBackend_H (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) :
    isBackend0 (hlc := hlc) (GF := GF) γ P W Pk b ⊢ isBackend γ P W Pk b := by
  iintro #Hb
  unfold isBackend0 isBackendX at *
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hh, #H9, #H10, #H11,
    #H12, #H13, #H14, #H15, #H16, %H17, #H18, %H19, #Hhkc, ⟨%md, #Hc, #Ht⟩⟩
  ihave #HhH := hooksSpecH_of_hooksSpec γ P Pk b t h $$ Hh
  iintro !>
  iexists t, rt, tm, db, lg, h, Pk, iprop(True), (fun _ => iprop(True))
  iframe H1 H2 H3 H4 H5 H6 H7 H8 HhH H9 H10 H11 H12 H13 H14 H15 H16 H18 Hhkc
  isplitr
  · iintro !> - HPk; iexact HPk
  isplitr
  · ipureintro; exact H17
  isplitr
  · ipureintro; exact H19
  iexists md
  iframe Ht
  iapply cmtInvMH_Pk
  iexact Hc

/-- (#89 step 1, 2026-12-10) **A backend's metrics invariant** (`metricsInv`, what `Size` reads). -/
theorem metricsInv_of_isBackend (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend γ P W Pk b Pr ⊢ metricsInv b := by
  iintro #Hb
  iunfold isBackend at Hb
  iunfold isBackendXH at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %Hk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hm, -⟩
  iexact Hm

/-- (Sweep repairs 1, B4) **A backend's `ETCD_VERIFY` off** (what the lock checks and
`VerifyBackendConsistency` take). -/
theorem isBackend_etcdVerifyOff (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend γ P W Pk b Pr ⊢ ⌜EtcdVerifyOff (GF := GF)⌝ := by
  iintro #Hb
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %Hk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hv, -⟩
  ipureintro; exact Hv

/-- (G1) **A backend's commit invariant in its mode**, and its database's namespace (`isBackend_cmtInv`'s). -/
theorem isBackendX_cmtInv (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (C : IProp GF) :
    isBackendX γ P W Pk b C ⊢ C ∗ ∃ path : GoString, ⌜γ.db.ns = dbNs path⌝ := by
  iintro #Hb
  unfold isBackendX
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, ⟨%path, -, #Hf, -⟩, -, -, #Hc⟩
  iframe Hc
  iexists path
  unfold dbFile
  iexact Hf

/-- (G1 (β)) **A backend's commit invariant, in its (hidden) mode with that mode's tag**, and its database's
namespace. -/
theorem isBackend_cmtInvE (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend γ P W Pk b Pr ⊢
      (∃ (Pkh : IProp GF) (Hk : Data → IProp GF) (md : BMode hlc GF), cmtInvMH γ P W Pk Pkh Pr md Hk ∗
        bModeTag γ md.tagOf) ∗
      ∃ path : GoString, ⌜γ.db.ns = dbNs path⌝ := by
  iintro #Hb
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %Hk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%path, -, #Hf, -⟩, -, -, #Hc⟩
  isplitr
  · iexists Pkh, Hk
    iexact Hc
  iexists path
  unfold dbFile
  iexact Hf

/-- (D11 (b) layer 2) **What a commit reads of the backend at named held resources**: the hooks' contract at
`Pkh Sv`, the give-back, the commit invariant at `Pkh` and `Pr` in its mode with the tag, and the database's
namespace. -/
theorem isBackendS_cmt (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF) {Hk : Data → IProp GF} :
    isBackendS (hlc := hlc) (GF := GF) γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ⊢
      ∃ h : GoInterface, bF go!"hooks" b ↦□ h ∗ hooksSpecH γ P Pk Pkh Sv b t h Pr Hk ∗ □ (Sv -∗ Pkh -∗ Pk) ∗
        (∃ md : BMode hlc GF, cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf) ∗
        ∃ path : GoString, ⌜γ.db.ns = dbNs path⌝ := by
  iintro ⟨#Hb, #Ht⟩
  unfold isBackendS
  icases Hb with ⟨%t', %rt, %tm, %db, %lg, %h, #Ht', -, -, -, -, #Hh, -, -, #Hhs, #Hgb, -, -, -, -, -, -, -, -, -,
    ⟨%path, -, #Hf, -⟩, -, -, #Hc⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  iexists h
  iframe Hh Hhs Hgb Hc
  iexists path
  unfold dbFile
  iexact Hf

/-- (I-B; D67 step 1b) **A backend's client law of the committed hook keys** (`hkcLaw`), with its database's
namespace (the law's mask is within the commit point's, `hkcMask_sub`). -/
theorem isBackendS_hkcLaw (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) {Hk : Data → IProp GF} :
    isBackendS (hlc := hlc) (GF := GF) γ P W Pk Pkh Sv b Pr Hk ⊢ hkcLaw γ P W Pk := by
  iintro #Hb
  unfold isBackendS
  icases Hb with ⟨%t', %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, #Hl, -⟩
  iexact Hl

/-! ## Readers -/

/-- The bytes a read returns: from the read buffer (read-only for good), or from bbolt's read
transaction `rtx` (valid while it is open). -/
def rdB (γd : DBNames) (rtx : Loc) (s : GoSlice) (b : GoString) : IProp GF :=
  iprop(s ↦*□ b ∨ txBytes rtx γd s b)

instance rdB_persistent (γd : DBNames) (rtx : Loc) (s : GoSlice) (b : GoString) :
    Persistent (rdB (GF := GF) γd rtx s b) := by
  unfold rdB; infer_instance

/-- The slices a read returns are `rdB`. -/
def rdSlices (γd : DBNames) (rtx : Loc) (ss : List GoSlice) (bs : List GoString) : IProp GF :=
  iprop(⌜ss.length = bs.length⌝ ∗ [∗list] x ∈ ss.zip bs, rdB γd rtx x.1 x.2)

/-- The two slices a read returns, owned, of the entries' keys and values. -/
def kvsOutRd (γd : DBNames) (rtx : Loc) (keys vals : GoSlice) (res : List Ent) : IProp GF :=
  iprop(∃ (ks vs : List GoSlice), keys ↦* ks ∗ ownSliceCap GoSlice keys (DFrac.own 1) ∗
    vals ↦* vs ∗ ownSliceCap GoSlice vals (DFrac.own 1) ∗
    rdSlices γd rtx ks (res.map Prod.fst) ∗ rdSlices γd rtx vs (res.map Prod.snd))

/-- A reader's tokens, beside `readTx.mu`'s slot: a slot of `txMu` and a reader's budget
token (a `ConcurrentReadTx` keeps them until its `RUnlock`). -/
def crTok (γ : BNames) (b : Loc) : IProp GF :=
  iprop(∃ (rt tm : Loc), bF go!"readTx" b ↦□ rt ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    sync.ownRWMutex tm (fun q => tmTok γ q) ∗ ownToks γ.rdt 1)

/-- Both pools lend reader slots of the same backend mutex. -/
def bmNs : Namespace := nroot .@ "backend_mu_readers"

def bmPool (γ : BNames) (b : Loc) (k : Nat) : IProp GF :=
  iprop(∃ g : GName, threadPool.isThreadPoolL bmNs k g
    (sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b)))

instance bmPool_persistent (γ : BNames) (b : Loc) (k : Nat) :
    Persistent (bmPool (GF := GF) γ b k) := by
  unfold bmPool; infer_instance

/-- Defrag can return level zero before beginning its read transaction.
Snapshot holds the lock through Begin and borrows at level one so that
level zero is available for bbolt. Each pool owns disjoint physical slots. -/
def bmSlot (γ : BNames) (b : Loc) : IProp GF :=
  iprop(bmPool γ b 0 ∗ bmPool γ b 1)

instance bmSlot_persistent (γ : BNames) (b : Loc) :
    Persistent (bmSlot (GF := GF) γ b) := by
  unfold bmSlot; infer_instance

/-- A reader's token contains its slot of `readTx.mu`, `crTok` and the
handles for borrowing a read slot of `b.mu`. -/
def rdTok (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(∃ rt : Loc, bF go!"readTx" b ↦□ rt ∗ sync.ownRWMutex (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    crTok γ b ∗ bmSlot γ b)

/-- What `baseReadTx.UnsafeRange` needs of its receiver `base` (a shared or a concurrent read
transaction): its read buffer at `dq` (writable buffers unless read-only for good, a
concurrent one's copy), its bbolt transaction `rtx` (open: `txLive` at `q`) over
the readers' state `rv`, its buckets map with the interval's invariant, `txMu` and a slot of it.
-/
def baseRd (γ : BNames) (P : BParams) (base : Loc) (dq : DFrac) (rtx : Loc) (nm : DBNames) (rv : RView) (q : Qp) :
    IProp GF :=
  iprop(∃ (m : GoMap) (Pb : BksPhys) (cm : GoMap) (tm : Loc),
    rbAt (rbufOf base) dq m Pb rv.2 ∗ rtxOf base ↦{dq} rtx ∗ rbktOf base ↦{dq} cm ∗
    rtmuOf base ↦□ tm ∗ sync.ownRWMutex tm (fun q => tmTok γ q) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    txLive rtx nm q (bbolt.TxView.ro rv.1) ∗ □ intvInv γ P rtx nm cm rv.1 ∗
    ⌜rv.2.Wf ∧ idsOk P rv.2.bks ∧ P.Wf ∧ (dq = DFrac.discard ∨ bksOk Pb rv.2.bks)⌝)

/-- A `ConcurrentReadTx` at `crt` (until its `RUnlock`): its fields (its copy of the read
buffer read-only for good), its share of the interval, its slot of `txMu`, over the readers' state
`rv` (the interval's committed data and the copy) and bbolt's transaction `rtx`. -/
def crtSnap (γ : BNames) (P : BParams) (b crt : Loc) (rtx : Loc) (nm : DBNames) (rv : RView) : IProp GF :=
  iprop(∃ (m : GoMap) (Pb : BksPhys) (cm : GoMap) (tm wg : Loc) (γw γo γt : GName) (k : Nat)
      (q : Qp) (rt : Loc),
    bF go!"readTx" b ↦□ rt ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    rbAt (rbufOf (cbaseOf crt)) DFrac.discard m Pb rv.2 ∗ rtxOf (cbaseOf crt) ↦□ rtx ∗
    rbktOf (cbaseOf crt) ↦□ cm ∗ rtmuOf (cbaseOf crt) ↦□ tm ∗ rwgOf (cbaseOf crt) ↦□ wg ∗
    sync.ownRWMutex tm (fun q => tmTok γ q) ∗ sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    rdShare γ rtx nm rv.1 γo k q ∗ □ intvInv γ P rtx nm cm rv.1 ∗
    □ wgInv γ rtx nm rv.1 wg γw γo γt ∗ ⌜rv.2.Wf ∧ idsOk P rv.2.bks ∧ P.Wf⌝)

/-- The shared read transaction held (`ReadTx().RLock()`), over the readers' state `rv` and
bbolt's transaction `rtx`, **its interval live** (the transaction not nil: the backend-auth-split
stage's decision 1, 2026-11-01). `RLock` takes an open share to know the backend has not stopped
(a stopped interval's transaction is nil, `rtIntv`) and gives it back; from then on the interval
stays live until `RUnlock`, since the stop's commit (`CommitAndStop` → `commit`) takes
`readTx.Lock()`, which waits for every reader. So a read in progress needs no open share of its
own (`UnsafeRange`, `rtHeldF_lend'`, `rtHeldF_read'`). -/
def rtHeldN (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (nm : DBNames) (rv : RView) : IProp GF :=
  iprop(∃ (rt : Loc) (rd : RdSt) (H : GMap (w64 × Nat) RView) (L : VData), bF go!"readTx" b ↦□ rt ∗
    sync.ownRWMutexRLocked (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    rtResAt γ P rt sync.rfrac rd rv H (L := L) ∗ ⌜rd.rtx = rtx ∧ rtx ≠ Loc.null ∧ rd.nm = nm⌝ ∗
    iprop(crTok γ b ∗ bmSlot γ b))

/-- The shared read transaction held with the share `p` of bbolt's transaction (`rtHeld` holds
`sync.rfrac.half`; a part lent to another reader of the same snapshot, `rtHeld_lend`: the restore
plan's R5b), its interval live (`rtHeld`). -/
def rtHeldFN (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (nm : DBNames) (rv : RView) (p : Qp) : IProp GF :=
  iprop(∃ (rt : Loc) (rd : RdSt) (H : GMap (w64 × Nat) RView) (L : VData), bF go!"readTx" b ↦□ rt ∗
    sync.ownRWMutexRLocked (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    rtResAt γ P rt sync.rfrac rd rv H p L ∗ ⌜rd.rtx = rtx ∧ rtx ≠ Loc.null ∧ rd.nm = nm⌝ ∗
    iprop(crTok γ b ∗ bmSlot γ b))

theorem rtHeldN_eq (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (nm : DBNames) (rv : RView) :
    rtHeldN (GF := GF) γ P b rtx nm rv = rtHeldFN γ P b rtx nm rv sync.rfrac.half := rfl

/-- (#92 landing 1) `rtHeldN` at the interval's names, whatever they are (`readTx.mu`'s ghost layout `γ.rd`, which
the reader's share holds, records them: `RdSt.nm`): what a client holds between `RLock` and `RUnlock`. -/
def rtHeld (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (rv : RView) : IProp GF :=
  iprop(∃ nm : DBNames, rtHeldN γ P b rtx nm rv)

/-- (#92 landing 1) `rtHeldFN` at the interval's names, whatever they are. -/
def rtHeldF (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (rv : RView) (p : Qp) : IProp GF :=
  iprop(∃ nm : DBNames, rtHeldFN γ P b rtx nm rv p)

theorem rtHeld_eq (γ : BNames) (P : BParams) (b : Loc) (rtx : Loc) (rv : RView) :
    rtHeld (GF := GF) γ P b rtx rv = rtHeldF γ P b rtx rv sync.rfrac.half := rfl

end preds

/-- The constructor makes as many reader tokens as there are slots of
`b.mu` past the batch transaction's slot. The tokens use this many slots
of `readTx.mu` directly and share the two pools of `b.mu` slots.
Irreducible to keep unification from expanding a billion-element list. -/
@[irreducible] def rdSlotsN : Nat := Int.toNat sync.rwmutex.actualMaxReaders - 1

theorem rdSlotsN_pos : 0 < rdSlotsN := by
  unfold rdSlotsN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide

theorem rdSlotsN_add_one : rdSlotsN + 1 = Int.toNat sync.rwmutex.actualMaxReaders := by
  unfold rdSlotsN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **The open share a reader's token carries** (D22 receiver epochs, S8d, W7, 2026-10-25; the
orchestrator's decision: the shares counted): half of the open token divided among the backend's
`nReaders` reader slots (`newPost`'s `rdTok`s), the other half the constructors' remainder. With
every reader's token and the remainder back, the whole open token is reassembled
(`bOpen_one_shares`), which the old backend's `Close` needs (`applySnapshot`). -/
def rdOpen : Qp :=
  Qp.divide_even (1 : Qp).half rdSlotsN (by have := rdSlotsN_pos; omega)

/-- `q` plus `n` shares `s`. -/
def qpRep (q s : Qp) : Nat → Qp
  | 0 => q
  | n + 1 => qpRep q s n + s

theorem qpRep_val (q s : Qp) : ∀ n : Nat, (qpRep q s n).val = q.val + n * s.val
  | 0 => by simp [qpRep]; grind
  | n + 1 => by
    simp only [qpRep, Qp.val_add, qpRep_val q s n]
    have : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by norm_cast
    rw [this]
    grind

/-- The open token at a sum is its parts. -/
theorem bOpen_add (γ : BNames) (p q : Qp) :
    bOpen (GF := GF) γ (p + q) ⊣⊢ bOpen γ p ∗ bOpen γ q := by
  unfold bOpen
  rw [Qp_half_add]
  have ho := (dghostVar_fractional (GF := GF) γ.opn false).fractional p.half q.half
  have hc := (ghostVar_fractional (GF := GF) γ.cls ()).fractional p q
  constructor
  · iintro ⟨Ho, Hc⟩
    icases ho.1 $$ Ho with ⟨Ho1, Ho2⟩
    icases hc.1 $$ Hc with ⟨Hc1, Hc2⟩
    iframe
  · iintro ⟨⟨Ho1, Hc1⟩, Ho2, Hc2⟩
    isplitl [Ho1 Ho2]
    · iapply ho.2; iframe
    · iapply hc.2; iframe

/-- `q` and `n` shares `s` of the open token, as one share. -/
theorem bOpen_rep (γ : BNames) (q s : Qp) : ∀ n : Nat,
    bOpen (GF := GF) γ (qpRep q s n) ⊣⊢ bOpen γ q ∗ [∗list] _x ∈ List.replicate n (), bOpen γ s
  | 0 => by
    simp only [qpRep, List.replicate]
    constructor
    · iintro H; iframe H; iapply BigSepL.bigSepL_nil.2; itrivial
    · iintro ⟨H, -⟩; iexact H
  | n + 1 => by
    simp only [qpRep, List.replicate]
    refine (bOpen_add (GF := GF) (hG := hG) γ _ s).trans ?_
    constructor
    · iintro ⟨H, Hs⟩
      icases (bOpen_rep γ q s n).1 $$ H with ⟨Hq, Hr⟩
      iframe Hq
      iapply BigSepL.bigSepL_cons.2
      iframe Hs Hr
    · iintro ⟨Hq, Hr⟩
      icases BigSepL.bigSepL_cons.1 $$ Hr with ⟨Hs, Hr⟩
      iframe Hs
      iapply (bOpen_rep γ q s n).2
      iframe Hq Hr

/-- **The whole open token is the constructors' half and every reader's share** (W7). -/
theorem bOpen_one_shares (γ : BNames) :
    bOpen (GF := GF) γ 1 ⊣⊢ bOpen γ (1 : Qp).half ∗
      [∗list] _x ∈ List.replicate rdSlotsN (), bOpen γ rdOpen := by
  have h : qpRep (1 : Qp).half rdOpen rdSlotsN = 1 := by
    apply Subtype.ext
    rw [qpRep_val]
    have := rdSlotsN_pos
    have hN : ((rdSlotsN : Nat) : Rat) ≠ 0 := by
      exact_mod_cast (show rdSlotsN ≠ 0 by omega)
    simp only [rdOpen, Qp.val_divide_even, Qp.val_half, Qp.val_one]
    grind
  have hr := bOpen_rep (GF := GF) (hG := hG) γ (1 : Qp).half rdOpen rdSlotsN
  rw [h] at hr
  exact hr

end shares

end backend
end EtcdGrove
end Perennial
