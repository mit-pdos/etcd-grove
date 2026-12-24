/-
`client/v3/leasing`'s leasing KV (`kv.go`, `txn.go`): the vocabulary of their specs. Lean-first
(no Rocq counterpart). See `decisions.md`, "Leasing: nested transactions, owned responses,
`isLeasingKV`".

**The leasing KV** (`isLeasingKV lkv γ pfx`, persistent): its immutable fields (`cl`, `kv`,
`pfx`, `ctx`, `cancel`, `sessionOpts`), the client contracts on `lkv.kv` at the whole keyspace
(prefix `[]`: the leasing KV's data keys and lease keys are anywhere): gets (`isEtcdKV`), `Do` of
a get (`isEtcdDoKV`), the transactions leasing sends (`leasingTxn`, `InvLeasingShapes.lean`), with
nested operations and owned responses (`isEtcdTxnKVOn`), those leasing sends of its own (`leasingOwn`);
what the monitors (unit 5) use of the client (`isLeasingClient`: its range watcher, its leases, a
session client); its context (a `*cancelCtx`); the lease cache `lkv.leases` (`isLeaseCache`) with
the KV's part of the cache's lock invariant (`leasingX`); and the wait group `lkv.wg`
(`leasingWgInv`), and the **pool of the cache's reader slots** (`threadPool.isThreadPoolL` at level 1,
`notes/bounds-plan.md`, B2): every reader slot of `lkv.leases.mu`, from which a thread borrows one
with its thread token's level 1 (the exported methods do, at entry; level 0 stays with the thread,
for the client's calls: decision 1b, 2026-11-24) and gives it back. `pfx` is not empty (a lease key `pfx ++ k` is never its data key `k`).

**The KV's part of the cache's lock** (`leasingX lkv γ st q`, fractional, under `lkv.leases.mu`):
the fields `session` and `sessionc`; the **log of the cache's states** (`γ.log`, a monotone list
whose last element is the current state `st`: every writer appends its new state, so a spec can say
"the cache went from `st` to `f st`", `leasingStep`); the session's readiness (a monotone counter,
`1` once `session` was set: it is never nil again, `sessionReady`); the session, if set, is a
session (`isSession`) and the entries map was made (`leaseCacheReady`); `sessionc` is a broadcast
channel whose close announces both. *Not* in it: "every entry's lease is the current session's" —
false of the code (`get` adds the entry of an acquisition after a session reset may have replaced
the session, see `notes/STATUS.md`); the entries' facts (`entryFacts`) are the cache's.

**A token per key** (`leasingToks γ K F`): the exclusive right to add to, or change, the cache's
entries of the keys in `K`, and what they say: `k`'s entry, if there is one, says `F k`. The monitors
evict without it (hence "if there is one"). Only the keys `γ.keys`, chosen at `NewKV`, have one: a
caller that shares a key among threads leaves it out, and is promised nothing about it.

**The wait group** (`leasingWgInv`, an invariant): as the cache's (`InvCache.lean`, `cacheWgInv`):
the counter is the running goroutines, `k` of them with a loan receipt of the reader-slot pool
deposited (`leasingWgRunning`: `get`'s lease monitors, each holding a slot borrowed for its life,
for which the pool holds a level-1 token, so `k < threadBound GF`, `threadPool.loansL_lt`), `d ≤ 2`
keeping their own thread token (`NewKV`'s session monitor
and `clearOldRevokes`), with at most one waiter (`Close`), which holds the whole "open" token
(`leasingOpen`): `get` adds to the wait group with a fraction of it.

**A transaction being built** (`ownTxnLeasing`): a `*txnLeasing`'s fields: the inner client builder
(`txn.Txn`, the builder state `B b`), its KV, context, and the comparisons and operations so far
(owned slices of comparisons with their operands set, `cmpSetAt`, and of plain operations a
transaction can run, `txnOpOf`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseEval
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingShapes
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseVal
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSession
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn
public import Proof.go_etcd_io.etcd.client.v3.CursorWatcher
public import Perennial.Proof.sync
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

/-! ## Ghost names -/

/-- The ghost names of a leasing KV: its cache's, the session's readiness, the log of the cache's
states, the wait group's, and the keys' tokens (`leasingToks`): `keys`, the keys that have one, is
chosen by `NewKV`'s caller. -/
structure LeasingNames where
  lc : LeaseCacheNames
  sess : GName
  log : GName
  wg : sync.WaitGroupNames
  wr : GName
  wo : GName
  wc : GName
  op : GName
  /-- The pool of the cache's reader slots (`threadPool`; `isLeasingKV`). -/
  rp : GName
  /-- The tokens' ghost map. -/
  km : GName
  /-- The keys that have a token. -/
  keys : List GoString

/-- The number of goroutines `NewKV` starts on the wait group keeping their own thread token (the
session monitor and `clearOldRevokes`). -/
def leasingWgOwedMax : Nat := 2

/-- The namespace of the leasing KV's `sync.WaitGroup`. -/
def leasingWgWGN : Namespace := nroot.@"leasingWaitGroup"

/-- The namespace of the wait-group counter invariant (`leasingWgInv`). -/
def leasingWgN : Namespace := nroot.@"leasingWgCounter"

/-- The namespace of the pool of the cache's reader slots (`isLeasingKV`). -/
def leasingPoolN : Namespace := nroot.@"leasingReaderPool"

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `&lkv.leases` -/
abbrev lkvLeases (lkv : Loc) : Loc := structFieldRef leasingKV go!"leases" lkv
/-- `&lkv.wg` -/
abbrev lkvWg (lkv : Loc) : Loc := structFieldRef leasingKV go!"wg" lkv

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

/-! ## The session and the log of the cache's states -/

/-- A session was set (persistent): `lkv.session` is not nil, for good. -/
def sessionReady (γ : LeasingNames) : IProp GF := monoNatLbOwn γ.sess 1

instance sessionReady_persistent (γ : LeasingNames) : Persistent (sessionReady (GF := GF) γ) := by
  unfold sessionReady; infer_instance

/-- The session's readiness counter for the `session` field `s`. -/
def sessN (s : Loc) : Nat := if s = null then 0 else 1

/-- What a set session gives (persistent): a session (`isSession`), and the entries map made. -/
def sessionOk (γ : LeasingNames) (s : Loc) : IProp GF :=
  if s = null then iprop(True)
  else iprop(∃ (γs : concurrency.SessionNames) (cl : Loc) (id : w64),
    concurrency.isSession s γs cl id ∗ leaseCacheReady γ.lc)

instance sessionOk_persistent (γ : LeasingNames) (s : Loc) : Persistent (sessionOk (GF := GF) γ s) := by
  unfold sessionOk; split <;> infer_instance

/-- What the close of `sessionc` announces: a session was set, and the entries map made. -/
def sessionReadyQ (γ : LeasingNames) : IProp GF := iprop(sessionReady γ ∗ leaseCacheReady γ.lc)

instance sessionReadyQ_persistent (γ : LeasingNames) : Persistent (sessionReadyQ (GF := GF) γ) := by
  unfold sessionReadyQ; infer_instance

/-- The `sessionc` channel: a broadcast channel (anyone may receive) announcing `sessionReadyQ`. -/
def sessioncOk (γ : LeasingNames) (sc : GoChan) : IProp GF :=
  iprop(∃ γch : ChanNames, ownBroadcastChan sc γch (sessionReadyQ γ) .Unknown)

instance sessioncOk_persistent (γ : LeasingNames) (sc : GoChan) :
    Persistent (sessioncOk (GF := GF) γ sc) := by
  unfold sessioncOk; infer_instance

/-- What the key's tokens hold agrees with the cache's state (`KeyOk`), for the keys that have one. -/
def TokMapOk (γ : LeasingNames) (st : LeaseCacheSt) (m : GMap GoString (Option LeaseVal)) : Prop :=
  ∀ k v, m !! k = some v → k ∈ γ.keys ∧ KeyOk st k v

/-- The body of `leasingX` for the fields' values: **half** of the `session` and `sessionc` fields
(`q.half`), the other half being the session monitor's (`sessionMonitor`), which reads `session`
without the lock (it is the only writer of both fields). -/
def leasingXBody (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt)
    (x : Loc × GoChan × List LeaseCacheSt × GMap GoString (Option LeaseVal)) (q : Qp) : IProp GF :=
  iprop(structFieldRef leasingKV go!"session" lkv ↦{DFrac.own q.half} x.1 ∗
    structFieldRef leasingKV go!"sessionc" lkv ↦{DFrac.own q.half} x.2.1 ∗
    monoListAuthOwn γ.log q x.2.2.1 ∗ ⌜x.2.2.1.getLast? = some st⌝ ∗
    monoNatAuthOwn γ.sess q (sessN x.1) ∗ □ sessionOk γ x.1 ∗ □ sessioncOk γ x.2.1 ∗
    ghostMapAuth γ.km q x.2.2.2 ∗ ⌜TokMapOk γ st x.2.2.2⌝)

/-- **The KV's part of the cache's lock invariant** (fraction `q`; see the module docstring). -/
def leasingX (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt) (q : Qp) : IProp GF :=
  iprop(∃ x : Loc × GoChan × List LeaseCacheSt × GMap GoString (Option LeaseVal), leasingXBody lkv γ st x q)

theorem leasingXBody_fractional (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt)
    (x : Loc × GoChan × List LeaseCacheSt × GMap GoString (Option LeaseVal)) :
    Fractional (leasingXBody (GF := GF) lkv γ st x) := by
  unfold leasingXBody
  haveI := typedPointsto_half_fractional (GF := GF) (structFieldRef leasingKV go!"session" lkv) x.1
  haveI := typedPointsto_half_fractional (GF := GF) (structFieldRef leasingKV go!"sessionc" lkv) x.2.1
  infer_instance

instance leasingX_fractional (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt) :
    Fractional (leasingX (GF := GF) lkv γ st) := by
  unfold leasingX
  exact fractional_exists_agree (leasingXBody lkv γ st) (leasingXBody_fractional lkv γ st)
    (fun x y q1 q2 => by
      obtain ⟨a, b, c, d⟩ := x
      obtain ⟨a', b', c', d'⟩ := y
      unfold leasingXBody
      simp only
      iintro ⟨⟨H1, H2, H3, -, -, -, -, H4, -⟩, ⟨H1', H2', H3', -, -, -, -, H4', -⟩⟩
      icombine H1 H1' gives % ⟨-, h1⟩
      icombine H2 H2' gives % ⟨-, h2⟩
      ihave %h3 := monoListAuthOwn_agree γ.log q1 q2 c c' $$ H3 H3'
      ihave %h4 := ghostMapAuth_agree γ.km q1 q2 d d' $$ H4 H4'
      ipureintro
      rw [h3.2, h4])

/-- **The tokens of the keys in `K`** (exclusive; see the module docstring): the cache's entry of
such a key `k`, if there is one, says `F k`, and nobody else adds or changes one. Nothing about a
key that has no token (not in `γ.keys`). -/
def leasingToks (γ : LeasingNames) (K : GoString → Bool) (F : GoString → Option LeaseVal) :
    IProp GF :=
  iprop([∗list] k ∈ γ.keys, if K k = true then k ↪[γ.km] F k else True)

/-- The caller has the tokens of the keys that the operations `os` write. -/
def ToksCover (γ : LeasingNames) (K : GoString → Bool) (os : List OpFull) : Prop :=
  ∀ k ∈ γ.keys, ∀ o ∈ os, opTouches k o → K k = true

/-- **What a commit of the operations `os`, at the header `hm` on the state `s`, leaves in the
tokens**: each key's entry is gone, or went through the operations; and the guard on each key that
an operation names held on `s`. -/
def ToksWrote (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool) (os : List OpFull)
    (hm : HdrM) (s : List EtcdKv) (F F' : GoString → Option LeaseVal) : Prop :=
  ∀ k ∈ γ.keys, K k = true → tokOps hm k os (F k) (F' k) ∧
    (∀ o ∈ os, opNames k o → keyGuarded pfx k (F k) s)

/-- The guard of the write of `k`, for a caller with `k`'s token. -/
def ToksGuard (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (k : GoString) (s : List EtcdKv) : Prop :=
  k ∈ γ.keys → K k = true → keyGuarded pfx k (F k) s

/-- The guards on the caller's keys that the operations `os` name, on the state `s`. -/
def ToksNamed (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool) (os : List OpFull)
    (F : GoString → Option LeaseVal) (s : List EtcdKv) : Prop :=
  ∀ k ∈ γ.keys, K k = true → ∀ o ∈ os, opNames k o → keyGuarded pfx k (F k) s

/-- **What a write that returned an error leaves in the tokens**: each key's entry as it was, or
gone (evicted: the write may have committed). -/
def ToksKept (γ : LeasingNames) (K : GoString → Bool) (F F' : GoString → Option LeaseVal) : Prop :=
  ∀ k ∈ γ.keys, K k = true → F' k = F k ∨ F' k = none

/-- **What a committed delete of the range `[b, e)` (or the key `b`), at the header `hm` on the
state `s`, leaves in the tokens**: outside the range, the entries as they were; in it, each entry is gone or caches its key as deleted at `hm`
(`LeaseVal.del`), or is as it was if the key did not exist. The guard on the key of a delete of one
key held. -/
def ToksDeleted (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool) (b e : GoString)
    (hm : HdrM) (s : List EtcdKv) (F F' : GoString → Option LeaseVal) : Prop :=
  ∀ k ∈ γ.keys, K k = true →
    (inRange b e k = false → F' k = F k) ∧
    (inRange b e k = true → F' k = none ∨
      ∃ w, F k = some w ∧ (F' k = some (w.del hm) ∨ (F' k = some w ∧ kvOf s k = none))) ∧
    (e = [] → k = b → keyGuarded pfx k (F k) s)

/-- What a reader of the cache learns of the state it read: it is in the log. -/
def leasingSeen (γ : LeasingNames) (st : LeaseCacheSt) : IProp GF :=
  iprop(∃ i : Nat, monoListIdxOwn γ.log i st)

/-- What a reader with tokens learns of the state it read: it is in the log, and its tokens hold of
it. -/
def leasingSeenT (γ : LeasingNames) (K : GoString → Bool) (F : GoString → Option LeaseVal)
    (st : LeaseCacheSt) : IProp GF :=
  iprop(leasingSeen γ st ∗ ⌜∀ k ∈ γ.keys, K k = true → KeyOk st k (F k)⌝)

/-- **A step of the cache** from `st` to `st'` (persistent): consecutive states of the log. -/
def leasingStep (γ : LeasingNames) (st st' : LeaseCacheSt) : IProp GF :=
  iprop(∃ i : Nat, monoListIdxOwn γ.log i st ∗ monoListIdxOwn γ.log (i + 1) st')

instance leasingStep_persistent (γ : LeasingNames) (st st' : LeaseCacheSt) :
    Persistent (leasingStep (GF := GF) γ st st') := by
  unfold leasingStep; infer_instance

/-! ## The wait group -/

/-- The "open" token, a fraction `q` of it: `get` (which may `Add(1)` to the wait group from zero)
needs a fraction, `Close` (which waits on it) all of it. -/
def leasingOpen (γ : LeasingNames) (q : Qp) : IProp GF := ghostVar γ.op q ()

/-- **The wait group's counter** (an invariant; see the module docstring and `cacheWgInv`). -/
def leasingWgInv (γ : LeasingNames) : IProp GF :=
  iprop(∃ (ctr : w32) (w k d : Nat), sync.ownWaitGroup γ.wg ctr ∗ sync.ownWaitGroupWaiters γ.wg w ∗
    ownTokAuth γ.wr k ∗ ownToks γ.rp k ∗
    ownTokAuth γ.wo d ∗ ownToks γ.wc d ∗ ownTokAuth γ.wc leasingWgOwedMax ∗
    ⌜0 ≤ sint.Z ctr⌝ ∗ ⌜sint.nat ctr = k + d⌝ ∗
    (⌜w = 0⌝ ∨ (⌜w = 1⌝ ∗ leasingOpen γ 1)))

instance leasingWgInv_timeless (γ : LeasingNames) : Timeless (leasingWgInv (GF := GF) γ) := by
  unfold leasingWgInv leasingOpen; infer_instance

/-- A goroutine started on the wait group with a loan receipt of the reader-slot pool deposited in
`leasingWgInv` (a lease monitor of `get`, which holds the borrowed slot): its `Done` returns the
receipt, which with the slot gives the pool back for the thread token it exits with. -/
def leasingWgRunning (γ : LeasingNames) : IProp GF := ownToks γ.wr 1

/-- A goroutine started on the wait group keeping its own thread token (`NewKV`'s two). -/
def leasingWgRunningOwed (γ : LeasingNames) : IProp GF := ownToks γ.wo 1

/-! ## The client and the leasing KV -/

/-- **What the monitors (unit 5) use of the client** `cl` (persistent): its `KV` field is `kv`, its
`Watcher` a range watcher of the whole keyspace that tells its position (`client.isCursorWatcher`), its `Lease` a lease client, and it is a session
client whose session options (`sessionOpts` `osl`) give a cancelable context.
The session options' context has no outgoing metadata (`metadata.outgoingCtxOkC`). -/
def isLeasingClient (cl : Loc) (kv : GoInterfaceOk) (osl : GoSlice) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.Client go!"KV" cl ↦□ GoInterface.ok kv ∗
    (∃ w : GoInterfaceOk, structFieldRef go_etcd_io.etcd.client.v3.Client go!"Watcher" cl ↦□
      GoInterface.ok w ∗ client.isCursorWatcher w []) ∗
    isEtcdLeaseClient cl ∗
    ∃ (cctx : GoInterface) (gs : List (concurrency.SessionOpts → concurrency.SessionOpts))
      (pctx : GoInterfaceOk) (pcs : context.ContextDesc (IProp GF)),
      concurrency.isEtcdSessionClient cl cctx ∗ concurrency.sessOptsAt osl gs ∗
      ⌜(concurrency.sessOptsFold gs (concurrency.SessionOpts.init cctx)).ctx = GoInterface.ok pctx⌝ ∗
      context.isContext pctx pcs ∗ context.isCancelCtxCtx pctx pcs ∗ metadata.outgoingCtxOkC pctx)

instance isLeasingClient_persistent (cl : Loc) (kv : GoInterfaceOk) (osl : GoSlice) :
    Persistent (isLeasingClient (GF := GF) cl kv osl) := by
  unfold isLeasingClient; infer_instance

/-- The lease cache of `lkv`, with the KV's part of the lock invariant (persistent). -/
abbrev lkvCache (lkv : Loc) (γ : LeasingNames) (pfx : GoString) : IProp GF :=
  isLeaseCache (lkvLeases lkv) γ.lc pfx (leasingX lkv γ)

/-- A reader slot of `lkv`'s cache (`RLock`). -/
abbrev lkvReader (lkv : Loc) (γ : LeasingNames) (pfx : GoString) : IProp GF :=
  leaseCacheReader (lkvLeases lkv) γ.lc pfx (leasingX lkv γ)

/-- **The leasing KV's prefix bound** (`NewKV`'s premise, kept in `isLeasingKV`): `2 ^ 26` bytes, so
that the prefixed key fits beside the user's key in leasing's requests ("Leasing's sizes"). -/
@[word_unfold] def leasingPfxMax : Nat := 2 ^ 26

/-- **The leasing KV** `lkv` of the lease prefix `pfx` (persistent; see the module docstring).
Its context has no outgoing metadata (`metadata.outgoingCtxOkC`). -/
def isLeasingKV (lkv : Loc) (γ : LeasingNames) (pfx : GoString) : IProp GF :=
  iprop(∃ (cl : Loc) (kv : GoInterfaceOk) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
      (cancel : GoFunc) (osl : GoSlice),
    ⌜pfx ≠ [] ∧ pfx.length ≤ 2 ^ 26⌝ ∗
    structFieldRef leasingKV go!"cl" lkv ↦□ cl ∗
    structFieldRef leasingKV go!"kv" lkv ↦□ GoInterface.ok kv ∗
    structFieldRef leasingKV go!"pfx" lkv ↦□ pfx ∗
    structFieldRef leasingKV go!"ctx" lkv ↦□ GoInterface.ok ctx ∗
    structFieldRef leasingKV go!"cancel" lkv ↦□ cancel ∗
    structFieldRef leasingKV go!"sessionOpts" lkv ↦□ osl ∗
    isEtcdKV kv [] ∗ isEtcdDoKV kv [] ∗ isEtcdTxnKVOn kv [] (leasing.leasingOwn pfx) ∗
    isLeasingClient cl kv osl ∗
    context.isContext ctx cs ∗ context.isCancelCtxCtx ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
    lkvCache lkv γ pfx ∗
    sync.isWaitGroup (lkvWg lkv) γ.wg leasingWgWGN ∗ inv leasingWgN (leasingWgInv γ) ∗
    threadPool.isThreadPoolL leasingPoolN 1 γ.rp (lkvReader lkv γ pfx) ∗
    ⌜threadBound GF + leasingWgOwedMax ≤ 2 ^ 31⌝)

set_option synthInstance.maxSize 512 in
instance isLeasingKV_persistent (lkv : Loc) (γ : LeasingNames) (pfx : GoString) :
    Persistent (isLeasingKV (GF := GF) lkv γ pfx) := by
  unfold isLeasingKV; infer_instance

/-! ## The monitors and `NewKV` (unit 5) -/

/-- **The session monitor's resources** (`monitorSession`, the only writer of `session` and
`sessionc`): the other halves of the two fields (`leasingXBody` has one half under the lock), what
the session it set gives (`sessionOk`), and the current `sessionc`'s close right (`.Pending`) or
the fact that it closed it (`.Done`). -/
def sessionMonitor (lkv : Loc) (γ : LeasingNames) : IProp GF :=
  iprop(∃ (s : Loc) (sc : GoChan) (γch : ChanNames) (closed : Bool),
    structFieldRef leasingKV go!"session" lkv ↦{DFrac.own (1 : Qp).half} s ∗ □ sessionOk γ s ∗
    structFieldRef leasingKV go!"sessionc" lkv ↦{DFrac.own (1 : Qp).half} sc ∗
    ownBroadcastChan sc γch (sessionReadyQ γ) (if closed then .Done else .Pending))

/-- The leasing KV's `cancel` field holds a cancel function that may be called any number of
times (persistent; `Close` calls it). -/
def isLeasingCancel (lkv : Loc) : IProp GF :=
  iprop(∃ cancel : GoFunc, structFieldRef leasingKV go!"cancel" lkv ↦□ cancel ∗
    concurrency.cancelSpec cancel)

instance isLeasingCancel_persistent (lkv : Loc) : Persistent (isLeasingCancel (GF := GF) lkv) := by
  unfold isLeasingCancel; infer_instance

/-- **The leasing KV `lkv` commits with the right `R`** (persistent): its client `KV` takes a
transaction with the right to it. `Commit` (`commitRight`) takes a right from its caller. -/
def lkvCommits (lkv : Loc) (R : TxnRight GF) : IProp GF :=
  iprop(∃ kv : GoInterfaceOk, structFieldRef leasingKV go!"kv" lkv ↦□ GoInterface.ok kv ∗
    isEtcdTxnKVR kv [] R)

instance lkvCommits_persistent (lkv : Loc) (R : TxnRight GF) :
    Persistent (lkvCommits (GF := GF) lkv R) := by
  unfold lkvCommits; infer_instance

/-- **Anyone may send the transactions `T`** through the client `KV` of `lkv` (persistent): what
`Put`, `Delete` take for those they send. Persistent, since they may send one twice
(`issues/leasing-modify-uncached-once.md`). `lkvCommits_sends`: from a right that is free for `T`. -/
def lkvSends (lkv : Loc) (T : TxnModel → Prop) : IProp GF :=
  iprop(∃ kv : GoInterfaceOk, structFieldRef leasingKV go!"kv" lkv ↦□ GoInterface.ok kv ∗
    isEtcdTxnKVOn kv [] T)

instance lkvSends_persistent (lkv : Loc) (T : TxnModel → Prop) :
    Persistent (lkvSends (GF := GF) lkv T) := by
  unfold lkvSends; infer_instance

theorem lkvSends_mono (lkv : Loc) {T T' : TxnModel → Prop} (h : ∀ t, T' t → T t) :
    lkvSends (GF := GF) lkv T ⊢ lkvSends lkv T' := by
  unfold lkvSends
  iintro ⟨%kv, #H1, #H2⟩
  iexists kv
  iframe H1
  iapply isEtcdTxnKVOn_mono kv [] T T' h $$ H2

theorem lkvCommits_sends (lkv : Loc) (R : TxnRight GF) (T : TxnModel → Prop) :
    lkvCommits (GF := GF) lkv R ∗ □ (∀ t, ⌜T t⌝ -∗ R t (fun _ _ => iprop(True))) ⊢
      lkvSends lkv T := by
  unfold lkvCommits lkvSends
  iintro ⟨⟨%kv, #H1, #H2⟩, #H3⟩
  iexists kv
  iframe H1
  iapply isEtcdTxnKVR_on kv [] R T $$ [$H2 $H3]

/-- What the caller's tokens tell of the revision `g` of a guard on `k` (`guardRev`: at most `1` if
the token has no entry); nothing if the caller has no token of `k`. -/
def tokGuard (γ : LeasingNames) (K : GoString → Bool) (F : GoString → Option LeaseVal)
    (k : GoString) (g : w64) : Prop :=
  k ∈ γ.keys → K k = true → guardRev (F k) g

/-- **The guards held: what they say of the state** (the guards of `guard`, `guardKeys`). -/
theorem toksNamed_of {γ : LeasingNames} {pfx : GoString} {K : GoString → Bool} {os : List OpFull}
    {F : GoString → Option LeaseVal} {ms : List CmpModel}
    (h : ∀ o ∈ os, leasing.guardsOp pfx (tokGuard γ K F) ms o) {s : List EtcdKv}
    (hs : ms.all (cmpHolds s) = true) : ToksNamed γ pfx K os F s := by
  intro k hk hK o ho hn
  obtain ⟨ht, he, rfl⟩ := hn
  obtain ⟨g, hg, hr⟩ := h o ho ht
  rw [he, leasing.leaseGuard_key] at hg
  exact keyGuarded_of_guard (hr he hk hK) (List.all_eq_true.1 hs _ hg)

/-- An evicted entry's guard is one the entry allows. -/
theorem tokGuard_set {γ : LeasingNames} {K : GoString → Bool} {F : GoString → Option LeaseVal}
    {k : GoString} {v : Option LeaseVal} {g : w64} (hv : v = F k ∨ v = none)
    (h : tokGuard γ K (tokSet F k v) k g) : tokGuard γ K F k g := by
  intro h1 h2
  have h3 := h h1 h2
  rw [tokSet_same] at h3
  rcases hv with rfl | rfl
  · exact h3
  · exact Or.inl (guardRev_none h3)

/-- The right to a key's write serves `tryModifyOp`, whose token has the entry or none. -/
theorem lkvSends_modify (lkv : Loc) {γ : LeasingNames} {pfx k : GoString} {top : TxnOp}
    {K : GoString → Bool} {F : GoString → Option LeaseVal} {v : Option LeaseVal}
    (hv : v = F k ∨ v = none) :
    lkvSends (GF := GF) lkv (leasing.keyWrites pfx k top (tokGuard γ K F)) ⊢
      lkvSends lkv (fun t => ∃ g, tokGuard γ K (tokSet F k v) k g ∧
        t = leasing.modifyTxn pfx k top g) :=
  lkvSends_mono lkv fun _ ⟨g, hg, ht⟩ => ⟨g, tokGuard_set hv hg, Or.inl ht⟩

/-- The right to a key's write serves `revoke`. -/
theorem lkvSends_revoke (lkv : Loc) {γ : LeasingNames} {pfx k : GoString} {top : TxnOp}
    {K : GoString → Bool} {F : GoString → Option LeaseVal} {v : Option LeaseVal}
    (hv : v = F k ∨ v = none) :
    lkvSends (GF := GF) lkv (leasing.keyWrites pfx k top (tokGuard γ K F)) ⊢
      lkvSends lkv (fun t => ∃ g, tokGuard γ K (tokSet F k v) k g ∧
        t = leasing.revokeTxn pfx k top g) :=
  lkvSends_mono lkv fun _ ⟨g, hg, ht⟩ => ⟨g, tokGuard_set hv hg, Or.inr ht⟩

/-- **What `NewKV` assumes of the client** `cl` and the session options `osl` (persistent; the
trust boundary about the client, as the cache's `isEtcdClient`): its `KV` field's gets, `Do`s of a
get over the whole keyspace, transactions with the right `R` to each, which anyone has to those
leasing sends of its own (`leasingOwn`; a KV that takes shapes `P` meets this at `shapeRight P`,
`isEtcdTxnKVOn_right`), what the monitors use (`isLeasingClient`: the
watcher, the leases, a session client whose options give a cancelable context), and its context
(the `ctx` field `cl.Ctx()` returns) a cancelable one (`newClient` makes it with `WithCancel`).
The client's context has no outgoing metadata (`metadata.outgoingCtxOkC`). -/
def isLeasingEtcdClient (cl : Loc) (osl : GoSlice) (pfx : GoString) (R : TxnRight GF) :
    IProp GF :=
  iprop(∃ (kv : GoInterfaceOk) (cctx : GoInterfaceOk) (ccs : context.ContextDesc (IProp GF)),
    isEtcdKV kv [] ∗ isEtcdDoKV kv [] ∗ isEtcdTxnKVR kv [] R ∗
    □ (∀ t, ⌜leasing.leasingOwn pfx t⌝ -∗ R t (fun _ _ => iprop(True))) ∗
    isLeasingClient cl kv osl ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" cl ↦□ GoInterface.ok cctx ∗
    context.isContext cctx ccs ∗ context.isCancelCtxCtx cctx ccs ∗ metadata.outgoingCtxOkC cctx)

instance isLeasingEtcdClient_persistent (cl : Loc) (osl : GoSlice) (pfx : GoString)
    (R : TxnRight GF) : Persistent (isLeasingEtcdClient (GF := GF) cl osl pfx R) := by
  unfold isLeasingEtcdClient; infer_instance

/-- The `v3.KV` interface value of a `*leasingKV`. -/
abbrev lkvIface (lkv : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType leasingKV.ty) #lkv

/-- **The close function** `cf` `NewKV` returns (`lkv.Close`), for the leasing KV with ghost names
`γ` (persistent): called with the whole "open" token (no `get` running), it returns. -/
def leasingCloseFn (cf : GoFunc) (γ : LeasingNames) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, leasingOpen γ 1 -∗ ▷ Φ #() -∗ WP (App (Val #cf) (Val #())) {{ Φ }})

/-- **What `NewKV` returns** for the prefix `pfx`: the `KV` interface value of a leasing KV `lkv`
(`isLeasingKV`, whose pool holds the cache's reader slots) with the whole "open" token, the tokens
of the keys `ks` (the cache holds none of them), the close function's spec, and the error of `waitSession` (`nil`: a session was set).
It commits with the right `R` (`lkvCommits`). -/
def newKVResult (pfx : GoString) (ks : List GoString) (R : TxnRight GF) (kv : GoInterface) (cf : GoFunc) (err : GoInterface) : IProp GF :=
  iprop(∃ (lkv : Loc) (γ : LeasingNames), ⌜kv = GoInterface.ok (lkvIface lkv)⌝ ∗
    isLeasingKV lkv γ pfx ∗ lkvCommits lkv R ∗ leasingOpen γ 1 ∗
    ⌜γ.keys = ks⌝ ∗ leasingToks γ (fun _ => true) (fun _ => none) ∗ leasingCloseFn cf γ ∗
    (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ sessionReadyQ γ)))

/-- **A lease key deleted** after `rev` (what `waitRescind` waits for): etcd's whole keyspace at a
revision `r > rev` (reached) has no key `pfx ++ key`. -/
def leaseKeyDeleted (pfx key : GoString) (rev : w64) : IProp GF :=
  iprop(∃ r : w64, etcdReached r ∗ etcdAbsent [] (pfx ++ key) r ∗ ⌜sint.Z rev < sint.Z r⌝)

/-! ## A transaction being built -/

/-- What the leasing `Txn`'s methods have been given: the comparisons, the then- and
else-operations (plain operations), and which of `If`, `Then`, `Else` were called. -/
structure LTxnBuild where
  cmps : List CmpModel
  thenOs : List OpFull
  elseOs : List OpFull
  cif : Bool
  cthen : Bool
  celse : Bool

/-- What `lkv.Txn(ctx)` starts from. -/
def LTxnBuild.empty : LTxnBuild :=
  { cmps := [], thenOs := [], elseOs := [], cif := false, cthen := false, celse := false }

/-- The transaction's operations as `TxnOp`s (`txnOpOf` of each; `none` if one is not). -/
def LTxnBuild.thenOps (b : LTxnBuild) : Option (List TxnOp) := b.thenOs.mapM txnOpOf
def LTxnBuild.elseOps (b : LTxnBuild) : Option (List TxnOp) := b.elseOs.mapM txnOpOf

/-- The client's builder state the leasing `Txn` keeps in step with `b`. -/
def LTxnBuild.inner (b : LTxnBuild) (tops eops : List TxnOp) : TxnBuild :=
  { model := { cmps := b.cmps, thenOps := tops, elseOps := eops },
    cif := b.cif, cthen := b.cthen, celse := b.celse }

/-- **A leasing transaction's size** (what `Commit` takes; 2026-10-30, `notes/decisions.md`,
"Leasing's sizes"): every comparison's and operation's key, range end and value at most `N` bytes,
and `5 * n + 1` times `3 * (|pfx| + N) + 256` at most `2 ^ 30`, `n` the number of comparisons and
operations (the user's transaction's `TxnModel.nodes`, `LTxnBuild.nodes_model`). That bounds the
transaction `serverTxn` sends (`txnSizeOk_of_bounds`): the user's transaction nested, and for each
operation at most three guards and one fallback get on its key and range end, prefixed or not
(`serverTxn_sizeOk`). -/
def LTxnBuild.sizeOk (pfx : GoString) (b : LTxnBuild) : Prop :=
  ∃ N, (∀ c ∈ b.cmps, c.bytesLe N) ∧ (∀ o ∈ b.thenOs ++ b.elseOs, OpShape N N N o) ∧
    (5 * (b.cmps.length + b.thenOs.length + b.elseOs.length) + 1) *
      (3 * (pfx.length + N) + 256) ≤ 2 ^ 30

/-- **A guard's or a fallback get's strings** (`guardKeys`, `guardRanges`, `fallback`): a key, a
range end and a value operand for one of the operations `os`: its key and range end, prefixed or
not, and no value. -/
def guardOf (pfx : GoString) (os : List OpFull) (key rangeEnd val : GoString) : Prop :=
  ∃ o ∈ os, key.length ≤ pfx.length + o.key.length ∧
    rangeEnd.length ≤ pfx.length + o.base.rangeEnd.length ∧ val = []

/-- The slice `sl` of `Cmp`s modelled by `ms`, their operands set (`cmpSetAt`): its elements
read-only (`cmpsSetAt`), its spare capacity owned (`append` may write it). -/
def cmpsOwn (sl : GoSlice) (ms : List CmpModel) : IProp GF :=
  iprop(∃ cs : List go_etcd_io.etcd.client.v3.Cmp, sl ↦*□ cs ∗
    ownSliceCap go_etcd_io.etcd.client.v3.Cmp sl (DFrac.own 1) ∗ ⌜cs.length = ms.length⌝ ∗
    □ ∀ (i : Nat) (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel), ⌜cs[i]? = some c⌝ -∗
      ⌜ms[i]? = some m⌝ -∗ cmpSetAt c m)

/-- The slice `sl` of `Op`s modelled by `os` (plain operations): its elements read-only
(`opsAt`), its spare capacity owned. -/
def opsOwn (sl : GoSlice) (os : List OpFull) : IProp GF :=
  iprop(∃ vs : List go_etcd_io.etcd.client.v3.Op, sl ↦*□ vs ∗
    ownSliceCap go_etcd_io.etcd.client.v3.Op sl (DFrac.own 1) ∗ ⌜vs.length = os.length⌝ ∗
    □ ∀ (i : Nat) (v : go_etcd_io.etcd.client.v3.Op) (o : OpFull), ⌜vs[i]? = some v⌝ -∗
      ⌜os[i]? = some o⌝ -∗ opFullAt v o)

/-- **A `*txnLeasing` being built** (see the module docstring): `txn` of the leasing KV `lkv`,
with the context `ctx`, has been given `b`; its inner client builder `t` (state `B`) has the same
comparisons and the operations' `TxnOp`s.
Its context has no outgoing metadata (`metadata.outgoingCtxOkC`). -/
def ownTxnLeasing (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (b : LTxnBuild) : IProp GF :=
  iprop(∃ (t : GoInterfaceOk) (B : TxnBuild → IProp GF) (csl tsl esl : GoSlice)
      (tops eops : List TxnOp),
    structFieldRef txnLeasing go!"Txn" txn ↦ GoInterface.ok t ∗ B (b.inner tops eops) ∗
    txnBuilderSpecOn t [] (leasing.leasingOwn pfx) B ∗
    structFieldRef txnLeasing go!"lkv" txn ↦ lkv ∗ isLeasingKV lkv γ pfx ∗
    structFieldRef txnLeasing go!"ctx" txn ↦ GoInterface.ok ctx ∗ context.isContext ctx cs ∗
    metadata.outgoingCtxOkC ctx ∗ structFieldRef txnLeasing go!"cs" txn ↦ csl ∗ cmpsOwn csl b.cmps ∗
    structFieldRef txnLeasing go!"opst" txn ↦ tsl ∗ opsOwn tsl b.thenOs ∗
    structFieldRef txnLeasing go!"opse" txn ↦ esl ∗ opsOwn esl b.elseOs ∗
    ⌜b.thenOps = some tops ∧ b.elseOps = some eops⌝)


/-! ## What the operations return -/

/-- **A get served from the cache**: the entry `e` of `key` in a state `st` of the cache's log
(still in the map, or evicted while the get waited), with its facts (`entryFacts`: etcd's record
of `key` at `e.rev` is `e.acq`, the lease key present with `e.lease`), and a fresh response with
the cached get's answer to `o` (`getResult o e`: of `e`'s cached key-value, which is `e.acq` unless
this client's own writes changed it since, `LeaseEntry.update`/`del`). For a caller with `key`'s
token, `e` is the entry its token has (`v`): the one its last step left. -/
def getCached (γ : LeasingNames) (pfx key : GoString) (v : Option LeaseVal) (o : OpFull) (ret : Loc) :
    IProp GF :=
  iprop(∃ (st : LeaseCacheSt) (e : LeaseEntry), leasingSeen γ st ∗
    ⌜st.entries !! key = some e ∨ (key, e) ∈ st.frozen⌝ ∗ ⌜key ∈ γ.keys → v = some e.val⌝ ∗ entryFacts pfx key e ∗
    freshGetResp ret e.hm e.more e.count (getResult o e))

/-- **A get that acquired the key's lease**: the new entry `e`, its record etcd's at its revision
(`e.kv = e.acq`), which is at least `lo` and reached, and a fresh response with the cached get's
answer to `o`. The key's token now has `e` (`v'`). -/
def getAcquired (pfx key : GoString) (lo : w64) (v' : Option LeaseVal) (o : OpFull) (ret : Loc) :
    IProp GF :=
  iprop(∃ e : LeaseEntry, entryFacts pfx key e ∗ etcdReached e.rev ∗
    ⌜v' = some e.val ∧ e.kv = e.acq ∧ e.rev = e.hm.revision ∧ sint.Z lo ≤ sint.Z e.rev⌝ ∗
    freshGetResp ret e.hm e.more e.count (getResult o e))

/-- **A get answered by an acquisition that failed** (another client holds the key's lease): etcd's
answer at a revision `r ≥ lo` (reached) to `OpGet(key)` — **not** to the get `o`: its options
(`WithKeysOnly`, `WithCountOnly`, the revision filters) are ignored (a finding, `STATUS.md`). The
response `ret` (a `*pb.RangeResponse`) is owned, its header the transaction's. -/
def getNotAcquired (key : GoString) (lo : w64) (ret : Loc) : IProp GF :=
  iprop(∃ (r : w64) (s : List EtcdKv) (hdr : Loc) (hm : HdrM) (n : Nat),
    ⌜ret ≠ null ∧ hm.revision = r ∧ sint.Z lo ≤ sint.Z r ∧ EtcdStateWf [] s⌝ ∗ etcdReached r ∗
    □ etcdState r [] s ∗
    structFieldRef etcdserverpb.RangeResponse go!"Header" ret ↦ hdr ∗ hdrFull hdr hm ∗
    rangeBodyOwn ret (OpFull.getInit key) (rangeSel s (OpFull.getInit key)) n)

/-- **What `get` returns** for the get `o` (called knowing that etcd reached `lo`): the client's
answer (`kvGetResult`: the session is not ready, the cache does not serve `o`, `o` is serializable,
or the key was revoked recently), the cache's (`getCached`), an acquisition's (`getAcquired`: a
lease monitor was started, with a reader slot of its own), a failed acquisition's
(`getNotAcquired`), or the acquisition's error. The key's token had `v` and has `v'`: only an acquisition changes it. -/
def getOutcome (γ : LeasingNames) (pfx : GoString) (lo : w64) (v v' : Option LeaseVal) (o : OpFull)
    (ret : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ getAcquired pfx o.key lo v' o ret) ∨
    (⌜v' = v⌝ ∗ (kvGetResult [] lo o ret err ∨
      (⌜err = GoInterface.nil⌝ ∗ getCached γ pfx o.key v o ret) ∨
      (⌜err = GoInterface.nil⌝ ∗ getNotAcquired o.key lo ret) ∨
      ⌜err ≠ GoInterface.nil ∧ ret = null⌝)))

/-- **A transaction committed with its then-branch the single operation `top`**, as the leasing
KV's writes are (`tryModifyOp`'s and `revoke`'s guarded transactions, when they succeed): at a
revision `r ≥ lo` (reached), on the state `s` (etcd's at `r - 1` if it wrote, at `r` otherwise),
`top` ran (`applyTxnOp`); the response owned (`txnRespOwn`, `Succeeded` true). `G`: what the guard
says of `s`. -/
def opCommitted (lo : w64) (top : TxnOp) (G : List EtcdKv → Prop) (resp : Loc) : IProp GF :=
  iprop(∃ (r : w64) (s : List EtcdKv) (hm : HdrM), ⌜hm.revision = r⌝ ∗
    txnRespOwn resp hm true [top] [(applyTxnOp r s top).2] ∗ etcdReached r ∗
    ⌜sint.Z lo ≤ sint.Z r ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧ EtcdStateWf [] s ∧ G s⌝ ∗
    txnStates [] r s (applyTxnOp r s top).1 (applyTxnOp r s top).2.wrote)

/-- **A guarded transaction that did not succeed**: its `Succeeded` field, owned, is false. -/
def notCommitted (resp : Loc) : IProp GF :=
  iprop(structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦ false)

/-- **A put committed** (what `put` returns on success): the put `top` (of the `Op` modelled by
`o`) ran at a revision `r ≥ lo` (reached) on the state `s` (etcd's at `r - 1`), the response's
header has revision `r`; and **the cache took the step** from a state `st` to `st` with `o.key`'s
entry, if any, updated by the put (`LeaseEntry.update`: `Update(key, val, hdr)` with the `Op`'s key
and value slices `ksl`, `vsl`, which caches `o.val` whatever the put's options, and keeps the
cached lease). The caller's tokens followed (`ToksWrote`, from `F` to `F'`). -/
def putCommitted (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (o : OpFull) (top : TxnOp) (pr : Loc) : IProp GF :=
  iprop(∃ (r : w64) (s : List EtcdKv) (hdr : Loc) (hm : HdrM), ⌜pr ≠ null ∧ hm.revision = r⌝ ∗
    structFieldRef etcdserverpb.PutResponse go!"Header" pr ↦ hdr ∗ hdrFull hdr hm ∗
    etcdReached r ∗
    ⌜sint.Z lo ≤ sint.Z r ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧ EtcdStateWf [] s⌝ ∗
    txnStates [] r s (applyTxnOp r s top).1 true ∗ ⌜ToksWrote γ pfx K [o] hm s F F'⌝ ∗
    ∃ (st : LeaseCacheSt) (p : Loc) (sl' ksl vsl : GoSlice), leasingStep γ st
      (st.modify o.key (fun e => e.update (freshKv p ksl o.key r) sl' hdr hm vsl o.val)))

/-- **A delete committed** (what `delete` returns on success): the keys of `o`'s range were
deleted at a revision `r ≥ lo` (reached) from the state `s` (etcd's at `r - 1` if some key was,
at `r` otherwise), `n` of them, the response's `Deleted`; its header has revision `r`. The caller's tokens followed (`ToksDeleted`, from `F` to `F'`). -/
def deleteCommitted (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (o : OpFull) (dr : Loc) : IProp GF :=
  iprop(∃ (r : w64) (s : List EtcdKv) (hdr : Loc) (hm : HdrM) (n : Nat),
    ⌜dr ≠ null ∧ hm.revision = r ∧ n = (rangeIn s o).length⌝ ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" dr ↦ hdr ∗ hdrFull hdr hm ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" dr ↦□ W64 (n : Int) ∗
    etcdReached r ∗
    ⌜sint.Z lo ≤ sint.Z r ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧ EtcdStateWf [] s⌝ ∗
    txnStates [] r s (s.filter (fun v => !inRange o.key o.base.rangeEnd v.key)) (n != 0) ∗
    ⌜ToksDeleted γ pfx K o.key o.base.rangeEnd hm s F F'⌝)

/-- **A transaction evaluated in the cache** (`eval`): in a state `st` of the cache's log whose
latest header is set, the comparisons of `b` evaluate to `ok` (`leaseEvalCmps`, which is not
etcd's comparison: `evalCmpM_agrees`), and every operation of the chosen branch is a cached get
(`leaseEvalOk`); the fresh response: a copy of `st`'s latest header, `Succeeded` `ok`, each
operation's cached answer (`respOpFresh`). -/
def evalResult (γ : LeasingNames) (b : LTxnBuild) (resp : Loc) : IProp GF :=
  iprop(∃ (st : LeaseCacheSt) (ok : Bool) (hdr : Loc) (rsl : GoSlice) (ps : List Loc),
    leasingSeen γ st ∗
    ⌜leaseEvalCmps st b.cmps = (ok, true) ∧ st.header ≠ null ∧
      leaseEvalOk st (if ok then b.thenOs else b.elseOs) = true ∧
      ps.length = (if ok then b.thenOs else b.elseOs).length⌝ ∗
    structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦ hdr ∗ hdrFull hdr st.hm ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦ ok ∗
    structFieldRef etcdserverpb.TxnResponse go!"Responses" resp ↦ rsl ∗ rsl ↦* ps ∗
    [∗list] i ↦ p ∈ ps, ∃ (o : OpFull) (e : LeaseEntry),
      ⌜(if ok then b.thenOs else b.elseOs)[i]? = some o ∧ st.entries !! o.key = some e⌝ ∗
      respOpFresh p o e)

/-- The transaction `b` describes, if its operations are ones a transaction can run. -/
def LTxnBuild.model (b : LTxnBuild) (tops eops : List TxnOp) : TxnModel :=
  { cmps := b.cmps, thenOps := tops, elseOps := eops }

/-- The puts of `b` have no range end (`OpPut` panics on one). -/
def LTxnBuild.putsOk (b : LTxnBuild) : Prop :=
  ∀ o ∈ b.thenOs ++ b.elseOs, o.t = W64 2 → o.base.rangeEnd = []

/-- **The caller's right to commit `b`** (what `Commit` takes): `I` gives the right to what
`serverTxn` sends for `b` (`isServerTxnOf`), with guards the caller's tokens tell (`tokGuard`). If
they hold, the user's transaction ran and the right gives `Q r s`; if not, `I` comes back, for the
next attempt. `commitRight_sends`: nothing, for a transaction the KV takes from anyone. -/
def commitRight (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (b : LTxnBuild) (I : IProp GF)
    (Q : w64 → List EtcdKv → IProp GF) : IProp GF :=
  iprop(∃ R : TxnRight GF, lkvCommits lkv R ∗ I ∗
    □ (∀ (tops eops : List TxnOp) (t : TxnModel),
      ⌜b.thenOps = some tops ∧ b.elseOps = some eops ∧
        leasing.isServerTxnOf pfx (tokGuard γ K F) (b.model tops eops) t⌝ -∗
      I -∗ R t (fun r s => if (runTxn r s t).1 then Q r s else I)))

/-- **What `serverTxn` returns** for the transaction `b` run by etcd: an error, the caller's tokens
as they were (what an entry says did not change; the error evicts the keys written), and nothing of
its right, since the transaction may still commit; or the
transaction `t` at a revision `r ≥ lo` on etcd's state `s` (`txnCommitResult`'s facts), the
tokens having followed the operations of the branch that ran (`ToksWrote`, from `F` to `F'`), and
what the right gives (`Q r s`, `commitRight`). -/
def serverOutcome (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (b : LTxnBuild) (t : TxnModel)
    (Q : w64 → List EtcdKv → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil ∧ F' = F⌝ ∨
    (⌜err = GoInterface.nil⌝ ∗ ∃ (r : w64) (s : List EtcdKv) (hm : HdrM),
      txnRespAt resp r (runTxn r s t).1 (t.branch (runTxn r s t).1) (runTxn r s t).2.2 ∗
      etcdReached r ∗
      ⌜(t.linearizable = true → sint.Z lo ≤ sint.Z r) ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧
        EtcdStateWf [] s⌝ ∗
      txnStates [] r s (runTxn r s t).2.1 (txnWrote (runTxn r s t).2.2) ∗
      ⌜hm.revision = r ∧
        ToksWrote γ pfx K (if (runTxn r s t).1 then b.thenOs else b.elseOs) hm s F F'⌝ ∗ Q r s))

/-- `serverOutcome` without the tokens and the right: what the client's `Commit` returns. -/
theorem serverOutcome_result (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (b : LTxnBuild) (t : TxnModel)
    (Q : w64 → List EtcdKv → IProp GF) (resp : Loc) (err : GoInterface) :
    serverOutcome (GF := GF) γ pfx K F F' lo b t Q resp err ⊢ txnCommitResult [] lo t resp err := by
  unfold serverOutcome txnCommitResult
  iintro (%h | ⟨%h, %r, %s, %hm, #H1, #H2, %H3, #H4, -⟩)
  · ileft; ipureintro; exact h.1
  · iright
    isplitr
    · ipureintro; exact h
    iexists r, s
    iframe #
    ipureintro; exact H3

/-- **What `Commit` returns** for the transaction `b` (called knowing that etcd reached `lo`): the
cache's evaluation (`evalResult`; the caller's tokens unchanged, its right not used: `I`), or the
transaction sent to etcd (`serverOutcome`: what the client's `Commit` would return,
`txnCommitResult`, the tokens' step from `F` to `F'`, and `Q r s`). -/
def commitOutcome (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (b : LTxnBuild) (I : IProp GF)
    (Q : w64 → List EtcdKv → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil ∧ resp ≠ null ∧ F' = F⌝ ∗ evalResult γ b resp ∗ I) ∨
    (∃ tops eops : List TxnOp, ⌜b.thenOps = some tops ∧ b.elseOps = some eops⌝ ∗
      serverOutcome γ pfx K F F' lo b (b.model tops eops) Q resp err))

/-- The `v3.Txn` interface value of a `*txnLeasing`. -/
abbrev txnIface (txn : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType txnLeasing.ty) #txn

end defs

/-- A response's key-values have the keys of its selection: a bound on the selection's keys bounds
them (`rangeKvsOk`: a sort, a limit, keys-only or count-only change no key). -/
theorem rangeKvsOk_keys {o : OpFull} {sel kvs : List EtcdKv} {n : Nat} (h : rangeKvsOk o sel kvs)
    (hs : ∀ w ∈ sel, w.key.length ≤ n) : ∀ v ∈ kvs, v.key.length ≤ n := by
  obtain ⟨l, hp, -, -, -, rfl⟩ := h
  intro v hv
  split at hv
  · simp at hv
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have hwl : w ∈ l := by
      split at hw
      · exact List.mem_of_mem_take hw
      · exact hw
    have hws := hs w (hp.mem_iff.1 hwl)
    split <;> simpa using hws

end EtcdGrove
end Perennial
