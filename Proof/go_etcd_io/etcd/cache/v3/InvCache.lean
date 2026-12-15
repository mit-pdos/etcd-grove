/-
etcd's cache `Cache` (`cache/cache.go`, `cache/predicate.go`): the vocabulary of the
request-side helpers' specs (`Spec/{ExactKey,FromKey,Range,KeyPredForRange}.lean`,
`Spec/Cache__validate*.lean`, `Spec/Cache__{Ready,WaitReady,RequestProgress}.lean`) and of
the `clientv3` functions they call (`Spec/Op__*.lean`, `Spec/GetPrefixRangeEnd.lean`,
`Spec/getPrefix.lean`). Lean-first (no Rocq counterpart).

**Keys.** A Go `[]byte` key is modelled by its contents, a `GoString` (`List w8`, as Go's
`string([]byte)` conversion is): `sl ↦*{dq} k`. `bytes.Equal`/`bytes.Compare` are Go's `==`
and `<` on the strings (`bytes.wp_Equal`, `bytes.wp_Compare`), so a key predicate is a
function `GoString → Bool` in terms of `go.GoStringLt`, the order of the store's maps
(`InvStore.lean`). `keyPredForRange start end` is the predicate `KeyPredForRange` builds;
it is `kvRange`'s membership test (`mem_kvRange`), so `Get`'s range and `Watch`'s filter
select the same keys.

**Ranges.** `validRange prefix start end` is `Cache.validateRange`: the range must lie
within the cache's prefix (`prefixRangeEnd`, `clientv3.GetPrefixRangeEnd`, is the least key
above every key with the prefix; `[0]` if there is none).

**`clientv3.Op`.** An `Op` is a struct value; `OpModel` is what the cache's helpers read of
it through its getters, `opAt op o` relates them (the range end is a read-only byte slice).

**The `Cache`'s fields.** `isCacheFields c cf γr γd cap` is the `Cache` predicate: every
field (but the wait group's state, under `cacheWgInv`), read-only, with the persistent
predicates of the components (`newCache` establishes it, `InvNew.lean`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.InvDemux
public import Proof.go_etcd_io.etcd.cache.v3.InvReady
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcd

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3 go_etcd_io.etcd.api.v3

/-! ## Key predicates -/

/-- `ExactKey(key)`: `k == key`. -/
def exactKeyPred (key : GoString) (k : GoString) : Bool := decide (k = key)

/-- `FromKey(start)`: `k >= start`. -/
def fromKeyPred (start : GoString) (k : GoString) : Bool := !decide (go.GoStringLt k start)

/-- `Range(start, end)`: `start <= k < end`. -/
def rangePred (start end_ : GoString) (k : GoString) : Bool :=
  !decide (go.GoStringLt k start) && decide (go.GoStringLt k end_)

/-- `KeyPredForRange(start, end)`: the key `start` alone if `end` is empty, the keys from
`start` on if `end` is `"\x00"`, the keys in `[start, end)` otherwise. -/
def keyPredForRange (start end_ : GoString) : GoString → Bool :=
  if end_ = [] then exactKeyPred start
  else if end_ = [W8 0] then fromKeyPred start
  else rangePred start end_

/-! ## `bytes.Compare` -/

theorem compareResult_lt (a b : GoString) :
    sint.Z (bytes.compareResult a b) < 0 ↔ go.GoStringLt a b := by
  unfold bytes.compareResult
  by_cases h : go.GoStringLt a b
  · simp only [h, ↓reduceIte, iff_true]; decide
  · simp only [h, ↓reduceIte, iff_false]
    split <;> decide

theorem compareResult_ge (a b : GoString) :
    0 ≤ sint.Z (bytes.compareResult a b) ↔ ¬ go.GoStringLt a b := by
  rw [← compareResult_lt]; omega

theorem compareResult_gt (a b : GoString) :
    0 < sint.Z (bytes.compareResult a b) ↔ go.GoStringLt b a := by
  unfold bytes.compareResult
  by_cases h : go.GoStringLt a b
  · simp only [h, ↓reduceIte]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (go.goStringLt_asymm h)⟩
  · simp only [h, ↓reduceIte]
    by_cases he : a = b
    · subst he; simp only [↓reduceIte]
      exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (go.goStringLt_irrefl a)⟩
    · simp only [he, ↓reduceIte]
      refine ⟨fun _ => ?_, fun _ => by decide⟩
      exact Classical.byContradiction fun h' => he (go.goStringLt_eq_of_not_lt h h')

theorem compareResult_le (a b : GoString) :
    sint.Z (bytes.compareResult a b) ≤ 0 ↔ ¬ go.GoStringLt b a := by
  rw [← compareResult_gt]; omega

/-! ## Ranges -/

/-- `Cache.validateRange(start, end)` on a cache with prefix `pfx`: a single key (`end`
empty) must be in the prefix's range `[pfx, prefixRangeEnd pfx)`; a "from key" range (`end`
is `"\x00"`) needs the root cache (`pfx` empty); a range `[start, end)` must be non-empty and
within `[pfx, prefixRangeEnd pfx]`. The root cache accepts every key and every non-empty
range. -/
def validRange (pfx start end_ : GoString) : Bool :=
  if end_ = [] then
    decide (pfx = []) ||
      (!decide (go.GoStringLt start pfx) && decide (go.GoStringLt start (prefixRangeEnd pfx)))
  else if end_ = [W8 0] then decide (pfx = [])
  else
    decide (go.GoStringLt start end_) &&
      (decide (pfx = []) ||
        (!decide (go.GoStringLt start pfx) && !decide (go.GoStringLt (prefixRangeEnd pfx) end_)))

/-! ## The `Cache`'s fields -/

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `&c.prefix` -/
abbrev cachePrefixAddr (c : Loc) : Loc := structFieldRef Cache go!"prefix" c
/-- `&c.cfg` -/
abbrev cacheCfgAddr (c : Loc) : Loc := structFieldRef Cache go!"cfg" c
/-- `&c.ready` -/
abbrev cacheReadyAddr (c : Loc) : Loc := structFieldRef Cache go!"ready" c
/-- `&c.demux` -/
abbrev cacheDemuxAddr (c : Loc) : Loc := structFieldRef Cache go!"demux" c
/-- `&c.store` -/
abbrev cacheStoreAddr (c : Loc) : Loc := structFieldRef Cache go!"store" c
/-- `&c.kv` -/
abbrev cacheKvAddr (c : Loc) : Loc := structFieldRef Cache go!"kv" c
/-- `&c.progressRequestor` -/
abbrev cachePrAddr (c : Loc) : Loc := structFieldRef Cache go!"progressRequestor" c
/-- `&p.mux` -/
abbrev prMuxAddr (p : Loc) : Loc := structFieldRef conditionalProgressRequestor go!"mux" p

end addrs

/-- The values of the `Cache` fields `isCacheFields` covers (fixed by `newCache`), with the
store's ghost names and history capacity. -/
structure CacheFields [GooseExts] where
  pfx : GoString
  cfg : Config
  ready : Loc
  demux : Loc
  store : Loc
  /-- the store's ghost names -/
  γs : StoreNames
  /-- the store's history capacity -/
  scap : Nat
  /-- the `clientv3.KV` interface value -/
  kv : GoInterfaceOk
  /-- the `*conditionalProgressRequestor` in the `progressRequestor` interface -/
  pr : Loc
  /-- the `clientv3.Watcher` interface value -/
  watcher : GoInterfaceOk
  /-- the internal context (`internalCtx`) -/
  ictx : GoInterfaceOk
  /-- the `Clock` interface value -/
  clock : GoInterfaceOk
  /-- the wait group's ghost names (Perennial's `isWaitGroup`) -/
  γwg : sync.WaitGroupNames
  /-- the wait group's budget tokens (`cacheWgInv`) -/
  γwb : GName
  /-- the wait group's running tokens (`cacheWgInv`): goroutines whose thread token is deposited -/
  γwr : GName
  /-- the wait group's owed running tokens (`cacheWgInv`): goroutines that keep their thread token -/
  γwo : GName
  /-- the capacity to owe (`cacheWgOwedCap`, `cacheWgOwedMax` in all) -/
  γwc : GName
  /-- the cancel function of the internal context (`stop`) -/
  stop : GoFunc
  /-- the "open" token (`cacheOpen`): `Watch` needs a fraction, `Close` all of it -/
  γop : GName
  /-- the cache's revision bound (`cacheBound`, a `monoNat`): every revision the store's latest
  revision can reach is at most it -/
  γb : GName

/-! ## The watch loop and `Cache.Watch`: the cache's other fields -/

section addrs2
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `&c.watcher` -/
abbrev cacheWatcherAddr (c : Loc) : Loc := structFieldRef Cache go!"watcher" c
/-- `&c.internalCtx` -/
abbrev cacheICtxAddr (c : Loc) : Loc := structFieldRef Cache go!"internalCtx" c
/-- `&c.clock` -/
abbrev cacheClockAddr (c : Loc) : Loc := structFieldRef Cache go!"clock" c
/-- `&c.waitGroup` -/
abbrev cacheWgAddr (c : Loc) : Loc := structFieldRef Cache go!"waitGroup" c
/-- `&c.stop` -/
abbrev cacheStopAddr (c : Loc) : Loc := structFieldRef Cache go!"stop" c
/-- `&r.timer` of a `*realTimer`. -/
abbrev realTimerTimerAddr (r : Loc) : Loc := structFieldRef realTimer go!"timer" r

end addrs2

/-- The namespace of the `Cache`'s wait group (Perennial's `isWaitGroup`). -/
def cacheWgWGN : Namespace := nroot.@"cacheWaitGroup"

/-- The namespace of the `Cache`'s wait-group counter invariant (`cacheWgInv`). -/
def cacheWgN : Namespace := nroot.@"cacheWgCounter"

/-- The goroutines the cache may have running at once (the wait group's counter is an `int32`
that must not overflow). -/
def cacheWgBudget : Nat := 2 ^ 31 - 1

section clock
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- `t` is a `Timer` (`cache/clock.go`; the trust boundary for the clock, a definition like
`isLocker`, instantiated by `realTimer`: `realClock.NewTimer`'s spec): `Chan()` returns a channel from
which a receive yields some time (a bag of times, `isChanBag`); `Reset(d)` and `Stop()` return a
bool, with no logical effect. -/
def isTimer (t : GoInterfaceOk) : IProp GF :=
  iprop({{ True }} (App (Val #(methods t.ty go!"Chan" t.v)) (Val #()))
      {{ (ch : Loc) (γ : ChanNames), RET #ch;
          isChanBag γ ch (V := time.Time) (fun _ => iprop(True)) }} ∗
    (∀ d : time.Duration, {{ True }} (App (Val #(methods t.ty go!"Reset" t.v)) (Val #d))
      {{ (b : Bool), RET #b; True }}) ∗
    {{ True }} (App (Val #(methods t.ty go!"Stop" t.v)) (Val #()))
      {{ (b : Bool), RET #b; True }})

instance isTimer_persistent (t : GoInterfaceOk) : Persistent (isTimer (GF := GF) t) := by
  unfold isTimer; infer_instance

/-- `clk` is a `Clock`: `NewTimer(d)` returns a timer (`isTimer`). -/
def isClock (clk : GoInterfaceOk) : IProp GF :=
  iprop(∀ d : time.Duration, {{ True }} (App (Val #(methods clk.ty go!"NewTimer" clk.v)) (Val #d))
    {{ (t : GoInterfaceOk), RET #(GoInterface.ok t); isTimer t }})

instance isClock_persistent (clk : GoInterfaceOk) : Persistent (isClock (GF := GF) clk) := by
  unfold isClock; infer_instance

/-- `r` is a `*realTimer` (`cache/clock.go`, persistent): its `timer` is, for good, a `*time.Timer`
made by `time.NewTimer` (Perennial's `time.isTimer`, the trust boundary of the timers). -/
def isRealTimer (r : Loc) : IProp GF :=
  iprop(∃ (t ch : Loc) (γ : ChanNames), realTimerTimerAddr r ↦□ t ∗ time.isTimer t ch γ)

instance isRealTimer_persistent (r : Loc) : Persistent (isRealTimer (GF := GF) r) := by
  unfold isRealTimer; infer_instance

end clock

/-! ## The watch loop: the writer's position and the store watcher's -/

section tail
variable {GF : BundledGFunctors} [EM : EtcdModel GF]

/-- Nothing under the prefix changed between the stream's last batch (`last`; `base` for an
empty stream) and `cursor`, or `cursor` is not past it: a progress step from at most `last` to
`cursor`. What lets the writer certify the next batch of its watch, which starts at `cursor`,
from the stream's last batch (`respCert`). An `IProp` since the vertical slice's unit V1
(`EtcdStep` is one: the server's step is a fact about its certified log); persistent and
timeless. -/
def TailOk (pfx : GoString) (last : Int) (cursor : w64) : IProp GF :=
  iprop(⌜sint.Z cursor ≤ last⌝ ∨ ∃ q : w64, ⌜sint.Z q ≤ last⌝ ∗ EtcdStep q cursor pfx [])

instance TailOk_persistent (pfx : GoString) (last : Int) (cursor : w64) :
    Persistent (TailOk (GF := GF) pfx last cursor) := by
  unfold TailOk; infer_instance

/-- A cursor not past the last batch: `TailOk`, for free. -/
theorem tailOk_of_le (pfx : GoString) (last : Int) (cursor : w64) (h : sint.Z cursor ≤ last) :
    ⊢ TailOk (GF := GF) pfx last cursor := by
  unfold TailOk
  iintro
  ileft; ipureintro; exact h

/-- The writer's invariant across watches: once `maxRev` is set, nothing changed between the last
batch and `maxRev` (`Init` continues a stream at `maxRev + 1`). -/
def WriterOk (pfx : GoString) (c : DemuxCore) : IProp GF :=
  iprop(⌜c.maxRev = W64 0⌝ ∨ TailOk pfx c.lastRev c.maxRev)

instance WriterOk_persistent (pfx : GoString) (c : DemuxCore) :
    Persistent (WriterOk (GF := GF) pfx c) := by
  unfold WriterOk; infer_instance

/-- The pure part of `CursorOk`: the stream is initialized and its base is at or below `cursor`. -/
def CursorPure (c : DemuxCore) (cursor : w64) : Prop :=
  c.minRev ≠ W64 0 ∧ c.base ≤ sint.Z cursor

/-- A watch at `cursor` continues the demux's stream: initialized, its base at or below
`cursor` (`CursorPure`), and nothing changed between the last batch and `cursor`. -/
def CursorOk (pfx : GoString) (c : DemuxCore) (cursor : w64) : IProp GF :=
  iprop(⌜CursorPure c cursor⌝ ∗ TailOk pfx c.lastRev cursor)

instance CursorOk_persistent (pfx : GoString) (c : DemuxCore) (cursor : w64) :
    Persistent (CursorOk (GF := GF) pfx c cursor) := by
  unfold CursorOk; infer_instance

theorem cursorOk_pure (pfx : GoString) (c : DemuxCore) (cursor : w64) :
    CursorOk (GF := GF) pfx c cursor ⊢ ⌜CursorPure c cursor⌝ := by
  unfold CursorOk
  iintro ⟨%H, -⟩
  ipureintro; exact H

/-- After `Init(rev)` the stream continues a watch at `rev - 1`, and the writer's invariant
holds. -/
theorem initCore_ok (pfx : GoString) (cap : Nat) (c : DemuxCore) (rev : w64)
    (hinv : DemuxInv cap c) (hrev : 0 < sint.Z rev) :
    WriterOk (GF := GF) pfx c ⊢
      CursorOk pfx (initCore c rev).1 (rev - W64 1) ∗ WriterOk pfx (initCore c rev).1 := by
  have hr1 : sint.Z (rev - W64 1) = sint.Z rev - 1 := by word
  have hne : rev ≠ W64 0 := by intro h; subst h; simp at hrev
  have hinit : ⊢ CursorOk (GF := GF) pfx
      { DemuxCore.init with minRev := rev, base := sint.Z rev - 1 } (rev - W64 1) ∗
      WriterOk pfx { DemuxCore.init with minRev := rev, base := sint.Z rev - 1 } := by
    unfold CursorOk WriterOk
    iintro
    isplitl
    · isplitr
      · ipureintro
        refine ⟨hne, ?_⟩
        show sint.Z rev - 1 ≤ sint.Z (rev - W64 1); omega
      · iapply tailOk_of_le
        show sint.Z (rev - W64 1) ≤ sint.Z rev - 1; omega
    · ileft; ipureintro; rfl
  iintro #Hw
  unfold initCore
  rw [ite_eq_right hne]
  by_cases h0 : c.minRev = W64 0
  · rw [ite_eq_left h0]
    obtain ⟨hs, hm⟩ := hinv.uninit h0
    unfold CursorOk WriterOk
    isplitl
    · isplitr
      · ipureintro
        refine ⟨hne, ?_⟩
        show sint.Z rev - 1 ≤ sint.Z (rev - W64 1); omega
      · iapply tailOk_of_le
        unfold DemuxCore.lastRev; rw [hs]; show sint.Z (rev - W64 1) ≤ sint.Z rev - 1; omega
    · ileft; ipureintro; exact hm
  rw [ite_eq_right h0]
  by_cases h2 : c.maxRev = W64 0
  · rw [ite_eq_left h2]; iapply hinit
  rw [ite_eq_right h2]
  by_cases h3 : rev = c.maxRev + W64 1
  · rw [ite_eq_left h3]
    have hk : rev - W64 1 = c.maxRev := by rw [h3]; bv_omega
    rw [hk]
    ihave #Hw' := Hw
    unfold WriterOk
    icases Hw' with (%Hm | #Ht)
    · exact absurd Hm h2
    unfold CursorOk
    isplitl
    · isplitr
      · ipureintro; exact ⟨h0, hinv.base_maxRev h2⟩
      · iexact Ht
    · iexact Hw
  · rw [ite_eq_right h3]; iapply hinit

end tail

/-- The ghost names of the channel `Cache.Watch` returns: the channel's (an SPSC channel:
`Watch`'s goroutine produces, the caller consumes) and the log of the responses sent on it
(`fwd`, a monotone list). -/
structure CacheWatchNames where
  spsc : SpscNames
  fwd : GName

section prdefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- The lock invariant of a `conditionalProgressRequestor`'s `mux`: the waiter count and the
stopped flag (`run`'s loop reads both under the lock, its goroutine sets `stopped`). -/
def prLockInv (p : Loc) : IProp GF :=
  iprop(∃ (w : w32) (b : Bool),
    structFieldRef conditionalProgressRequestor go!"waiting" p ↦ w ∗
    structFieldRef conditionalProgressRequestor go!"stopped" p ↦ b)

/-- `p` is a `*conditionalProgressRequestor` (persistent): its `mux` guards `prLockInv`, its
`cond` is a condition variable on `&p.mux` (`sync.NewCond(&p.mux)`). `add`/`remove` change the
waiter count under the lock. -/
def isProgressRequestor (p : Loc) : IProp GF :=
  iprop(∃ cp : Loc,
    structFieldRef conditionalProgressRequestor go!"cond" p ↦□ cp ∗
    sync.isCond cp (interface.mk (go.GoType.PointerType sync.Mutex.ty) #(prMuxAddr p)) ∗
    (∃ γm, sync.isMutex γm (prMuxAddr p) (prLockInv p)))

instance isProgressRequestor_persistent (p : Loc) :
    Persistent (isProgressRequestor (GF := GF) p) := by
  unfold isProgressRequestor; infer_instance

/-- The fields of a `*conditionalProgressRequestor` that only `run` reads (persistent): the
`notifier` (`n`), `requestInterval` (`ri`) and `clock` (`clk`), fixed by
`newConditionalProgressRequestor`. -/
def isPrRun (p : Loc) (n clk : GoInterface) (ri : time.Duration) : IProp GF :=
  iprop(structFieldRef conditionalProgressRequestor go!"notifier" p ↦□ n ∗
    structFieldRef conditionalProgressRequestor go!"requestInterval" p ↦□ ri ∗
    structFieldRef conditionalProgressRequestor go!"clock" p ↦□ clk)

instance isPrRun_persistent (p : Loc) (n clk : GoInterface) (ri : time.Duration) :
    Persistent (isPrRun (GF := GF) p n clk ri) := by
  unfold isPrRun; infer_instance

end prdefs

/-! ## The watch loop and `Cache.Watch`: the cache's predicates -/

section watchdefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- The "open" token of the cache, a fraction `q` of it: `Watch` (which may `Add(1)` to the wait
group from zero) needs a fraction, `Close` (which waits on it) all of it, so the two never run at
once (Perennial's `WaitGroup` spec forbids an `Add` from zero while a waiter is registered). -/
def cacheOpen (cf : CacheFields) (q : Qp) : IProp GF := ghostVar cf.γop q ()

/-- The number of goroutines that may run on the cache's wait group with their thread token
"owed" (`cacheWgRunningOwed`): announced to the wait group without a thread token deposited in
`cacheWgInv`, because they are forked after the `Add` and keep their own token. There are three for
the cache's lifetime: the demux's resync loop (`NewDemux`'s slot protocol), the watch loop and
the progress requestor (`newCache`'s `Add(2)`). -/
def cacheWgOwedMax : Nat := 3

/-- The `Cache`'s wait group's counter (an invariant): `ctr` goroutines running, `k` of them with a
running token (`γwr`, for its `Done`) and their **thread token** deposited here (`threadToks k`,
Perennial's `Threads.lean`), `d` of them with an owed running token (`γwo`) and a capacity token
(`γwc`, `cacheWgOwedMax` in all) spent; the budget tokens (`γwb`, `cacheWgBudget` in all) spent so
far; and at most one waiter (`Close`), which while registered has deposited the whole "open" token
(`cacheOpen`), so that no `Watch` adds to the wait group meanwhile.

The counter's `int32` overflow is excluded by the thread tokens, not assumed: `k` tokens give
`k < threadBound GF` (`threadToks_lt`), so `ctr = k + d < threadBound GF + cacheWgOwedMax`, and
`New`'s caller assumes `threadBound GF + cacheWgOwedMax ≤ 2 ^ 31` (`isCacheFields`): fewer than
`2^31 - 3` threads are live at once. The watch loop deposits its thread token for each
iteration's goroutine (`wp_cacheWg_AddRunning`) and receives a fresh one at the `go` statement
(`wp_fork_tok`); each `Watch` does the same with a budget slot (`wp_cacheWg_Add`); `Done` hands a
deposited token back to the goroutine, which exits with it (`wp_cacheWg_Done`). -/
def cacheWgInv (cf : CacheFields) : IProp GF :=
  iprop(∃ (ctr : w32) (w k d : Nat), sync.ownWaitGroup cf.γwg ctr ∗ sync.ownWaitGroupWaiters cf.γwg w ∗
    ownTokAuth cf.γwr k ∗ threadToks k ∗
    ownTokAuth cf.γwo d ∗ ownToks cf.γwc d ∗ ownTokAuth cf.γwc cacheWgOwedMax ∗
    (∃ j : Nat, ownToks cf.γwb j) ∗ ownTokAuth cf.γwb cacheWgBudget ∗
    ⌜0 ≤ sint.Z ctr⌝ ∗ ⌜sint.nat ctr = k + d⌝ ∗
    (⌜w = 0⌝ ∨ (⌜w = 1⌝ ∗ cacheOpen cf 1)))

instance cacheWgInv_timeless (cf : CacheFields) : Timeless (cacheWgInv (GF := GF) cf) := by
  unfold cacheWgInv cacheOpen; infer_instance

/-- The right to start one goroutine on the cache's wait group (`Add(1)`): a budget token. -/
def cacheWgSlot (cf : CacheFields) : IProp GF := ownToks cf.γwb 1

/-- A goroutine started on the cache's wait group, before its `Done()`, whose thread token is
deposited in `cacheWgInv`: its `Done` returns the token. -/
def cacheWgRunning (cf : CacheFields) : IProp GF := ownToks cf.γwr 1

/-- A goroutine started on the cache's wait group, before its `Done()`, that keeps its own thread
token (`cacheWgOwedMax` at most): its `Done` returns the capacity it spent. -/
def cacheWgRunningOwed (cf : CacheFields) : IProp GF := ownToks cf.γwo 1

/-- The capacity to start one goroutine that keeps its own thread token (`wp_cacheWg_AddOwed`). -/
def cacheWgOwedCap (cf : CacheFields) : IProp GF := ownToks cf.γwc 1

/-- The watch loop's goroutine (`getWatchLoop`, `getWatch`, `watch`): its owed running token and
its own thread token, which it deposits at each iteration's `Add(1)` (`wp_cacheWg_AddRunning`)
and gets back fresh at the `go` statement (`wp_fork_tok_self`). -/
def cacheWgLoopRunning (cf : CacheFields) : IProp GF := iprop(cacheWgRunningOwed cf ∗ threadTok)

theorem cacheWg_mask : (↑cacheWgWGN : CoPset) ⊆ ⊤ \ ↑cacheWgN :=
  sync.wg_mask_ndot_ne nroot "cacheWaitGroup" "cacheWgCounter" (by decide)

/-- The "open" token's fractions add up to at most `1`. -/
theorem cacheOpen_excl (cf : CacheFields) (q : Qp) :
    cacheOpen (GF := GF) cf q ∗ cacheOpen cf 1 ⊢ False := by
  unfold cacheOpen
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives % ⟨Hv, -⟩
  exfalso
  have h1 := Qp.le_iff.1 Hv
  have h2 := q.2
  simp only [Qp.val_add, Qp.val_one] at h1
  grind

/-- The thread bound the cache assumes (`isCacheFields`): with it, a counter of `k + d` running
goroutines, `k` thread tokens deposited and `d ≤ cacheWgOwedMax`, plus `n` more (`n` thread tokens
deposited, or `d + n ≤ cacheWgOwedMax`) stays below `2 ^ 31`. -/
theorem cacheWg_ctr_bound {k d n : Nat} {T : Nat} (Hbound : T + cacheWgOwedMax ≤ 2 ^ 31)
    (Hk : k + n < T) (Hd : d ≤ cacheWgOwedMax) : k + d + n < 2 ^ 31 := by
  unfold cacheWgOwedMax at *; omega

theorem cacheWg_ctr_bound_owed {k d n : Nat} {T : Nat} (Hbound : T + cacheWgOwedMax ≤ 2 ^ 31)
    (Hk : k < T) (Hd : d + n ≤ cacheWgOwedMax) : k + d + n < 2 ^ 31 := by
  unfold cacheWgOwedMax at *; omega

/-- `c.waitGroup.Add(1)` by a thread with its thread token, spending a goroutine slot
(`cacheWgSlot`) for a running token, with a fraction of the "open" token (no `Close` waits
meanwhile): the thread's token is deposited (the caller receives a fresh one at its `go`
statement, `wp_fork_tok`). -/
theorem wp_cacheWg_Add (c : Loc) (cf : CacheFields) (q : Qp)
    (Hbound : threadBound GF + cacheWgOwedMax ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isWaitGroup (cacheWgAddr c) cf.γwg cacheWgWGN ∗
        inv cacheWgN (cacheWgInv cf) ∗ cacheWgSlot cf ∗ cacheOpen cf q ∗ threadTok }}
      (App (Val (cacheWgAddr c @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); cacheWgRunning cf ∗ cacheOpen cf q }} := by
  iintro %Φ ⟨#Hsync, #Hwg, #Hinv, Hslot, Hopen, Htok⟩ HΦ
  iapply sync.WaitGroup.wp_Add (cacheWgAddr c) (W64 1) cf.γwg cacheWgWGN $$ [] [Hslot Hopen Htok HΦ]
  · iframe #
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro cacheWg_mask
  iintro Hmask
  inext
  iunfold cacheWgInv at Hi
  icases Hi with ⟨%ctr, %wn, %k, %d, Hwgo, Hwt, Hrun, Hk, Hoauth, Hcap, Hcauth, ⟨%j, Hbud⟩, Hbauth,
    %Hctr, %Hkd, Hwn⟩
  icases Hwn with (%Hw0 | ⟨-, Hop1⟩)
  rotate_left
  · iexfalso
    iapply cacheOpen_excl cf q $$ [$Hopen $Hop1]
  subst Hw0
  unfold cacheWgSlot
  ihave Hbud' := ownToks_add_2 1 j cf.γwb $$ [Hbud Hslot]
  · iframe
  icases threadToks_add_one_lt k $$ [Htok Hk] with ⟨%Hlt, Hk⟩
  · iframe
  icombine Hcauth Hcap gives %Hd
  have hb := cacheWg_ctr_bound (n := 1) Hbound Hlt Hd
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have hc : ((sint.nat ctr : Nat) : Int) = sint.Z ctr := Int.toNat_of_nonneg Hctr
  have hle : sint.Z ctr + 1 ≤ 2 ^ 31 - 1 := by omega
  have hn : sint.nat (ctr + W32 (sint.Z (W64 1))) = sint.nat ctr + 1 := by
    rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  iright
  iframe Hwt
  iintro Hwt Hwgo
  imod Hmask with -
  imod ownTokAuth_S cf.γwr k $$ Hrun with ⟨Hrun, Hrtok⟩
  imod Hclose $$ [Hwgo Hwt Hrun Hk Hoauth Hcap Hcauth Hbud' Hbauth] with -
  · inext
    unfold cacheWgInv
    iexists ctr + W32 (sint.Z (W64 1)), 0, k + 1, d
    rw [hn]
    iframe
    isplitr
    · ipureintro
      have : sint.Z (ctr + W32 (sint.Z (W64 1))) = sint.Z ctr + 1 := by
        rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
      omega
    isplitr
    · ipureintro; omega
    ileft; ipureintro; rfl
  imodintro
  iapply HΦ
  unfold cacheWgRunning
  iframe

/-- `c.waitGroup.Add(1)` for a goroutine that will keep its own thread token (the resync loop,
started by `NewDemux`): a slot and a capacity token for an owed running token. -/
theorem wp_cacheWg_AddOwed (c : Loc) (cf : CacheFields) (q : Qp)
    (Hbound : threadBound GF + cacheWgOwedMax ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isWaitGroup (cacheWgAddr c) cf.γwg cacheWgWGN ∗
        inv cacheWgN (cacheWgInv cf) ∗ cacheWgSlot cf ∗ cacheWgOwedCap cf ∗ cacheOpen cf q }}
      (App (Val (cacheWgAddr c @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); cacheWgRunningOwed cf ∗ cacheOpen cf q }} := by
  iintro %Φ ⟨#Hsync, #Hwg, #Hinv, Hslot, Hocap, Hopen⟩ HΦ
  iapply sync.WaitGroup.wp_Add (cacheWgAddr c) (W64 1) cf.γwg cacheWgWGN $$ [] [Hslot Hocap Hopen HΦ]
  · iframe #
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro cacheWg_mask
  iintro Hmask
  inext
  iunfold cacheWgInv at Hi
  icases Hi with ⟨%ctr, %wn, %k, %d, Hwgo, Hwt, Hrun, Hk, Hoauth, Hcap, Hcauth, ⟨%j, Hbud⟩, Hbauth,
    %Hctr, %Hkd, Hwn⟩
  icases Hwn with (%Hw0 | ⟨-, Hop1⟩)
  rotate_left
  · iexfalso
    iapply cacheOpen_excl cf q $$ [$Hopen $Hop1]
  subst Hw0
  unfold cacheWgSlot cacheWgOwedCap
  ihave Hbud' := ownToks_add_2 1 j cf.γwb $$ [Hbud Hslot]
  · iframe
  ihave Hcap' := ownToks_add_2 1 d cf.γwc $$ [Hcap Hocap]
  · iframe
  icases persistent_entails_left (threadToks_lt (GF := GF) k) $$ Hk with ⟨Hk, %Hlt⟩
  icombine Hcauth Hcap' gives %Hd
  have hb := cacheWg_ctr_bound_owed (n := 1) Hbound Hlt Hd
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have hc : ((sint.nat ctr : Nat) : Int) = sint.Z ctr := Int.toNat_of_nonneg Hctr
  have hle : sint.Z ctr + 1 ≤ 2 ^ 31 - 1 := by omega
  have hn : sint.nat (ctr + W32 (sint.Z (W64 1))) = sint.nat ctr + 1 := by
    rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  iright
  iframe Hwt
  iintro Hwt Hwgo
  imod Hmask with -
  imod ownTokAuth_S cf.γwo d $$ Hoauth with ⟨Hoauth, Hotok⟩
  imod Hclose $$ [Hwgo Hwt Hrun Hk Hoauth Hcap' Hcauth Hbud' Hbauth] with -
  · inext
    unfold cacheWgInv
    iexists ctr + W32 (sint.Z (W64 1)), 0, k, d + 1
    rw [hn]
    iframe
    isplitr
    · ipureintro
      have : sint.Z (ctr + W32 (sint.Z (W64 1))) = sint.Z ctr + 1 := by
        rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
      omega
    isplitr
    · ipureintro; omega
    ileft; ipureintro; rfl
  imodintro
  iapply HΦ
  unfold cacheWgRunningOwed
  iframe

/-- `c.waitGroup.Add(1)` by a running goroutine that keeps its own thread token (the watch loop,
with its owed running token, which shows the counter is not zero, so no `Close` needs excluding),
depositing a thread token for another running token: no slot is spent. The watch loop's
per-iteration `Add`: the token deposited is the loop's own, and the `go` statement that follows
gives it a fresh one (`wp_fork_tok`). -/
theorem wp_cacheWg_AddRunning (c : Loc) (cf : CacheFields)
    (Hbound : threadBound GF + cacheWgOwedMax ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isWaitGroup (cacheWgAddr c) cf.γwg cacheWgWGN ∗
        inv cacheWgN (cacheWgInv cf) ∗ cacheWgRunningOwed cf ∗ threadTok }}
      (App (Val (cacheWgAddr c @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); cacheWgRunningOwed cf ∗ cacheWgRunning cf }} := by
  iintro %Φ ⟨#Hsync, #Hwg, #Hinv, Hotok0, Htok⟩ HΦ
  iapply sync.WaitGroup.wp_Add (cacheWgAddr c) (W64 1) cf.γwg cacheWgWGN $$ [] [Hotok0 Htok HΦ]
  · iframe #
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro cacheWg_mask
  iintro Hmask
  inext
  iunfold cacheWgInv at Hi
  icases Hi with ⟨%ctr, %wn, %k, %d, Hwgo, Hwt, Hrun, Hk, Hoauth, Hcap, Hcauth, Hbud, Hbauth,
    %Hctr, %Hkd, Hwn⟩
  unfold cacheWgRunningOwed
  icombine Hoauth Hotok0 gives %Hle
  icases threadToks_add_one_lt k $$ [Htok Hk] with ⟨%Hlt, Hk⟩
  · iframe
  icombine Hcauth Hcap gives %Hd
  have hb := cacheWg_ctr_bound (n := 1) Hbound Hlt Hd
  have hc : ((sint.nat ctr : Nat) : Int) = sint.Z ctr := Int.toNat_of_nonneg Hctr
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have hle : sint.Z ctr + 1 ≤ 2 ^ 31 - 1 := by omega
  have hne : ctr ≠ W32 0 := by
    intro h; subst h
    have : sint.nat (W32 0) = 0 := rfl
    omega
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  ileft
  isplitr
  · ipureintro; exact hne
  iintro Hwgo
  have hn : sint.nat (ctr + W32 (sint.Z (W64 1))) = sint.nat ctr + 1 := by
    rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
  imod Hmask with -
  imod ownTokAuth_S cf.γwr k $$ Hrun with ⟨Hrun, Hrtok⟩
  imod Hclose $$ [Hwgo Hwt Hrun Hk Hoauth Hcap Hcauth Hbud Hbauth Hwn] with -
  · inext
    unfold cacheWgInv
    iexists ctr + W32 (sint.Z (W64 1)), wn, k + 1, d
    rw [hn]
    iframe
    isplitr
    · ipureintro
      have : sint.Z (ctr + W32 (sint.Z (W64 1))) = sint.Z ctr + 1 := by
        rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
      omega
    ipureintro; omega
  imodintro
  iapply HΦ
  unfold cacheWgRunning
  iframe

/-- `c.waitGroup.Done()`, with a running token: the goroutine gets its deposited thread token
back (to exit with). -/
theorem wp_cacheWg_Done (c : Loc) (cf : CacheFields) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isWaitGroup (cacheWgAddr c) cf.γwg cacheWgWGN ∗
        inv cacheWgN (cacheWgInv cf) ∗ cacheWgRunning cf }}
      (App (Val (cacheWgAddr c @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); threadTok }} := by
  iintro %Φ ⟨#Hsync, #Hwg, #Hinv, Hrtok⟩ HΦ
  iapply sync.WaitGroup.wp_Done (cacheWgAddr c) cf.γwg cacheWgWGN $$ [] [Hrtok HΦ]
  · iframe #
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro cacheWg_mask
  iintro Hmask
  inext
  iunfold cacheWgInv at Hi
  icases Hi with ⟨%ctr, %wn, %k, %d, Hwgo, Hwt, Hrun, Hk, Hoauth, Hcap, Hcauth, Hbud, Hbauth,
    %Hctr, %Hkd, Hwn⟩
  unfold cacheWgRunning
  icombine Hrun Hrtok gives %Hle
  have hc : ((sint.nat ctr : Nat) : Int) = sint.Z ctr := Int.toNat_of_nonneg Hctr
  have h1 : 1 ≤ sint.Z ctr := by omega
  have hn : sint.nat (ctr - W32 1) = sint.nat ctr - 1 := by word
  have hz : sint.Z (ctr - W32 1) = sint.Z ctr - 1 := by word
  have hlt : sint.Z ctr < 2 ^ 31 := by word
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  icases (threadToks_add k' 1).1 $$ Hk with ⟨Hk, Htok⟩
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; omega
  iintro Hwgo
  imod Hmask with -
  imod ownTokAuth_delete_S cf.γwr k' $$ Hrun Hrtok with Hrun
  imod Hclose $$ [Hwgo Hwt Hrun Hk Hoauth Hcap Hcauth Hbud Hbauth Hwn] with -
  · inext
    unfold cacheWgInv
    iexists ctr - W32 1, wn, k', d
    rw [hn]
    iframe
    ipureintro
    omega
  imodintro
  iapply HΦ
  iexact Htok

/-- `c.waitGroup.Done()`, with an owed running token: the capacity it spent comes back. -/
theorem wp_cacheWg_DoneOwed (c : Loc) (cf : CacheFields) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isWaitGroup (cacheWgAddr c) cf.γwg cacheWgWGN ∗
        inv cacheWgN (cacheWgInv cf) ∗ cacheWgRunningOwed cf }}
      (App (Val (cacheWgAddr c @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); cacheWgOwedCap cf }} := by
  iintro %Φ ⟨#Hsync, #Hwg, #Hinv, Hotok⟩ HΦ
  iapply sync.WaitGroup.wp_Done (cacheWgAddr c) cf.γwg cacheWgWGN $$ [] [Hotok HΦ]
  · iframe #
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro cacheWg_mask
  iintro Hmask
  inext
  iunfold cacheWgInv at Hi
  icases Hi with ⟨%ctr, %wn, %k, %d, Hwgo, Hwt, Hrun, Hk, Hoauth, Hcap, Hcauth, Hbud, Hbauth,
    %Hctr, %Hkd, Hwn⟩
  unfold cacheWgRunningOwed
  icombine Hoauth Hotok gives %Hle
  have hc : ((sint.nat ctr : Nat) : Int) = sint.Z ctr := Int.toNat_of_nonneg Hctr
  have h1 : 1 ≤ sint.Z ctr := by omega
  have hn : sint.nat (ctr - W32 1) = sint.nat ctr - 1 := by word
  have hz : sint.Z (ctr - W32 1) = sint.Z ctr - 1 := by word
  have hlt : sint.Z ctr < 2 ^ 31 := by word
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  icases ownToks_add_1 1 d' cf.γwc $$ Hcap with ⟨Hcap, Hocap⟩
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; omega
  iintro Hwgo
  imod Hmask with -
  imod ownTokAuth_delete_S cf.γwo d' $$ Hoauth Hotok with Hoauth
  imod Hclose $$ [Hwgo Hwt Hrun Hk Hoauth Hcap Hcauth Hbud Hbauth Hwn] with -
  · inext
    unfold cacheWgInv
    iexists ctr - W32 1, wn, k, d'
    rw [hn]
    iframe
    ipureintro
    omega
  imodintro
  iapply HΦ
  unfold cacheWgOwedCap
  iexact Hocap

/-! ### The revision bound

The store has several writers (the watch loop's `Restore`, every iteration's `applyStorage`
goroutine, which may still drain its stopped watcher's buffered responses while later iterations
run), so `Restore`'s premise, that its revision is not below the store's latest, is about every
revision any of them can move the store to. The cache keeps a ghost **revision bound** (`γb`, a
`monoNat`) that the watch loop alone advances (`cacheBound`, its authority): before each
`Broadcast`, to the revisions of the response (`cacheCert`: every batch the demux holds, and every
progress notification, is at most the bound), and before each `Restore`, to the `Get`'s revision.
The store's revision certificate (`cacheRev`, its `R`) says the revision is at most the bound, so
the store's latest revision always is; and the loop knows etcd has reached the bound
(`etcdReached`), so its linearizable `Get` returns at least the bound: at least every revision
the store can be at, now or after any pending drain. -/

/-- A lower bound on the cache's revision bound (persistent, downward closed, free at `≤ 0`). -/
def cacheBoundLb (cf : CacheFields) (r : w64) : IProp GF :=
  iprop(⌜sint.Z r ≤ 0⌝ ∨ monoNatLbOwn cf.γb (sint.nat r))

instance cacheBoundLb_persistent (cf : CacheFields) (r : w64) :
    Persistent (cacheBoundLb (GF := GF) cf r) := by
  unfold cacheBoundLb; infer_instance

instance cacheBoundLb_timeless (cf : CacheFields) (r : w64) :
    Timeless (cacheBoundLb (GF := GF) cf r) := by
  unfold cacheBoundLb monoNatLbOwn; infer_instance

theorem cacheBoundLb_mono (cf : CacheFields) (r r' : w64) (h : sint.Z r' ≤ sint.Z r) :
    cacheBoundLb (GF := GF) cf r ⊢ cacheBoundLb cf r' := by
  unfold cacheBoundLb
  iintro (%H | #H)
  · ileft; ipureintro; omega
  · by_cases h0 : sint.Z r' ≤ 0
    · ileft; ipureintro; exact h0
    · iright
      iapply monoNatLbOwn_le (sint.nat r') (Int.toNat_le_toNat h) $$ H

/-- **The store's gap certificate** in the cache (its `G`): etcd had no event under the prefix
after the snapshot's revision `a` up to `b` (`etcdQuiet`, the demux's quiet certificate). With
it, a `Get` answers etcd's state at the revision asked for, not only at the snapshot's
(`cacheGetOk`). -/
def cacheGap (pfx : GoString) (a : w64) (b : Int) : IProp GF := etcdQuiet pfx (sint.Z a) b

instance cacheGap_persistent (pfx : GoString) (a : w64) (b : Int) :
    Persistent (cacheGap (GF := GF) pfx a b) := by
  unfold cacheGap; infer_instance

/-- An empty gap. -/
theorem cacheGap_nil (pfx : GoString) (a : w64) (b : Int) (h : b ≤ sint.Z a) :
    ⊢ cacheGap (GF := GF) pfx a b := by
  unfold cacheGap; exact etcdQuiet_nil pfx _ b h

/-- A quiet interval from at or below the snapshot's revision is a gap (`etcdStep_restrict`). -/
theorem cacheGap_of_quiet (pfx : GoString) (a' : Int) (a : w64) (b : Int) (h : a' ≤ sint.Z a) :
    etcdQuiet (GF := GF) pfx a' b ⊢ cacheGap pfx a b := by
  unfold cacheGap; exact etcdQuiet_mono pfx a' (sint.Z a) b b h (Int.le_refl _)

/-- A batch's step from at or below the snapshot's revision makes the gap up to the batch. -/
theorem cacheGap_of_step (pfx : GoString) (p a B : w64) (cs : List EtcdEv) (h : sint.Z p ≤ sint.Z a) :
    EtcdStep (GF := GF) p B pfx cs ⊢ cacheGap pfx a (sint.Z B - 1) := by
  unfold cacheGap; exact etcdQuiet_of_step pfx p B cs _ h

/-- **Elimination**: a revision of a snapshot's gap ends a step without events from the
snapshot's revision (`etcdStep_restrict`). -/
theorem cacheGap_at (pfx : GoString) (a : w64) (b : Int) (x : w64)
    (hx : sint.Z a < sint.Z x ∧ sint.Z x ≤ b) :
    cacheGap (GF := GF) pfx a b ⊢ EtcdStep a x pfx [] := by
  unfold cacheGap
  iintro #H
  icases etcdQuiet_at pfx _ b x hx $$ H with ⟨%q, %hq, #Hs⟩
  iapply (etcdStep_restrict q a x x pfx [] hq hx.1 (Or.inr ⟨rfl, rfl⟩)) $$ Hs

/-- **The store's revision certificate** in the cache (its `R`): etcd has reached `r`, and `r` is
at most the cache's revision bound. -/
def cacheRev (cf : CacheFields) (r : w64) : IProp GF :=
  iprop(etcdReached r ∗ cacheBoundLb cf r)

instance cacheRev_persistent (cf : CacheFields) (r : w64) :
    Persistent (cacheRev (GF := GF) cf r) := by
  unfold cacheRev; infer_instance

instance cacheRev_timeless (cf : CacheFields) (r : w64) :
    Timeless (cacheRev (GF := GF) cf r) := by
  unfold cacheRev; infer_instance

/-- **The demux's certificate** in the cache: etcd's step (`etcdStepCertBody`, as
`etcdStepCert`), and the batch's revision at most the revision bound; a progress notification's
revision, `cacheRev`. -/
def cacheCert (cf : CacheFields) : DemuxCert GF where
  cert p b := iprop(etcdStepCertBody cf.pfx p b ∗ cacheBoundLb cf (batchRev b))
  timeless := fun _ _ => by infer_instance
  prog := cacheRev cf
  prog_timeless := fun _ => inferInstance
  prog_mono := fun r r' h => by
    unfold cacheRev
    iintro ⟨H1, H2⟩
    isplitl [H1]
    · iapply etcdReached_mono r r' h $$ H1
    · iapply cacheBoundLb_mono cf r r' h $$ H2
  prog_zero := by
    unfold cacheRev cacheBoundLb
    isplitl
    · iapply etcdReached_zero
    · ileft; ipureintro; decide
  cert_prog := fun p b => by
    unfold cacheRev etcdStepCertBody
    iintro ⟨⟨%cs, -, -, -, H1⟩, H2⟩
    iframe H1 H2
  quiet := etcdQuiet cf.pfx
  quiet_timeless := fun _ _ => inferInstance
  quiet_mono := etcdQuiet_mono cf.pfx
  quiet_nil := etcdQuiet_nil cf.pfx
  cert_quiet := fun p b a hp => by
    iintro ⟨H, -⟩
    iapply etcdQuiet_of_cert cf.pfx p b a hp $$ H

/-- The cache's demux certificate is stronger than etcd's (`etcdStepCert`), the one `Watch`'s
statement and the delivery theorem are about. -/
theorem cacheCert_cert (cf : CacheFields) (p : w64) (b : Batch) :
    (cacheCert (GF := GF) cf).cert p b ⊢ (etcdStepCert cf.pfx).cert p b := by
  show iprop(etcdStepCertBody cf.pfx p b ∗ cacheBoundLb cf (batchRev b)) ⊢ etcdStepCertBody cf.pfx p b
  iintro ⟨H, -⟩; iexact H

theorem cacheCert_prog (cf : CacheFields) (r : w64) :
    (cacheCert (GF := GF) cf).prog r ⊢ (etcdStepCert cf.pfx).prog r := by
  show cacheRev cf r ⊢ etcdReached r
  unfold cacheRev
  iintro ⟨H, -⟩; iexact H

/-- **The revision bound's authority**, the watch loop's: the bound is `B`, which etcd has
reached. -/
def cacheBound (cf : CacheFields) (B : w64) : IProp GF :=
  iprop(monoNatAuthOwn cf.γb 1 (sint.nat B) ∗ etcdReached B ∗ ⌜0 ≤ sint.Z B⌝)

/-- Raise the revision bound to a revision `r` etcd has reached (or keep it), for a lower bound. -/
theorem cacheBound_raise (cf : CacheFields) (B r : w64) :
    cacheBound (GF := GF) cf B ∗ etcdReached r ⊢
      |==> ∃ B', cacheBound cf B' ∗ cacheBoundLb cf r ∗ ⌜sint.Z B ≤ sint.Z B'⌝ := by
  unfold cacheBound cacheBoundLb
  iintro ⟨⟨Ha, #HB, %HB0⟩, #Hr⟩
  by_cases h : sint.Z r ≤ sint.Z B
  · ihave #Hlb := monoNatLbOwn_get $$ Ha
    imodintro
    iexists B
    iframe Ha HB
    isplitr
    · ipureintro; exact HB0
    isplitl
    · by_cases h0 : sint.Z r ≤ 0
      · ileft; ipureintro; exact h0
      · iright; iapply monoNatLbOwn_le (sint.nat r) (Int.toNat_le_toNat h) $$ Hlb
    · ipureintro; exact Int.le_refl _
  · imod mono_nat_own_update (sint.nat r) (Int.toNat_le_toNat (Int.le_of_lt (Int.not_le.1 h))) $$ Ha
      with ⟨Ha, #Hlb⟩
    imodintro
    iexists r
    iframe Ha Hr
    isplitr
    · ipureintro; omega
    isplitl
    · iright; iexact Hlb
    · ipureintro; omega

/-- Raise the revision bound over a list of revisions etcd has reached. -/
theorem cacheBound_raise_list (cf : CacheFields) :
    ∀ (B : w64) (xs : List w64), cacheBound (GF := GF) cf B ∗ (□ ∀ x, ⌜x ∈ xs⌝ -∗ etcdReached x) ⊢
      |==> ∃ B', cacheBound cf B' ∗ (□ ∀ x, ⌜x ∈ xs⌝ -∗ cacheBoundLb cf x)
  | B, [] => by
    iintro ⟨Hb, -⟩
    imodintro
    iexists B
    iframe Hb
    imodintro
    iintro %x %Hx
    simp at Hx
  | B, x :: xs => by
    iintro ⟨Hb, #Hall⟩
    ihave #Hx : etcdReached x $$ []
    · iapply Hall; ipureintro; exact List.mem_cons_self
    imod cacheBound_raise cf B x $$ [$Hb $Hx] with ⟨%B1, Hb, #Hlbx, -⟩
    imod cacheBound_raise_list cf B1 xs $$ [Hb] with ⟨%B2, Hb, #Hlbs⟩
    · iframe Hb
      imodintro
      iintro %y %Hy
      iapply Hall; ipureintro; exact List.mem_cons_of_mem _ Hy
    imodintro
    iexists B2
    iframe Hb
    imodintro
    iintro %y %Hy
    rcases List.mem_cons.1 Hy with rfl | Hy
    · iexact Hlbx
    · iapply Hlbs; ipureintro; exact Hy

/-- A certificate chain of etcd's steps whose batches are all at most the bound is one of the
cache's. -/
theorem certChain_cacheCert (cf : CacheFields) :
    ∀ (last : Int) (bs : List Batch),
    certChain (GF := GF) (etcdStepCert cf.pfx) last bs ∗
      (□ ∀ b, ⌜b ∈ bs⌝ -∗ cacheBoundLb cf (batchRev b)) ⊢
    certChain (cacheCert cf) last bs
  | _, [] => by iintro -; iapply certChain_nil
  | last, b :: bs => by
    rw [certChain_cons, certChain_cons]
    have hcert : ∀ p b, (etcdStepCert (GF := GF) cf.pfx).cert p b = etcdStepCertBody cf.pfx p b :=
      fun _ _ => rfl
    simp only [hcert]
    iintro ⟨⟨⟨%p, %Hp, #Hc⟩, Hch⟩, #Hlb⟩
    isplitl []
    · iexists p
      isplitr
      · ipureintro; exact Hp
      imodintro
      simp only [cacheCert]
      isplitl
      · iexact Hc
      · iapply Hlb; ipureintro; exact List.mem_cons_self
    · iapply certChain_cacheCert cf (sint.Z (batchRev b)) bs $$ [$Hch]
      imodintro
      iintro %b' %Hb'
      iapply Hlb; ipureintro; exact List.mem_cons_of_mem _ Hb'

/-- **Certifying a response for the cache's demux**: etcd's certificates of the response (what the
watch gives, `respCert (etcdStepCert pfx)`), and the revision bound raised to the response's
revisions (each of which etcd has reached). -/
theorem respCert_cacheCert (cf : CacheFields) (c : DemuxCore) (r : RespModel) (B : w64) :
    respCert (GF := GF) (etcdStepCert cf.pfx) c r ∗ cacheBound cf B ⊢
      |==> ∃ B', respCert (cacheCert cf) c r ∗ cacheBound cf B' := by
  unfold respCert
  split
  · iintro ⟨⟨%Hb, #Hp, #Hq⟩, Hbd⟩
    have hp : (etcdStepCert (GF := GF) cf.pfx).prog r.hdrRev = etcdReached r.hdrRev := rfl
    rw [hp]
    imod cacheBound_raise cf B r.hdrRev $$ [$Hbd $Hp] with ⟨%B', Hbd, #Hlb, -⟩
    imodintro
    iexists B'
    iframe Hbd
    isplitr
    · ipureintro; exact Hb
    isplitr
    · imodintro
      have hc : (cacheCert (GF := GF) cf).prog r.hdrRev = cacheRev cf r.hdrRev := rfl
      rw [hc]
      unfold cacheRev
      iframe Hp Hlb
    · have hq : (cacheCert (GF := GF) cf).quiet c.lastRev (sint.Z r.hdrRev) =
          (etcdStepCert cf.pfx).quiet c.lastRev (sint.Z r.hdrRev) := rfl
      rw [hq]; iexact Hq
  · split
    · iintro ⟨-, Hbd⟩
      imodintro
      iexists B
      iframe Hbd
    · iintro ⟨#Hch, Hbd⟩
      ihave #Hprog := certChain_prog (C := etcdStepCert cf.pfx) _ _ $$ Hch
      have hp : ∀ x, (etcdStepCert (GF := GF) cf.pfx).prog x = etcdReached x := fun _ => rfl
      simp only [hp]
      imod cacheBound_raise_list cf B ((splitBatches r.events).map batchRev) $$ [Hbd] with
        ⟨%B', Hbd, #Hlbs⟩
      · iframe Hbd
        imodintro
        iintro %x %Hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 Hx
        iapply Hprog; ipureintro; exact hb
      imodintro
      iexists B'
      iframe Hbd
      iapply certChain_cacheCert cf _ _ $$ [$Hch]
      imodintro
      iintro %b %Hb
      iapply Hlbs; ipureintro; exact List.mem_map_of_mem Hb

/-- `respCert_cacheCert` for a certificate needed only under a condition (`Broadcast`'s, for a
response it accepts). -/
theorem respCert_cacheCert_cond (cf : CacheFields) (c : DemuxCore) (r : RespModel) (B : w64)
    (φ : Prop) :
    (□ (⌜φ⌝ -∗ respCert (GF := GF) (etcdStepCert cf.pfx) c r)) ∗ cacheBound cf B ⊢
      |==> ∃ B', (□ (⌜φ⌝ -∗ respCert (cacheCert cf) c r)) ∗ cacheBound cf B' := by
  by_cases h : φ
  · iintro ⟨#Hc, Hbd⟩
    ihave #Hc1 := Hc $$ %h
    imod respCert_cacheCert cf c r B $$ [$Hc1 $Hbd] with ⟨%B', #Hc2, Hbd⟩
    imodintro
    iexists B'
    iframe Hbd
    imodintro
    iintro -
    iexact Hc2
  · iintro ⟨-, Hbd⟩
    imodintro
    iexists B
    iframe Hbd
    imodintro
    iintro %h'
    exact absurd h' h

/-- The demux's writer for the cache (`cacheCert`), with its invariant across watches, and the
revision bound's authority. -/
def cacheWriter (cf : CacheFields) (γd : DemuxNames) (cap : Nat) (c : DemuxCore) : IProp GF :=
  iprop(demuxWriter cf.demux γd cap (cacheCert cf) c ∗ WriterOk cf.pfx c ∗
    ∃ B : w64, cacheBound cf B)

/-- What a log `L` of responses on `Cache.Watch`'s channel is: a log the watcher's producer had,
with its delivery facts and certificates (`demuxPubBody … none`); or such a log closed by a
compaction at `n` followed by the compaction's cancel response; or the single cancel response of
a request `validateWatch` rejected. -/
def cacheWatchLog (C : DemuxCert GF) (pred : Option (GoString → Bool)) (sr : w64)
    (L : List RespModel) : IProp GF :=
  iprop(demuxPubBody C pred sr none L ∨
    (∃ (L0 : List RespModel) (n : w64), ⌜L = L0 ++ [cancelModel n]⌝ ∗
      demuxPubBody C pred sr (some (some n)) L0) ∨
    ⌜∃ r, L = [r] ∧ r.canceled = true ∧ r.events = []⌝)

instance cacheWatchLog_persistent (C : DemuxCert GF) (pred : Option (GoString → Bool)) (sr : w64)
    (L : List RespModel) : Persistent (cacheWatchLog C pred sr L) := by
  unfold cacheWatchLog; infer_instance

omit EM package_sem in
/-- `cacheWatchLog`'s cases: the watcher's publication of an open log; a log closed by the demux's
cancel at `n` (the publication of its responses before); a single cancel response. -/
theorem cacheWatchLog_cases {C : DemuxCert GF} {pred : Option (GoString → Bool)} {sr : w64}
    {L : List RespModel} :
    cacheWatchLog C pred sr L ⊢ demuxPubBody C pred sr none L ∨
      (∃ (L0 : List RespModel) (n : w64), ⌜L = L0 ++ [cancelModel n]⌝ ∗
        demuxPubBody C pred sr (some (some n)) L0) ∨
      ⌜∃ r, L = [r] ∧ r.canceled = true ∧ r.events = []⌝ := by
  unfold cacheWatchLog; iintro H; iexact H

/-- Certificate chains are monotone in the certificate. -/
theorem certChain_mono (C C' : DemuxCert GF) (h : ∀ p b, C.cert p b ⊢ C'.cert p b) :
    ∀ (last : Int) (bs : List Batch), certChain C last bs ⊢ certChain C' last bs
  | _, [] => by iintro -; iapply certChain_nil
  | last, b :: bs => by
    rw [certChain_cons, certChain_cons]
    iintro ⟨⟨%p, %Hp, #Hc⟩, Hch⟩
    isplitl []
    · iexists p
      isplitr
      · ipureintro; exact Hp
      imodintro
      iapply h $$ Hc
    · iapply certChain_mono C C' h _ bs $$ Hch

/-- A watcher's publication is monotone in the certificate. -/
theorem demuxPubBody_mono (C C' : DemuxCert GF) (hc : ∀ p b, C.cert p b ⊢ C'.cert p b)
    (hp : ∀ r, C.prog r ⊢ C'.prog r) (hq : ∀ a b, C.quiet a b ⊢ C'.quiet a b)
    (pred : Option (GoString → Bool)) (sr : w64)
    (oc : Option (Option w64)) (L : List RespModel) :
    demuxPubBody C pred sr oc L ⊢ demuxPubBody C' pred sr oc L := by
  unfold demuxPubBody
  iintro ⟨%s, %v, %p₀, %Hpure, Hch, #Hprog, #Hq⟩
  iexists s, v, p₀
  isplitr
  · ipureintro; exact Hpure
  isplitl [Hch]
  · iapply certChain_mono C C' hc $$ Hch
  isplitr
  · imodintro; iapply hp $$ Hprog
  icases Hq with (%h | #Hq)
  · ileft; ipureintro; exact h
  · iright; imodintro; iapply hq $$ Hq

/-- The cache's demux publications give etcd's (`etcdStepCert`). -/
theorem demuxPubBody_cacheCert (cf : CacheFields) (pred : Option (GoString → Bool)) (sr : w64)
    (oc : Option (Option w64)) (L : List RespModel) :
    demuxPubBody (cacheCert cf) pred sr oc L ⊢ demuxPubBody (etcdStepCert (GF := GF) cf.pfx) pred sr oc L :=
  demuxPubBody_mono _ _ (cacheCert_cert cf) (cacheCert_prog cf)
    (fun a b => by
      rw [show (cacheCert (GF := GF) cf).quiet a b = (etcdStepCert cf.pfx).quiet a b from rfl]) pred sr oc L

/-- The `i`-th response `v` on `Cache.Watch`'s channel: modelled by `r`, the `i`-th of a log `L`
(of the monotone log `fwd`) that is a `cacheWatchLog`. -/
def cacheWatchElem (γ : CacheWatchNames) (C : DemuxCert GF) (pred : Option (GoString → Bool))
    (sr : w64) (i : Int) (v : go_etcd_io.etcd.client.v3.WatchResponse) : IProp GF :=
  iprop(∃ (L : List RespModel) (r : RespModel), respAt v r ∗
    ⌜L.length = i.toNat + 1 ∧ L[i.toNat]? = some r⌝ ∗ monoListLbOwn γ.fwd L ∗
    cacheWatchLog C pred sr L)

/-- `rc` is a channel `Cache.Watch` returned (persistent), for certificates `C`, key filter
`pred` and start revision `sr`. -/
def isCacheWatchChan (rc : Loc) (γ : CacheWatchNames) (C : DemuxCert GF)
    (pred : Option (GoString → Bool)) (sr : w64) : IProp GF :=
  isSpsc γ.spsc rc (cacheWatchElem γ C pred sr) (fun _ => iprop(True))

instance isCacheWatchChan_persistent (rc : Loc) (γ : CacheWatchNames) (C : DemuxCert GF)
    (pred : Option (GoString → Bool)) (sr : w64) :
    Persistent (isCacheWatchChan (GF := GF) rc γ C pred sr) := by
  unfold isCacheWatchChan; infer_instance

/-- The consumer of `Cache.Watch`'s channel: it has received the responses `rs`, a
`cacheWatchLog` (when not empty). -/
def cacheWatchConsumer (γ : CacheWatchNames) (C : DemuxCert GF) (pred : Option (GoString → Bool))
    (sr : w64) (rs : List RespModel) : IProp GF :=
  iprop(∃ vs : List go_etcd_io.etcd.client.v3.WatchResponse, spscConsumer γ.spsc vs ∗
    ⌜vs.length = rs.length⌝ ∗ monoListLbOwn γ.fwd rs ∗ (⌜rs = []⌝ ∨ cacheWatchLog C pred sr rs))

omit EM package_sem in
/-- The log a cache watch's consumer received (persistent). -/
theorem cacheWatchConsumer_log (γ : CacheWatchNames) (C : DemuxCert GF)
    (pred : Option (GoString → Bool)) (sr : w64) (rs : List RespModel) :
    cacheWatchConsumer γ C pred sr rs ⊢
      cacheWatchConsumer γ C pred sr rs ∗ (⌜rs = []⌝ ∨ cacheWatchLog C pred sr rs) := by
  iintro H
  iunfold cacheWatchConsumer at H
  icases H with ⟨%vs, Hc, %Hl, #Hlb, #Hlog⟩
  isplitl
  · iunfold cacheWatchConsumer
    iexists vs
    iframe Hc Hlb Hlog
    ipureintro; exact Hl
  · iexact Hlog

/-- What `Cache.Watch`'s caller needs: one of the demux's tokens (the watch's goroutine registers,
sends progress notifications and unregisters with it) and a goroutine slot of the cache's wait
group (both kept by the goroutine). -/
def cacheWatchSlot (cf : CacheFields) (γd : DemuxNames) (cap : Nat) : IProp GF :=
  iprop(demuxHandle cf.demux γd cap (cacheCert cf) ∗ cacheWgSlot cf)

/-- A watch slot's two parts: one of the demux's handles (`RequestProgress` takes one too), and a
slot of the cache's wait group. -/
theorem cacheWatchSlot_parts (cf : CacheFields) (γd : DemuxNames) (cap : Nat) :
    cacheWatchSlot (GF := GF) cf γd cap ⊢ demuxHandle cf.demux γd cap (cacheCert cf) ∗ cacheWgSlot cf := by
  unfold cacheWatchSlot
  iintro H; iexact H

/-- A log published by the demux with nothing in it (`newWatcher`'s premise, for the watcher
`Watch` registers with start `sr`). -/
theorem demuxPubBody_nil (C : DemuxCert GF) (pred : Option (GoString → Bool)) (sr : w64) :
    ⊢ demuxPubBody C pred sr none [] := by
  unfold demuxPubBody
  iexists sr, View.mk [] (W64 0) sr .active, sint.Z sr - 1
  isplitr
  · ipureintro
    refine ⟨Or.inr rfl, ?_, Or.inr (by omega), fun m h => by cases h⟩
    exact Delivered.init pred sr _ ⟨(fun _ h => by cases h), List.Pairwise.nil,
      (fun _ h => by cases h)⟩ (fun _ h => by cases h) rfl (fun m h => by cases h)
  have h0 : streamRange sr (View.mk [] (W64 0) sr .active).n
      (View.mk [] (W64 0) sr .active).stream = [] := rfl
  rw [h0]
  isplitr
  · iapply certChain_nil
  isplitr
  · imodintro; iapply C.prog_zero
  · ileft; ipureintro; exact Or.inr (Or.inl rfl)

/-- **Receiving** on `Cache.Watch`'s channel: with `ok`, the next response, the received log
(`rs ++ [r]`) still a `cacheWatchLog`; without, the channel was closed. -/
theorem wp_cacheWatch_receive (rc : Loc) (γ : CacheWatchNames) (C : DemuxCert GF)
    (pred : Option (GoString → Bool)) (sr : w64) (rs : List RespModel) :
    {{ isCacheWatchChan rc γ C pred sr ∗ cacheWatchConsumer γ C pred sr rs }}
      (App (Val (chan.receive go_etcd_io.etcd.client.v3.WatchResponse.ty)) (Val #rc))
    {{ (v : go_etcd_io.etcd.client.v3.WatchResponse) (ok : Bool), RET (PairV #v #ok);
        if ok then iprop(∃ r : RespModel, respAt v r ∗ cacheWatchConsumer γ C pred sr (rs ++ [r]))
        else iprop(⌜v = zero_val go_etcd_io.etcd.client.v3.WatchResponse⌝) }} := by
  iintro %Φ ⟨#Hch, Hcons⟩ HΦ
  unfold cacheWatchConsumer
  icases Hcons with ⟨%vs, Hcons, %Hlen, #Hlb, #Hlog⟩
  unfold isCacheWatchChan
  iapply wp_spsc_receive γ.spsc rc (cacheWatchElem γ C pred sr) (fun _ => iprop(True)) vs
    $$ [$Hch $Hcons]
  inext
  iintro %v %ok H
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases H with ⟨-, %Hv⟩
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; exact Hv
  · simp only [↓reduceIte]
    icases H with ⟨HP, Hcons⟩
    unfold cacheWatchElem
    icases HP with ⟨%L, %r, #Hr, %HL, #HlbL, #HlogL⟩
    have hi : ((vs.length : Int)).toNat = rs.length := by rw [Hlen]; simp
    rw [hi] at HL
    ihave %Hpre := mono_list_lb_valid γ.fwd rs L $$ Hlb HlbL
    have hL : L = rs ++ [r] := by
      rcases Hpre with ⟨t, ht⟩ | hp
      · subst ht
        have ht1 : t.length = 1 := by simp at HL; omega
        obtain ⟨x, rfl⟩ : ∃ x, t = [x] := by
          cases t with
          | nil => simp at ht1
          | cons x t' => cases t' with
            | nil => exact ⟨x, rfl⟩
            | cons _ _ => simp at ht1
        have : (rs ++ [x])[rs.length]? = some x := by simp
        rw [HL.2] at this
        cases this; rfl
      · have := hp.length_le; omega
    subst hL
    iapply HΦ
    simp only [↓reduceIte]
    iexists r
    iframe Hr
    iexists vs ++ [v]
    iframe Hcons
    iframe HlbL
    isplitr
    · ipureintro; simp [Hlen]
    iright; iexact HlogL

/-- **A watch's progress notifications are quiet** (the client's form of the demux's
`progressQuiet`, as etcd's own watch states a progress notification, `watchRespOk`): each response
of `L` without events at a positive revision `p` is at most `c`, the revision of the last batch of
`bs` at or below `p` (`p₀` if none), or ends a step without events under the prefix from at most
`c`: etcd had no event under the prefix after `c` up to `p`. -/
def watchProgressQuiet (pfx : GoString) (p₀ : Int) (bs : List Batch) (L : List RespModel) :
    IProp GF :=
  iprop(□ ∀ r, ⌜r ∈ L ∧ r.events = [] ∧ 0 < sint.Z r.hdrRev⌝ -∗
    ⌜sint.Z r.hdrRev ≤
      chainEnd p₀ (bs.filter (fun b => decide (sint.Z (batchRev b) ≤ sint.Z r.hdrRev)))⌝ ∨
    ∃ q : w64, ⌜sint.Z q ≤
      chainEnd p₀ (bs.filter (fun b => decide (sint.Z (batchRev b) ≤ sint.Z r.hdrRev)))⌝ ∗
      EtcdStep q r.hdrRev pfx [])

instance watchProgressQuiet_persistent (pfx : GoString) (p₀ : Int) (bs : List Batch)
    (L : List RespModel) : Persistent (watchProgressQuiet (GF := GF) pfx p₀ bs L) := by
  unfold watchProgressQuiet; infer_instance

/-- The demux's quiet certificate at etcd's (`etcdQuiet`), at the notification's own revision. -/
theorem watchProgressQuiet_of (pfx : GoString) (p₀ : Int) (bs : List Batch) (L : List RespModel) :
    progressQuiet (GF := GF) (etcdStepCert pfx) p₀ bs L ⊢ watchProgressQuiet pfx p₀ bs L := by
  iintro #H
  unfold watchProgressQuiet
  imodintro
  iintro %r %hr
  have h := progressQuiet_at (etcdStepCert (GF := GF) pfx) p₀ bs L r hr
  rw [etcdStepCert_quiet] at h
  ihave #Hq := h $$ H
  iapply etcdQuiet_step pfx _ r.hdrRev $$ Hq

/-- **Elimination**: a progress notification of the log at `p` is at most the last batch of `bs`
at or below it (`p₀` if none), or ends a step without events from at most that batch. -/
theorem watchProgressQuiet_at (pfx : GoString) (p₀ : Int) (bs : List Batch) (L : List RespModel)
    (r : RespModel) (hr : r ∈ L ∧ r.events = [] ∧ 0 < sint.Z r.hdrRev) :
    watchProgressQuiet (GF := GF) pfx p₀ bs L ⊢
      ⌜sint.Z r.hdrRev ≤
        chainEnd p₀ (bs.filter (fun b => decide (sint.Z (batchRev b) ≤ sint.Z r.hdrRev)))⌝ ∨
      ∃ q : w64, ⌜sint.Z q ≤
        chainEnd p₀ (bs.filter (fun b => decide (sint.Z (batchRev b) ≤ sint.Z r.hdrRev)))⌝ ∗
        EtcdStep q r.hdrRev pfx [] := by
  unfold watchProgressQuiet
  iintro #H
  iapply H $$ %r %hr

/-- **The `Watch` delivery theorem** (for one log, `Cache.Watch`'s certificates and key filter): the
events of a log the demux delivered to a watch on `[key, rangeEnd)` from `sr` are exactly the events
of etcd's batches `bs` whose keys the filter accepts, in order (no gap, no duplicate); the log is
in order (`SentOrdered`: events increasing from response to response, progress notifications at or
above everything before and below everything after); `bs` are batches of one revision each,
increasing; each batch is certified by etcd's step from at most the previous batch's revision
(`certChain (etcdStepCert pfx) p₀ bs`: its events are etcd's, and nothing under the prefix
changed in between), the first one from `p₀`; for a start `sr ≠ 0`, `p₀ < sr ≤` every batch's
revision: nothing etcd did under the prefix from `sr` on was missed; and each progress
notification (at a positive revision `p`) is quiet (`watchProgressQuiet`: nothing under the prefix
after the last batch of `bs` at or below `p` up to `p`). -/
theorem cacheWatch_delivery (pfx key rangeEnd : GoString) (sr : w64) (L : List RespModel) :
    demuxPubBody (GF := GF) (etcdStepCert pfx) (some (keyPredForRange key rangeEnd)) sr none L ⊢
      ∃ (bs : List Batch) (p₀ : Int),
        ⌜eventsOf L = bs.flatten.filter (fun e => keyPredForRange key rangeEnd e.key) ∧
          SentOrdered L ∧ StreamOk bs ∧
          (sr ≠ W64 0 → p₀ < sint.Z sr ∧ ∀ b ∈ bs, sint.Z sr ≤ sint.Z (batchRev b))⌝ ∗
        certChain (etcdStepCert pfx) p₀ bs ∗ watchProgressQuiet pfx p₀ bs L := by
  unfold demuxPubBody
  iintro ⟨%s, %v, %p₀, %Hf, #Hc, -, #Hq⟩
  obtain ⟨hsr, hD, hp₀, -⟩ := Hf
  ihave #Hpq : watchProgressQuiet pfx p₀ (streamRange s v.n v.stream) L $$ []
  · iapply watchProgressQuiet_of
    iapply pub_progressQuiet _ s v L p₀ hD $$ Hc
    icases Hq with (%h | #Hq)
    · ileft; ipureintro
      rcases h with h | h | h
      · exact absurd rfl h
      · exact Or.inl h
      · exact Or.inr h
    · iright; iexact Hq
  iexists streamRange s v.n v.stream, p₀
  iframe Hc Hpq
  ipureintro
  refine ⟨hD.events, hD.ordered, hD.stream_ok.sublist (List.filter_sublist ..), fun h => ?_⟩
  have hs : s = sr := by rcases hsr with h0 | h0; exact absurd h0 h; exact h0
  subst hs
  refine ⟨by rcases hp₀ with h0 | h0; exact absurd h0 h; exact h0, fun b hb => ?_⟩
  exact (streamRange_mem hb).2.1

/-- The same after a compaction at `n`: the log before the cancel response is complete up to `n`
(its batches are below `n`). -/
theorem cacheWatch_delivery_compacted (pfx key rangeEnd : GoString) (sr n : w64)
    (L : List RespModel) :
    demuxPubBody (GF := GF) (etcdStepCert pfx) (some (keyPredForRange key rangeEnd)) sr
        (some (some n)) L ⊢
      ∃ (bs : List Batch) (p₀ : Int),
        ⌜eventsOf L = bs.flatten.filter (fun e => keyPredForRange key rangeEnd e.key) ∧
          SentOrdered L ∧ StreamOk bs ∧ (∀ b ∈ bs, sint.Z (batchRev b) < sint.Z n) ∧
          (sr ≠ W64 0 → p₀ < sint.Z sr ∧ ∀ b ∈ bs, sint.Z sr ≤ sint.Z (batchRev b))⌝ ∗
        certChain (etcdStepCert pfx) p₀ bs := by
  unfold demuxPubBody
  iintro ⟨%s, %v, %p₀, %Hf, #Hc, -⟩
  obtain ⟨hsr, hD, hp₀, hn⟩ := Hf
  have hn' : n = v.n := hn n rfl
  subst hn'
  iexists streamRange s v.n v.stream, p₀
  iframe Hc
  ipureintro
  refine ⟨hD.events, hD.ordered, hD.stream_ok.sublist (List.filter_sublist ..),
    fun b hb => (streamRange_mem hb).2.2, fun h => ?_⟩
  have hs : s = sr := by rcases hsr with h0 | h0; exact absurd h0 h; exact h0
  subst hs
  refine ⟨by rcases hp₀ with h0 | h0; exact absurd h0 h; exact h0, fun b hb => ?_⟩
  exact (streamRange_mem hb).2.1

/-- The demux writer's state satisfies the demux's invariant. -/
theorem demuxWriter_inv (d : Loc) (γd : DemuxNames) (cap : Nat) (C : DemuxCert GF)
    (c : DemuxCore) :
    demuxWriter d γd cap C c ⊢ demuxWriter d γd cap C c ∗ ⌜DemuxInv cap c⌝ := by
  unfold demuxWriter
  iintro ⟨Hg, Hh, %Hi⟩
  iframe
  ipureintro; exact ⟨Hi, Hi⟩

end watchdefs

/-! ## The size of the cache's requests (2026-10-30) -/

/-- The cache's get of its prefix (`Get(ctx, c.prefix, WithPrefix())`) fits a gRPC message. -/
theorem cacheGet_size {pfx : GoString} (h : pfx.length ≤ 2 ^ 28) :
    opSizeOk (opGetModel pfx [withPrefixM]) :=
  opSizeOk_opGetModel (K := 2 ^ 28) (E := 2 ^ 28) (V := 0)
    (optsKeep_cons (withPrefixM_keep (by decide) (Nat.le_refl _)) (optsKeep_nil _ _ _)) h
    (by decide)

/-- `serverRevision`'s get (`"/"`, or the prefix, with `WithLimit(1), WithCountOnly()`). -/
theorem cacheRev_size {pfx : GoString} (h : pfx.length ≤ 2 ^ 28) :
    opSizeOk (opGetModel (if pfx = [] then (go!"/" : GoString) else pfx)
      [withLimitM (W64 1), withCountOnlyM]) :=
  opSizeOk_opGetModel (K := 2 ^ 28) (E := 0) (V := 0)
    (optsKeep_cons (withLimitM_keep _) (optsKeep_cons withCountOnlyM_keep (optsKeep_nil _ _ _)))
    (by split
        · decide
        · exact h)
    (by decide)

/-- `watchEvents`'s watch of the prefix. -/
theorem cacheWatch_size {pfx : GoString} (rev : w64) (h : pfx.length ≤ 2 ^ 28) :
    watchSizeOk (opWatchModel pfx [withPrefixM, withRevM rev, withProgressNotifyM,
      withCreatedNotifyM]) :=
  watchSizeOk_opWatchModel (K := 2 ^ 28) (E := 2 ^ 28) (V := 0)
    (optsKeep_cons (withPrefixM_keep (by decide) (Nat.le_refl _))
      (optsKeep_cons (withRevM_keep _) (optsKeep_cons withProgressNotifyM_keep
        (optsKeep_cons withCreatedNotifyM_keep (optsKeep_nil _ _ _))))) h (by decide)

section cache
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- The `Cache` predicate (persistent): every field of the `Cache` but the wait group's state
points for good to `cf`'s values; `cf.ready` is a `ready` (ghost names `γr`), `cf.demux` a demux
(ghost names `γd`, history capacity `cap`), `cf.store` a store (ghost names `cf.γs`, history
capacity `cf.scap`), `cf.kv` a client of etcd for the prefix (`isEtcdKVE`), `cf.watcher` its
watcher (`isEtcdWatcher`), the progress requestor a `*conditionalProgressRequestor`, the internal
context a context, `cf.clock` a clock, `cf.stop` the internal context's cancel function; the wait
group is a `WaitGroup` with the counter invariant `cacheWgInv`; the configuration's
`PerWatcherBufferSize` is not negative (finding 5) and below `2^32` (`make(chan T, n)`); and the
prefix is at most `2 ^ 28` bytes (2026-10-30, so that the requests the cache sends fit a gRPC
message: `cacheGet_size`, `cacheRev_size`, `cacheWatch_size`). -/
def isCacheFields (c : Loc) (cf : CacheFields) (γr : ReadyNames) (γd : DemuxNames)
    (cap : Nat) : IProp GF :=
  iprop("#Hprefix" ∷ cachePrefixAddr c ↦□ cf.pfx ∗
    "#Hcfg" ∷ cacheCfgAddr c ↦□ cf.cfg ∗
    "#Hready" ∷ cacheReadyAddr c ↦□ cf.ready ∗
    "#Hdemux" ∷ cacheDemuxAddr c ↦□ cf.demux ∗
    "#HisReady" ∷ isReady cf.ready γr ∗
    "#HisDemux" ∷ isDemux cf.demux γd cap (cacheCert cf) ∗
    "#Hstore" ∷ cacheStoreAddr c ↦□ cf.store ∗
    "#HisStore" ∷ isStore cf.store cf.γs cf.scap ∗
    "#HisStoreW" ∷ isStoreWriter cf.store cf.γs cf.scap (etcdCert cf.pfx) (cacheRev cf) (cacheGap cf.pfx) ∗
    "#Hkv" ∷ cacheKvAddr c ↦□ GoInterface.ok cf.kv ∗
    "#HisKV" ∷ isEtcdKVE cf.kv cf.pfx ∗
    "#Hpr" ∷ cachePrAddr c ↦□
      GoInterface.ok (interface.mk (go.GoType.PointerType conditionalProgressRequestor.ty) #cf.pr) ∗
    "#HisPR" ∷ isProgressRequestor cf.pr ∗
    "#Hwatcher" ∷ cacheWatcherAddr c ↦□ GoInterface.ok cf.watcher ∗
    "#HisWatcher" ∷ isEtcdWatcher cf.watcher cf.pfx ∗
    "#Hictx" ∷ cacheICtxAddr c ↦□ GoInterface.ok cf.ictx ∗
    "#HisICtx" ∷ (∃ ics : context.ContextDesc (IProp GF),
      context.isContext cf.ictx ics ∗ metadata.outgoingCtxOkC cf.ictx ∗
        context.isCancelCtxCtx cf.ictx ics) ∗
    "#Hclock" ∷ cacheClockAddr c ↦□ GoInterface.ok cf.clock ∗
    "#HisClock" ∷ isClock cf.clock ∗
    "#HisWg" ∷ sync.isWaitGroup (cacheWgAddr c) cf.γwg cacheWgWGN ∗
    "#HwgInv" ∷ inv cacheWgN (cacheWgInv cf) ∗
    "#Hstop" ∷ cacheStopAddr c ↦□ cf.stop ∗
    "#HisStop" ∷ □ (∀ Φ : val → IProp GF, □ (True : IProp GF) -∗ ▷ (True -∗ Φ #()) -∗
      WP (App (Val #cf.stop) (Val #())) {{ Φ }}) ∗
    "%Hbuf" ∷ ⌜0 ≤ sint.Z cf.cfg.PerWatcherBufferSize' ∧ sint.Z cf.cfg.PerWatcherBufferSize' < 2 ^ 32⌝ ∗
    "%Hthreads" ∷ ⌜threadBound GF + cacheWgOwedMax ≤ 2 ^ 31⌝ ∗
    "%Hpfx" ∷ ⌜cf.pfx.length ≤ 2 ^ 28⌝)

instance isCacheFields_persistent (c : Loc) (cf : CacheFields) (γr : ReadyNames)
    (γd : DemuxNames) (cap : Nat) : Persistent (isCacheFields (GF := GF) c cf γr γd cap) := by
  unfold isCacheFields; infer_instance

/-- What `validateRange` returns: `nil` for a `validRange`, else the value of
`ErrKeyRangeInvalid`. -/
def rangeErr (pfx start end_ : GoString) (err : GoInterface) : IProp GF :=
  if validRange pfx start end_ then iprop(⌜err = GoInterface.nil⌝)
  else iprop(globalAddr ErrKeyRangeInvalid ↦□ err)

instance rangeErr_persistent (pfx start end_ : GoString) (err : GoInterface) :
    Persistent (rangeErr (GF := GF) pfx start end_ err) := by
  unfold rangeErr; split <;> infer_instance

/-- What `validateGet`/`validateWatch` return, for a request on `key` with range end
`rangeEnd` on a cache with prefix `pfx`: a non-nil error (`fmt.Errorf` wrapping
`ErrUnsupportedRequest`; the wrapping is not modelled) and no predicate if `unsupported`;
otherwise the value of `ErrKeyRangeInvalid` and no predicate if the range is not
`validRange`; otherwise `nil` and the `KeyPredForRange` closure. -/
def validateResult (unsupported : Bool) (pfx key rangeEnd : GoString) (f : GoFunc)
    (err : GoInterface) : IProp GF :=
  if unsupported then iprop(⌜f = func.nil⌝ ∗ ∃ e, ⌜err = GoInterface.ok e⌝ ∗ errorStringSpec e)
  else if validRange pfx key rangeEnd then
    iprop(⌜err = GoInterface.nil ∧ f ≠ func.nil⌝ ∗ keyPredSpec f (keyPredForRange key rangeEnd))
  else iprop(⌜f = func.nil⌝ ∗ globalAddr ErrKeyRangeInvalid ↦□ err)

instance validateResult_persistent (u : Bool) (pfx key rangeEnd : GoString) (f : GoFunc)
    (err : GoInterface) : Persistent (validateResult (GF := GF) u pfx key rangeEnd f err) := by
  unfold validateResult; split
  · infer_instance
  · split <;> infer_instance

/-! ## `Cache.Get` -/

/-- A reader's token of the cache's store, with the cache's certificates (`etcdCert`,
`cacheRev`). -/
def cacheReader (cf : CacheFields) : IProp GF :=
  storeReader cf.store cf.γs cf.scap (etcdCert cf.pfx) (cacheRev cf) (cacheGap cf.pfx)

/-- What `waitTillRevision(ctx, rev)` returns: `nil` once the store's latest revision is at
least `rev`; the value of `ErrCacheTimeout`; or the context's (non-nil) error once it is
done. -/
def waitResult (cf : CacheFields) (s : context.ContextDesc (IProp GF)) (rev : w64)
    (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ storeRevLb cf.γs rev) ∨
    globalAddr ErrCacheTimeout ↦□ err ∨
    (⌜err ≠ GoInterface.nil⌝ ∗ □ s.PDone ∗ context.ContextClosed s.Done_gn))

/-- `Cache.Get`'s errors, for a request on `key` with `Op` `o` (`OpModel`), as the code returns
them: the context is done (waiting for the cache to be ready, or for the store to catch up);
an unsupported option (some non-nil error); a range outside the cache's prefix
(`ErrKeyRangeInvalid`); for a linearizable request (not `WithSerializable`), the client's error
(any), a revision above etcd's current one (`rpctypes.ErrFutureRev`), or the store not catching
up in time (`ErrCacheTimeout`); or the store's (`getSnapshot`'s) error for its state `st`. -/
def cacheGetErr (cf : CacheFields) (r0 : w64) (s : context.ContextDesc (IProp GF))
    (key : GoString) (o : OpModel) (err : GoInterface) : IProp GF :=
  iprop((⌜err ≠ GoInterface.nil⌝ ∗ □ s.PDone ∗ context.ContextClosed s.Done_gn) ∨
    ⌜o.getUnsupported = true ∧ err ≠ GoInterface.nil⌝ ∨
    (⌜o.getUnsupported = false ∧ validRange cf.pfx key o.rangeEnd = false⌝ ∗
      globalAddr ErrKeyRangeInvalid ↦□ err) ∨
    ⌜o.serializable = false ∧ err ≠ GoInterface.nil⌝ ∨
    (⌜o.serializable = false⌝ ∗ globalAddr v3rpc.rpctypes.ErrFutureRev ↦□ err ∗
      ∃ serverRev : w64, etcdHasState serverRev cf.pfx ∗
        ⌜sint.Z serverRev < sint.Z o.rev⌝) ∨
    (⌜o.serializable = false⌝ ∗ globalAddr ErrCacheTimeout ↦□ err) ∨
    (∃ st : StoreState, storeSeen cf.γs cf.scap r0 st ∗ snapErr (snapModel st o.rev) err ∗
      ⌜∀ r m, snapModel st o.rev ≠ .ok r m⌝))

/-- The `GetResponse` `Cache.Get` builds: `{Header: hdr, Kvs: kvs, Count: n}`. -/
def getRespVal (hdr : Loc) (kvs : GoSlice) (n : w64) : go_etcd_io.etcd.client.v3.GetResponse :=
  { (zero_val etcdserverpb.RangeResponse) with Header' := hdr, Kvs' := kvs, Count' := n }

/-- The `ResponseHeader` `Cache.Get` builds: `{Revision: rev}`. -/
def respHeaderVal (rev : w64) : etcdserverpb.ResponseHeader :=
  { (zero_val etcdserverpb.ResponseHeader) with Revision' := rev }

/-- `Cache.Get`'s answer, for a request on `key` with `Op` `o`: a fresh response (owned by the
caller) whose header revision is the store's latest revision in some state `st` (at least the
caller's `r0`), listing, in key order, the `*KeyValue`s of the snapshot `(r, m)` that
`getSnapshot(o.rev)` picks in `st` (`snapModel`: the greatest cached revision at most `o.rev`,
or at most `st.latestRev` for `o.rev = 0`) in the range `[key, o.rangeEnd)` (`kvRange`), with
its count; and `m` is etcd's state under the prefix at the revision asked for (`o.rev`, or
`st.latestRev` for `o.rev = 0`; `isEtcdKvs`). A linearizable request (not
`WithSerializable`) is moreover at least as fresh as etcd was when it started: etcd had a
state at a revision `serverRev`, at least the requested one and at least `r1` (a revision etcd was
known to have reached at the call), that the store's latest revision has reached. -/
def cacheGetOk (cf : CacheFields) (r0 r1 : w64) (key : GoString) (o : OpModel) (resp : Loc) :
    IProp GF :=
  iprop(∃ (hdr : Loc) (kvsSl : GoSlice) (st : StoreState) (r : w64) (m : KvMap),
    resp ↦ getRespVal hdr kvsSl (W64 (kvRange key o.rangeEnd m).length) ∗
    hdr ↦ respHeaderVal st.latestRev ∗
    kvsSl ↦* ((kvRange key o.rangeEnd m).map Prod.snd) ∗ ownSliceCap Loc kvsSl (DFrac.own 1) ∗
    kvsAt (kvRange key o.rangeEnd m) ∗
    isEtcdKvs (if o.rev = W64 0 then st.latestRev else o.rev) cf.pfx m ∗
    storeSeen cf.γs cf.scap r0 st ∗
    ⌜snapModel st o.rev = .ok r m ∧ o.getUnsupported = false ∧
      validRange cf.pfx key o.rangeEnd = true⌝ ∗
    (if o.serializable then iprop(True)
     else iprop(∃ serverRev : w64, etcdHasState serverRev cf.pfx ∗
       ⌜sint.Z o.rev ≤ sint.Z serverRev ∧ sint.Z r1 ≤ sint.Z serverRev ∧
         sint.Z serverRev ≤ sint.Z st.latestRev⌝)))

/-- What `Cache.Get` returns: `nil` and an error (`cacheGetErr`), or a response
(`cacheGetOk`) and `nil`. -/
def cacheGetResult (cf : CacheFields) (r0 r1 : w64) (s : context.ContextDesc (IProp GF))
    (key : GoString) (o : OpModel) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜resp = null⌝ ∗ cacheGetErr cf r0 s key o err) ∨
    (⌜err = GoInterface.nil⌝ ∗ cacheGetOk cf r0 r1 key o resp))

/-- **`Cache.Get`'s result, by cases**: an error (with a `nil` response), or an answer (with a
`nil` error). -/
theorem cacheGetResult_cases (cf : CacheFields) (r0 r1 : w64) (s : context.ContextDesc (IProp GF))
    (key : GoString) (o : OpModel) (resp : Loc) (err : GoInterface) :
    cacheGetResult (GF := GF) cf r0 r1 s key o resp err ⊢
      (⌜resp = null⌝ ∗ cacheGetErr cf r0 s key o err) ∨
      (⌜err = GoInterface.nil⌝ ∗ cacheGetOk cf r0 r1 key o resp) := by
  unfold cacheGetResult
  iintro H
  iexact H

/-- **`Cache.Get`'s errors are non-nil**: each is a fixed non-nil error of the cache's or
`rpctypes`' package (their facts), or one the spec says is non-nil. -/
theorem cacheGetErr_ne_nil (cf : CacheFields) (r0 : w64) (s : context.ContextDesc (IProp GF))
    (key : GoString) (o : OpModel) (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.cache.v3 -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes -∗
      cacheGetErr cf r0 s key o err -∗ ⌜err ≠ GoInterface.nil⌝ := by
  iintro #Hpkg #Hrpc Herr
  ihave Hci : (cacheInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hci with ⟨-, -, ⟨%eKR, #HeKR⟩, ⟨%eCT, #HeCT⟩, -⟩
  ihave Hri : (rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  icases Hri with ⟨⟨%eFR, #HeFR, -⟩, -, -⟩
  unfold cacheGetErr
  icases Herr with (⟨%h, -⟩ | %h | ⟨-, #H⟩ | %h | ⟨-, #H, -⟩ | ⟨-, #H⟩ | ⟨%st, -, #Hse, %Hno⟩)
  · ipureintro; exact h
  · ipureintro; exact h.2
  · icombine H HeKR gives %Heq
    ipureintro; intro hn; subst hn; cases Heq
  · ipureintro; exact h.2
  · icombine H HeFR gives %Heq
    ipureintro; intro hn; subst hn; cases Heq
  · icombine H HeCT gives %Heq
    ipureintro; intro hn; subst hn; cases Heq
  · iapply snapErr_ne_nil _ err Hno $$ Hpkg Hrpc Hse

/-- **`Cache.Get`'s answer at a revision asked for** (`o.rev ≠ 0`): the response's `Kvs` are the
key-values of etcd's state at `o.rev` under the cache's prefix (`isEtcdKvs`), in the range asked
for. -/
theorem cacheGetOk_rev (cf : CacheFields) (r0 r1 : w64) (key : GoString) (o : OpModel) (resp : Loc)
    (h : o.rev ≠ W64 0) :
    cacheGetOk cf r0 r1 key o resp ⊢
      ∃ (hdr : Loc) (kvsSl : GoSlice) (m : KvMap),
        resp ↦ getRespVal hdr kvsSl (W64 (kvRange key o.rangeEnd m).length) ∗
        kvsSl ↦* ((kvRange key o.rangeEnd m).map Prod.snd) ∗
        ownSliceCap Loc kvsSl (DFrac.own 1) ∗ isEtcdKvs (GF := GF) o.rev cf.pfx m := by
  unfold cacheGetOk
  iintro ⟨%hdr, %kvsSl, %st, %r, %m, Hresp, -, Hkvs, Hcap, -, Hst, -⟩
  rw [if_neg h]
  iexists hdr, kvsSl, m
  iframe

end cache

end EtcdGrove
end Perennial
