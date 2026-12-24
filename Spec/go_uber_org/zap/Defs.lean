/-
zap's logger vocabulary (sweep repairs 1, L1; `notes/axiom-review/zap-zero.md`): `zapLoggerOk l`,
a logger that writes nothing below `ErrorLevel` (p2-su-zap, 2026-12-24), and `zapcore.zapEntry ce`, an entry to write. Both defined (zap-z1, 2026-11-23;
until then the logger had an opaque case `zap.loggerOther` and `zapEntry` was opaque): `Logger.check` is
proved over zap's code; zap-z2, 2026-11-23: so are `CheckedEntry.Write`, `Panic` and `Fatal`, with
`zapcore.pooledEntry`, the elements of zapcore's `_cePool`. Lean-first.
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.zapcore.CoreOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A logger value as `zap.NewNop()` builds it** (prove-zap3, 2026-11-21; zap v1.28.0
`logger.go`, `NewNop`: `&Logger{core: zapcore.NewNopCore(), errorOutput: zapcore.AddSync(io.Discard),
addStack: zapcore.FatalLevel + 1, clock: zapcore.DefaultClock}`): its core is zapcore's `nopCore` (whose
`Enabled` is `false`, whose `Check` returns its entry argument, whose `Write` returns `nil`), it is not
in development mode, adds no caller, and its terminal hooks are the defaults (`nil`: `WriteThenPanic`,
`WriteThenFatal`). (zap-z1, 2026-11-23: the core is the value `nopCore{}`, until then some value of type
`nopCore`, which a proof cannot call a method on.) Its clock is zapcore's `DefaultClock`, a
`systemClock` (zap-z2, 2026-11-23: `check` at `PanicLevel`/`FatalLevel` reads it, `log.clock.Now()`). Its name
is empty (i85-zapnamed, 2026-12-10: `loggerB`'s name bound). -/
def zap.nopLoggerVal (v : go_uber_org.zap.Logger) : Prop :=
  v.core' = interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk ∧
  v.development' = false ∧ v.addCaller' = false ∧
  v.onPanic' = GoInterface.nil ∧ v.onFatal' = GoInterface.nil ∧ v.name' = go!"" ∧
  ∃ c : go_uber_org.zap.zapcore.systemClock,
    v.clock' = interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c

/-- **What a logger whose core can write also needs** (persistent): somewhere to report zap's own failures
(`errorOutput`), and a level enabler that decides when to add a stack trace (`addStack`). -/
def zap.writerOk (l : Loc) : IProp GF :=
  iprop((∃ e : GoInterface, l.[go_uber_org.zap.Logger, go!"errorOutput"] ↦□ e ∗ zapcore.errSinkOk e) ∗
    (∃ (a : GoInterface) (k : Int), l.[go_uber_org.zap.Logger, go!"addStack"] ↦□ a ∗ zapcore.enablerOk k a))

instance zap.writerOk_persistent (l : Loc) : Persistent (zap.writerOk (GF := GF) l) := by
  unfold zap.writerOk; infer_instance

/-- **`l` is a zap logger that writes nothing below level `m`, its name shorter than `B` bytes**
(persistent; p2-su-zap, 2026-12-24: until then only the logger `zap.NewNop()` builds). Its core meets the
core contract at `m` (`zapcore.coreOk`: `nopCore`, or the `ioCore` and sampler `zap.Config.Build` makes), it is
not in development mode and has the default terminal hooks (`nil`: `WriteThenPanic`, `WriteThenFatal`),
its clock is a `systemClock`. A core that can write at some level (`m' < 128`; a level is an `int8`) comes
with what `Logger.check` then uses (`writerOk`). The name is bounded for `Named` (`strings.Join`); the
other fields are some values (`clone` loads the whole struct). -/
def zap.loggerB (m : Int) (B : Nat) (l : Loc) : IProp GF :=
  iprop((∃ (core : GoInterface) (m' : Int), l.[go_uber_org.zap.Logger, go!"core"] ↦□ core ∗
      zapcore.coreOk m' core ∗ ⌜m ≤ m'⌝ ∗ (⌜128 ≤ m'⌝ ∨ zap.writerOk l)) ∗
    l.[go_uber_org.zap.Logger, go!"development"] ↦□ false ∗
    (∃ b : Bool, l.[go_uber_org.zap.Logger, go!"addCaller"] ↦□ b) ∗
    l.[go_uber_org.zap.Logger, go!"onPanic"] ↦□ GoInterface.nil ∗
    l.[go_uber_org.zap.Logger, go!"onFatal"] ↦□ GoInterface.nil ∗
    (∃ n : GoString, l.[go_uber_org.zap.Logger, go!"name"] ↦□ n ∗ ⌜n.length < B⌝) ∗
    (∃ c : go_uber_org.zap.zapcore.systemClock,
      l.[go_uber_org.zap.Logger, go!"clock"] ↦□ interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c) ∗
    (∃ e : GoInterface, l.[go_uber_org.zap.Logger, go!"errorOutput"] ↦□ e) ∗
    (∃ a : GoInterface, l.[go_uber_org.zap.Logger, go!"addStack"] ↦□ a) ∗
    (∃ k : w64, l.[go_uber_org.zap.Logger, go!"callerSkip"] ↦□ k))

instance zap.loggerB_persistent (m : Int) (B : Nat) (l : Loc) :
    Persistent (zap.loggerB (GF := GF) m B l) := by
  unfold zap.loggerB; infer_instance

/-- A copy of a logger that agrees with it on `errorOutput` and `addStack` has what its core needs. -/
theorem zap.writerOk_clone (P : Prop) (l l' : Loc) (eo ast : GoInterface) :
    l.[go_uber_org.zap.Logger, go!"errorOutput"] ↦□ eo ∗ l.[go_uber_org.zap.Logger, go!"addStack"] ↦□ ast ∗
    l'.[go_uber_org.zap.Logger, go!"errorOutput"] ↦□ eo ∗ l'.[go_uber_org.zap.Logger, go!"addStack"] ↦□ ast ∗
    (⌜P⌝ ∨ zap.writerOk (GF := GF) l) ⊢ ⌜P⌝ ∨ zap.writerOk l' := by
  iintro ⟨#H1, #H2, #H3, #H4, #(%h | H)⟩
  · ileft; ipureintro; exact h
  iright
  unfold zap.writerOk
  icases H with ⟨⟨%e, #He, #Hs⟩, ⟨%a, %k, #Ha, #Hen⟩⟩
  icombine H1 He gives %h1
  icombine H2 Ha gives %h2
  subst h1 h2
  iframe #

/-- **`l` is a zap logger that writes nothing below level `m`** (persistent), non-nil. `zap.NewNop()`'s
logger is one at every `m`; the logger `zap.Config.Build` makes is one at its configured level. -/
def zapLoggerAt (m : Int) (l : Loc) : IProp GF := iprop(⌜l ≠ null⌝ ∗ □ zap.loggerB m (2 ^ 40) l)

instance zapLoggerAt_persistent (m : Int) (l : Loc) : Persistent (zapLoggerAt (GF := GF) m l) := by
  unfold zapLoggerAt; infer_instance

/-- **`l` is a zap logger** (persistent; sweep repairs 1, L1): non-nil, and writing nothing below
`ErrorLevel` (2): the logger of `zap.NewNop()`, and the one etcd builds at `--log-level=error` (p2-su-zap,
2026-12-24; until then `NewNop`'s only). So `Debug`, `Info` and `Warn` return without reading their fields.
Given only by constructor specs, and carried from there by `bootstrap`'s contract (`bootstrapContract`),
the server's (`NewServer.spec`) and the client's (`clientCfgOk`) preconditions. A zero `zap.Logger`
(`&zap.Logger{}`: nil core and clock) is not one: each logging method of it panics
(`notes/axiom-review/zap-zero.md`). zap's loggers are safe for concurrent use. Every logging method's spec
requires it but `Logger.Panic`'s, which asks `l ≠ null` (`zapLoggerOk_ne_null`; premise fixes 6). -/
def zapLoggerOk (l : Loc) : IProp GF := zapLoggerAt 2 l

instance zapLoggerOk_persistent (l : Loc) : Persistent (zapLoggerOk (GF := GF) l) := by
  unfold zapLoggerOk; infer_instance

theorem zapLoggerOk_ne_null (l : Loc) : zapLoggerOk (GF := GF) l ⊢ ⌜l ≠ null⌝ := by
  unfold zapLoggerOk zapLoggerAt; iintro ⟨%h, -⟩; ipureintro; exact h

/-- **`l` is a zap logger whose name may be one `Named` segment longer** (persistent; i85-zapnamed,
2026-12-10, ledger 2026-12-10): as `zapLoggerOk`, at the name bound `2^41` (`loggerB`). What
`Logger.Named` returns (a `zapLoggerOk` logger's name, `.`, and a segment shorter than `2^20`), and what
`NewRaftLoggerZap` takes. -/
def zapLoggerN (l : Loc) : IProp GF := iprop(⌜l ≠ null⌝ ∗ □ zap.loggerB 2 (2 ^ 41) l)

instance zapLoggerN_persistent (l : Loc) : Persistent (zapLoggerN (GF := GF) l) := by
  unfold zapLoggerN; infer_instance

/-- A lower threshold and a longer name bound ask less. -/
theorem zap.loggerB_mono (m m' : Int) (B B' : Nat) (hm : m' ≤ m) (h : B ≤ B') (l : Loc) :
    zap.loggerB (GF := GF) m B l ⊢ zap.loggerB m' B' l := by
  unfold zap.loggerB
  iintro ⟨⟨%co, %k, #H1, #Hco, %hk, #Hw⟩, #H2, #H3, #H4, #H5, ⟨%n, #Hn, %Hlen⟩, #H6, #H7, #H8, #H9⟩
  iframe #
  ipureintro
  omega

theorem zapLoggerAt_mono (m m' : Int) (hm : m' ≤ m) (l : Loc) :
    zapLoggerAt (GF := GF) m l ⊢ zapLoggerAt m' l := by
  unfold zapLoggerAt
  iintro ⟨%h, #H⟩
  isplitr
  · ipureintro; exact h
  imodintro
  iapply zap.loggerB_mono m m' _ _ hm (Nat.le_refl _) l
  iexact H

theorem zapLoggerOk_N (l : Loc) : zapLoggerOk (GF := GF) l ⊢ zapLoggerN l := by
  unfold zapLoggerOk zapLoggerAt zapLoggerN
  iintro ⟨%h, #H⟩
  isplitr
  · ipureintro; exact h
  imodintro
  iapply zap.loggerB_mono 2 2 (2 ^ 40) (2 ^ 41) (Int.le_refl _) (by decide) l
  iexact H

/-- **`l` is nil or a zap logger** (persistent; premise fixes 6): what a Go function that checks
`lg != nil` before every use, or replaces nil by `zap.NewNop()`, needs of its logger
(`auth.NewAuthStore`, `backend.New`, `mvcc.NewStore`, `traceutil.EnsureTrace`). A zero
`zap.Logger` is neither. -/
def zapLoggerOrNil (l : Loc) : IProp GF := iprop(⌜l = null⌝ ∨ zapLoggerOk l)

instance zapLoggerOrNil_persistent (l : Loc) : Persistent (zapLoggerOrNil (GF := GF) l) := by
  unfold zapLoggerOrNil; infer_instance

theorem zapLoggerOk_orNil (l : Loc) : zapLoggerOk (GF := GF) l ⊢ zapLoggerOrNil l := by
  unfold zapLoggerOrNil; iintro H; iright; iexact H

theorem zapLoggerOrNil_null : ⊢ zapLoggerOrNil (GF := GF) null := by
  unfold zapLoggerOrNil; ileft; ipureintro; rfl

/-- A non-nil logger that is nil or a zap logger is a zap logger. -/
theorem zapLoggerOrNil_ok (l : Loc) (h : l ≠ null) : zapLoggerOrNil (GF := GF) l ⊢ zapLoggerOk l := by
  unfold zapLoggerOrNil; iintro (%h' | H)
  · exact absurd h' h
  · iexact H

/-- **An entry to write** (exclusive; sweep repairs 1, L1): `ce` points to a `*zapcore.CheckedEntry` a core
agreed to log (`zapcore.loggedEntry`): not yet written, with no hooks. `CheckedEntry.Write` consumes it
(marks it written and returns it to zapcore's `_cePool`). A second `Write` of the same entry reports the
re-use to the entry's `ErrorOutput` (`zapcore/entry.go:251-263`), which this excludes; so does an entry at
`PanicLevel` or above, whose `after` hook panics or exits. -/
def zapcore.zapEntry (ce : Loc) : IProp GF := iprop(∃ msg, zapcore.loggedEntry ce msg GoInterface.nil)

/-- **An entry of zapcore's `_cePool`** (exclusive; zap-z2, 2026-11-23): `ce` points to a
`*zapcore.CheckedEntry` with its `cores` and `before` slices owned, whatever their contents (`reset`, which
`getCheckedEntry` runs on what the pool returns, writes `nil` into each before truncating them). The
predicate of `_cePool`'s elements in zapcore's package fact. (p2-su-zap, 2026-12-24) Also the capacity
of `cores`, which `AddCore` appends into. -/
def zapcore.pooledEntry (ce : Loc) : IProp GF :=
  iprop(∃ v : go_uber_org.zap.zapcore.CheckedEntry, ce ↦ v ∗
    (∃ bs : List GoFunc, v.before' ↦* bs) ∗ (∃ cs : List GoInterface, v.cores' ↦* cs) ∗
    ownSliceCap GoInterface v.cores' (DFrac.own 1))

/-- **An `Option` whose `apply` only moves a logger's `callerSkip`** (persistent; pinS boot, 2026-12-16,
etcd-grove#94): given the field, `apply` returns it with some value and touches nothing else. What
`AddCallerSkip(k)` returns (`optionFunc(func(log *Logger) { log.callerSkip += skip })`, zap v1.28.0
`options.go:108-112`), and all that `WithOptions` needs of an option for its clone to stay a
`zap.loggerB` logger. -/
def zap.callerSkipOpt (o : GoInterface) : IProp GF :=
  iprop(∃ oi : GoInterfaceOk, ⌜o = GoInterface.ok oi⌝ ∗
    ∀ (l : Loc) (k : w64),
      {{ l.[go_uber_org.zap.Logger, go!"callerSkip"] ↦ k }}
        (App (Val #(methods oi.ty go!"apply" oi.v)) (Val #l))
      {{ RET #(); ∃ k' : w64, l.[go_uber_org.zap.Logger, go!"callerSkip"] ↦ k' }})

instance zap.callerSkipOpt_persistent (o : GoInterface) : Persistent (zap.callerSkipOpt (GF := GF) o) := by
  unfold zap.callerSkipOpt; infer_instance

/-- **`s` is a `*zap.SugaredLogger` over a `zapLoggerN` logger** (persistent; pinS boot, 2026-12-16): its
`base` field, read-only, a non-nil logger (`zap.loggerB 2 (2 ^ 41)`, a name
shorter than `2^41`). What `Logger.Sugar()` returns of such a logger (`sugar.go`: `&SugaredLogger{core}`,
`core` a clone), and what the sugared formatting methods need: each returns at once, the core
not being enabled below the logger's threshold, `ErrorLevel` (`sugar.go:346-351`). -/
def zap.sugarOk (s : Loc) : IProp GF :=
  iprop(∃ b : Loc, s.[go_uber_org.zap.SugaredLogger, go!"base"] ↦□ b ∗ ⌜b ≠ null⌝ ∗ zap.loggerB 2 (2 ^ 41) b)

instance zap.sugarOk_persistent (s : Loc) : Persistent (zap.sugarOk (GF := GF) s) := by
  unfold zap.sugarOk; infer_instance

end defs

end EtcdGrove
end Perennial
