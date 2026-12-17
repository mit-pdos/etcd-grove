/-
zap's logger vocabulary (sweep repairs 1, L1; `notes/axiom-review/zap-zero.md`): `zapLoggerOk l`,
a logger as `zap.NewNop()` builds it (`zap.nopLogger`: `NewNop`'s spec is proved over zap's code,
prove-zap3, 2026-11-21), and `zapcore.zapEntry ce`, an entry to write. Both defined (zap-z1, 2026-11-23;
until then the logger had an opaque case `zap.loggerOther` and `zapEntry` was opaque): `Logger.check` is
proved over zap's code; zap-z2, 2026-11-23: so are `CheckedEntry.Write`, `Panic` and `Fatal`, with
`zapcore.pooledEntry`, the elements of zapcore's `_cePool`. Lean-first.
-/
module

public import GeneratedProof.go_uber_org.zap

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
is empty (i85-zapnamed, 2026-12-10: `nopLoggerB`'s name bound). -/
def zap.nopLoggerVal (v : go_uber_org.zap.Logger) : Prop :=
  v.core' = interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk ∧
  v.development' = false ∧ v.addCaller' = false ∧
  v.onPanic' = GoInterface.nil ∧ v.onFatal' = GoInterface.nil ∧ v.name' = go!"" ∧
  ∃ c : go_uber_org.zap.zapcore.systemClock,
    v.clock' = interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c

/-- **`l` is a logger as `zap.NewNop()` builds it, its name shorter than `B` bytes** (persistent;
prove-zap3; i85-zapnamed, 2026-12-10: the name bound and the last three fields, ledger 2026-12-10): the
fields of a `nopLoggerVal` (core a `nopCore`, not development, no caller, default terminal hooks), never
written afterwards. Stated over the fields (whose types need no package assumptions) rather than the
struct. (zap-z2, 2026-11-23) Also its `name` (some string) and its `clock` (a `systemClock`), which `check`
reads at `PanicLevel` and `FatalLevel` (`Panic`, `Fatal`). (i85-zapnamed) The name is shorter than `B`
(`Named` joins it with its argument, `strings.Join`, whose spec bounds the output's length), and its other
fields, `errorOutput`, `addStack` and `callerSkip`, are some values (`clone`, `*log`, loads the whole
struct; `AddCallerSkip` changes `callerSkip`). -/
def zap.nopLoggerB (B : Nat) (l : Loc) : IProp GF :=
  iprop(l.[go_uber_org.zap.Logger, go!"core"] ↦□
      interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk ∗
    l.[go_uber_org.zap.Logger, go!"development"] ↦□ false ∗
    l.[go_uber_org.zap.Logger, go!"addCaller"] ↦□ false ∗
    l.[go_uber_org.zap.Logger, go!"onPanic"] ↦□ GoInterface.nil ∗
    l.[go_uber_org.zap.Logger, go!"onFatal"] ↦□ GoInterface.nil ∗
    (∃ n : GoString, l.[go_uber_org.zap.Logger, go!"name"] ↦□ n ∗ ⌜n.length < B⌝) ∗
    (∃ c : go_uber_org.zap.zapcore.systemClock,
      l.[go_uber_org.zap.Logger, go!"clock"] ↦□ interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c) ∗
    (∃ e : GoInterface, l.[go_uber_org.zap.Logger, go!"errorOutput"] ↦□ e) ∗
    (∃ a : GoInterface, l.[go_uber_org.zap.Logger, go!"addStack"] ↦□ a) ∗
    (∃ k : w64, l.[go_uber_org.zap.Logger, go!"callerSkip"] ↦□ k))

instance zap.nopLoggerB_persistent (B : Nat) (l : Loc) : Persistent (zap.nopLoggerB (GF := GF) B l) := by
  unfold zap.nopLoggerB; infer_instance

/-- **`l` is a logger as `zap.NewNop()` builds it** (persistent): `nopLoggerB` at the name bound
`2^40`. What `zapLoggerOk` holds of a logger. -/
def zap.nopLogger (l : Loc) : IProp GF := zap.nopLoggerB (2 ^ 40) l

instance zap.nopLogger_persistent (l : Loc) : Persistent (zap.nopLogger (GF := GF) l) := by
  unfold zap.nopLogger; infer_instance

/-- **`l` is a zap logger** (persistent; sweep repairs 1, L1): non-nil, and as `zap.NewNop()` returns
it (`zap.nopLogger`; zap-z1, 2026-11-23: until then also as zap's other constructors return it, an opaque
`zap.loggerOther` no spec produced, which kept `Logger.check` a trust-boundary axiom; a theorem about a
logger with a real core brings it back with the cores' specs, #40's Z3). Given only by constructor specs (`zap.NewNop`), and carried from
there by `bootstrap`'s contract (`bootstrapContract`), the server's (`NewServer.spec`) and the
client's (`clientCfgOk`) preconditions. A zero `zap.Logger` (`&zap.Logger{}`: nil core and clock)
is not one: each logging method of it panics (`notes/axiom-review/zap-zero.md`). zap's loggers are
safe for concurrent use. Every logging method's spec requires it but `Logger.Panic`'s, which asks `l ≠ null`
(`zapLoggerOk_ne_null`; premise fixes 6). -/
def zapLoggerOk (l : Loc) : IProp GF := iprop(⌜l ≠ null⌝ ∗ □ zap.nopLogger l)

instance zapLoggerOk_persistent (l : Loc) : Persistent (zapLoggerOk (GF := GF) l) := by
  unfold zapLoggerOk; infer_instance

theorem zapLoggerOk_ne_null (l : Loc) : zapLoggerOk (GF := GF) l ⊢ ⌜l ≠ null⌝ := by
  unfold zapLoggerOk; iintro ⟨%h, -⟩; ipureintro; exact h

/-- **`l` is a zap logger whose name may be one `Named` segment longer** (persistent; i85-zapnamed,
2026-12-10, ledger 2026-12-10): as `zapLoggerOk`, at the name bound `2^41` (`nopLoggerB`). What
`Logger.Named` returns (a `zapLoggerOk` logger's name, `.`, and a segment shorter than `2^20`), and what
`NewRaftLoggerZap` takes. -/
def zapLoggerN (l : Loc) : IProp GF := iprop(⌜l ≠ null⌝ ∗ □ zap.nopLoggerB (2 ^ 41) l)

instance zapLoggerN_persistent (l : Loc) : Persistent (zapLoggerN (GF := GF) l) := by
  unfold zapLoggerN; infer_instance

/-- A name shorter than `2^40` is shorter than `2^41`. -/
theorem zap.nopLoggerB_mono (B B' : Nat) (h : B ≤ B') (l : Loc) :
    zap.nopLoggerB (GF := GF) B l ⊢ zap.nopLoggerB B' l := by
  unfold zap.nopLoggerB
  iintro ⟨#H1, #H2, #H3, #H4, #H5, ⟨%n, #Hn, %Hlen⟩, #H6, #H7, #H8, #H9⟩
  iframe #
  ipureintro
  omega

theorem zapLoggerOk_N (l : Loc) : zapLoggerOk (GF := GF) l ⊢ zapLoggerN l := by
  unfold zapLoggerOk zapLoggerN zap.nopLogger
  iintro ⟨%h, #H⟩
  isplitr
  · ipureintro; exact h
  imodintro
  iapply zap.nopLoggerB_mono (2 ^ 40) (2 ^ 41) (by decide) l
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

/-- **An entry to write** (exclusive; sweep repairs 1, L1; defined, zap-z1, 2026-11-23: until then
opaque): `ce` points to a `*zapcore.CheckedEntry` that `Write` writes without effect -- not yet written
(`dirty` false), with no `before` hooks, no cores and no `after` hook (its two slices empty and owned:
zap-z2, 2026-11-23, until then of length 0, so that `Write` can return it to `_cePool` as a
`pooledEntry`); its `Entry` and `ErrorOutput` any.
`CheckedEntry.Write` consumes it (marks it written and returns it to zapcore's `_cePool`). A second `Write`
of the same entry reports the re-use to the entry's `ErrorOutput` (`zapcore/entry.go:251-263`), which this
excludes; so does an entry at `DPanicLevel` (under `Development()`) or `PanicLevel`, whose `after` hook
panics, and one with a core, whose `Write` this does not model. No spec produces one: `Logger.check` of a
`NewNop` logger returns `nil` below `DPanicLevel` (its core is disabled). Not persistent, not duplicable. -/
def zapcore.zapEntry (ce : Loc) : IProp GF :=
  iprop(∃ v : go_uber_org.zap.zapcore.CheckedEntry, ce ↦ v ∗
    ⌜v.dirty' = false ∧ v.after' = GoInterface.nil⌝ ∗
    v.before' ↦* ([] : List GoFunc) ∗ v.cores' ↦* ([] : List GoInterface))

/-- **An entry of zapcore's `_cePool`** (exclusive; zap-z2, 2026-11-23): `ce` points to a
`*zapcore.CheckedEntry` with its `cores` and `before` slices owned, whatever their contents (`reset`, which
`getCheckedEntry` runs on what the pool returns, writes `nil` into each before truncating them). The
predicate of `_cePool`'s elements in zapcore's package fact; `zapEntry` gives one (`zapEntry_pooled`). -/
def zapcore.pooledEntry (ce : Loc) : IProp GF :=
  iprop(∃ v : go_uber_org.zap.zapcore.CheckedEntry, ce ↦ v ∗
    (∃ bs : List GoFunc, v.before' ↦* bs) ∗ (∃ cs : List GoInterface, v.cores' ↦* cs))

/-- **An `Option` whose `apply` only moves a logger's `callerSkip`** (persistent; pinS boot, 2026-12-16,
etcd-grove#94): given the field, `apply` returns it with some value and touches nothing else. What
`AddCallerSkip(k)` returns (`optionFunc(func(log *Logger) { log.callerSkip += skip })`, zap v1.28.0
`options.go:108-112`), and all that `WithOptions` needs of an option for its clone to stay a
`nopLoggerB` logger. -/
def zap.callerSkipOpt (o : GoInterface) : IProp GF :=
  iprop(∃ oi : GoInterfaceOk, ⌜o = GoInterface.ok oi⌝ ∗
    ∀ (l : Loc) (k : w64),
      {{ l.[go_uber_org.zap.Logger, go!"callerSkip"] ↦ k }}
        (App (Val #(methods oi.ty go!"apply" oi.v)) (Val #l))
      {{ RET #(); ∃ k' : w64, l.[go_uber_org.zap.Logger, go!"callerSkip"] ↦ k' }})

instance zap.callerSkipOpt_persistent (o : GoInterface) : Persistent (zap.callerSkipOpt (GF := GF) o) := by
  unfold zap.callerSkipOpt; infer_instance

/-- **`s` is a `*zap.SugaredLogger` over a `zapLoggerN` logger** (persistent; pinS boot, 2026-12-16): its
`base` field, read-only, a non-nil logger as `zap.NewNop()` builds it (`zap.nopLoggerB (2 ^ 41)`, a name
shorter than `2^41`). What `Logger.Sugar()` returns of such a logger (`sugar.go`: `&SugaredLogger{core}`,
`core` a clone), and what the sugared formatting methods need: each returns at once, the core (a
`nopCore`) not being enabled at levels below `DPanicLevel` (`sugar.go:346-351`). -/
def zap.sugarOk (s : Loc) : IProp GF :=
  iprop(∃ b : Loc, s.[go_uber_org.zap.SugaredLogger, go!"base"] ↦□ b ∗ ⌜b ≠ null⌝ ∗ zap.nopLoggerB (2 ^ 41) b)

instance zap.sugarOk_persistent (s : Loc) : Persistent (zap.sugarOk (GF := GF) s) := by
  unfold zap.sugarOk; infer_instance

end defs

end EtcdGrove
end Perennial
