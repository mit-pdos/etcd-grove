/-
A zap logger that writes nothing below a level `m` (p2-su-zap, 2026-12-24): what `zap.Config.Build` gives, from which its `Fatal`
is proved to exit, and so that it is a `zapLoggerOk` logger when `m` is `FatalLevel` (`Proof/go_uber_org/zap/LoggerAtOk.lean`).
-/
module

public import Spec.go_uber_org.zap.Defs
public import Spec.go_uber_org.zap.zapcore.CoreWrites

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

/-- **What a logger whose core can write also needs** (persistent): somewhere to report zap's own failures
(`errorOutput`), and a level enabler that decides when to add a stack trace (`addStack`). -/
def zap.writerOk (l : Loc) : IProp GF :=
  iprop((∃ e : GoInterface, l.[go_uber_org.zap.Logger, go!"errorOutput"] ↦□ e ∗ zapcore.errSinkOk e) ∗
    (∃ (a : GoInterface) (k : Int), l.[go_uber_org.zap.Logger, go!"addStack"] ↦□ a ∗ zapcore.enablerOk k a))

instance zap.writerOk_persistent (l : Loc) : Persistent (zap.writerOk (GF := GF) l) := by
  unfold zap.writerOk; infer_instance

/-- **`l` is a zap logger that writes nothing below level `m`, its name shorter than `B` bytes**
(persistent; p2-su-zap, 2026-12-24: the logger `zap.Config.Build` builds). Its core meets the
core contract at `m` (`zapcore.coreOk`: `nopCore`, or the `ioCore` and sampler `zap.Config.Build` makes), it is
not in development mode and has the default terminal hooks (`nil`: `WriteThenPanic`, `WriteThenFatal`),
its clock is a `systemClock`. A core that can write at some level (`m' < 128`; a level is an `int8`) comes
with what `Logger.check` then uses (`writerOk`). The name is bounded for `Named` (`strings.Join`); the
other fields are some values (`clone` loads the whole struct). -/
def zap.loggerW (m : Int) (B : Nat) (l : Loc) : IProp GF :=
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

instance zap.loggerW_persistent (m : Int) (B : Nat) (l : Loc) :
    Persistent (zap.loggerW (GF := GF) m B l) := by
  unfold zap.loggerW; infer_instance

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
def zapLoggerAt (m : Int) (l : Loc) : IProp GF := iprop(⌜l ≠ null⌝ ∗ □ zap.loggerW m (2 ^ 40) l)

instance zapLoggerAt_persistent (m : Int) (l : Loc) : Persistent (zapLoggerAt (GF := GF) m l) := by
  unfold zapLoggerAt; infer_instance

/-- A lower threshold and a longer name bound ask less. -/
theorem zap.loggerW_mono (m m' : Int) (B B' : Nat) (hm : m' ≤ m) (h : B ≤ B') (l : Loc) :
    zap.loggerW (GF := GF) m B l ⊢ zap.loggerW m' B' l := by
  unfold zap.loggerW
  iintro ⟨⟨%co, %k, #H1, #Hco, %hk, #Hw⟩, #H2, #H3, #H4, #H5, ⟨%n, #Hn, %Hlen⟩, #H6, #H7, #H8, #H9⟩
  iframe #
  ipureintro
  omega

end defs

end EtcdGrove
end Perennial
