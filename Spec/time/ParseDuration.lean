/-
`time.ParseDuration(s)` (`time/format.go:1621`, go1.27.3) of the text `d.String()` of a duration `d` that is not
negative: `d`. `time.durationText` is that text (`Duration.format`, `time/time.go:957`). (real start-up, 2026-12-24)

**Not proved, and linked nowhere**: Perennial does not translate `ParseDuration` (`Perennial/Code/time.toml`), and its spec
of `Duration.String` returns some string. The proof that needs it (`embed.parseCompactionRetention`) takes this spec as a
hypothesis. Lean-first.
-/
module

public import Perennial.Proof.time.Base
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.internal.strconv.FormatBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

/-- The decimal form of `n` (`time.fmtInt`). -/
def time.natText (n : Nat) : GoString := internal.strconv.fmtUint (W64 n) (W64 10)

/-- The `p` low decimal digits of `v` in front of `acc`, zeros at the end dropped (`time.fmtFrac`'s loop). -/
def time.fracDigits : Nat → Nat → GoString → GoString
  | _, 0, acc => acc
  | v, p + 1, acc =>
    time.fracDigits (v / 10) p (if acc = [] ∧ v % 10 = 0 then [] else W8 (48 + (v % 10 : Nat)) :: acc)

/-- The fraction `v % 10^p / 10^p`: `.` and its digits, or nothing when it is zero (`time.fmtFrac`). -/
def time.fracText (v p : Nat) : GoString :=
  if time.fracDigits v p [] = [] then [] else W8 46 :: time.fracDigits v p []

/-- The text `d.String()` of a duration of `u` nanoseconds: `0s`, `15ns`, `1.5µs`, `2ms`, `1.5s`, `1h0m10s`. -/
def time.durationText (u : Nat) : GoString :=
  if u = 0 then go!"0s"
  else if u < 1000 then time.natText u ++ go!"ns"
  else if u < 1000000 then time.natText (u / 1000) ++ (time.fracText u 3 ++ [W8 194, W8 181, W8 115])
  else if u < 1000000000 then time.natText (u / 1000000) ++ (time.fracText u 6 ++ go!"ms")
  else
    let s := u / 1000000000
    let secs := time.natText (s % 60) ++ (time.fracText u 9 ++ go!"s")
    if s < 60 then secs
    else if s < 3600 then time.natText (s / 60) ++ (go!"m" ++ secs)
    else time.natText (s / 3600) ++ (go!"h" ++ (time.natText (s / 60 % 60) ++ (go!"m" ++ secs)))

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- **`time.ParseDuration(s)`** of the text of a duration `d ≥ 0`: `d`, and no error. -/
abbrev time.ParseDuration.spec : Prop :=
  ∀ (d : w64), 0 ≤ sint.Z d →
  {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
    (App (Val (@! time.ParseDuration)) (Val #(time.durationText (sint.nat d))))
  {{ RET (PairV #d #GoInterface.nil); True }}

end spec

end Perennial
