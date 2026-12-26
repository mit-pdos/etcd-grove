/-
`time.Duration.String()` (`time/time.go:947`, go1.27.3): the text of the duration (proved: `Proof/time/Duration__String.lean`). Perennial's
spec of it returns some string (`Perennial/Spec/time/Duration__String.lean`). `fmt.Printf`'s `%v` of a `Duration` calls it (`fmt.argsOk`,
`Spec/fmt/Errorf.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.fmt.Errorf
public import Perennial.Proof.time
public import Spec.time.Duration__format

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.time.Assumptions]

/-- `d.String()`: the duration in Go's `72h3m0.5s` form (`time.durationString`). It needs nothing. -/
abbrev time.Duration.String.spec : Prop :=
  ∀ (d : _root_.Perennial.time.Duration),
  {{ (True : IProp GF) }}
    (App (Val (d @!! _root_.Perennial.time.Duration.ty @!! go!"String")) (Val #()))
  {{ RET #(time.durationString (sint.Z d)); True }}

/-- The text of a duration that is not negative. -/
theorem time.durationString_nonneg {z : Int} (h : 0 ≤ z) : time.durationString z = time.durationText z.toNat := by
  unfold time.durationString
  rw [ite_eq_right (by omega), show z.natAbs = z.toNat by omega]

/-- A `Duration` argument is `fmt.argOk`: its `String()` has `fmt.stringMethodSpec`, and it has
no `Format` or `Error` method. -/
theorem time.Duration.String.argOk (H : time.Duration.String.spec (GF := GF) (hG := hG))
    (d : _root_.Perennial.time.Duration) :
    ⊢ fmt.argOk (GF := GF) (interface.mkOk _root_.Perennial.time.Duration.ty #d) := by
  simp only [fmt.argOk]
  iintro
  iright; iright
  isplitr
  · unfold fmt.stringMethodSpec
    imodintro
    iintro %Φ HΦ
    iapply H d $$ [] [HΦ]
    · itrivial
    inext
    iintro -
    iapply HΦ
  · ipureintro; fmt_method_facts

end spec

end EtcdGrove
end Perennial
