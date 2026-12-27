/-
`time.Duration.String()` (`time/time.go:947`, go1.27.3): a `Duration` is an `fmt.argOk` argument over Perennial's spec of it
(`Perennial/Spec/time/Duration__String.lean`: the text of the duration, `time.durationString`; proved in Perennial since
perennial#778). `fmt.Printf`'s `%v` of a `Duration` calls it (`fmt.argsOk`, `Spec/fmt/Errorf.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.fmt.Errorf
public import Perennial.Proof.time
public import Perennial.Spec.time.Duration__String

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

/-- A `Duration` argument is `fmt.argOk`: its `String()` has `fmt.stringMethodSpec`, and it has
no `Format` or `Error` method. -/
theorem time.Duration.String.argOk (H : _root_.Perennial.time.Duration.String.spec (GF := GF) (hG := hG))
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
