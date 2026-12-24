/-
`fmt.Errorf` of basic arguments (`fmt.ArgWf`: strings, integers, booleans): some error, from `fmt.ErrorfStrs.spec`, with no
argument to lend. What a caller uses that returns the error and looks at nothing of it. (real start-up, 2026-12-24)
Lean-first.
-/
module

public import Spec.fmt.ErrorfStrs
public import Proof.fmt.StrArgs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section argok
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- `nil` or a basic value. -/
def fmt.basicArg (a : GoInterface) : Prop :=
  a = GoInterface.nil ∨ ∃ ii, a = interface.ok ii ∧ _root_.Perennial.fmt.ArgWf ii

end argok

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem fmt.basicArg_string (x : GoString) : fmt.basicArg (interface.mkOk go.string #x) :=
  Or.inr ⟨_, rfl, argWf_string (hG := hG) (sem := sem) x⟩

/-- See the file header. The format parses (`fmt.fmtDirectives`). -/
theorem fmt.wp_Errorf_basic (hErrorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) (format : GoString)
    (args_sl : GoSlice) (args : List GoInterface) (hf : (_root_.Perennial.fmt.fmtDirectives format).isSome = true)
    (ha : ∀ a ∈ args, fmt.basicArg a) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); errOk (GF := GF) (hG := hG) err }} := by
  wp_start_folded as Hsl
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 hf
  wp_apply hErrorf format args_sl args (DFrac.own 1) (DFrac.own 1) (fun _ => none) ds hds (fmt.strArgsAt_basic _ ds args ha)
    $$ [Hsl] as %e ⟨-, -, He, -⟩
  · iframe Hsl
    iapply fmt.bytesOwn_noLent
  iapply HΦ
  iexact He

end proof

end EtcdGrove
end Perennial
