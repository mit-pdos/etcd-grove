/-
**`fmt.Sprintf(text + "%q", ss)`** of one `[]string` returns some string: proved over the real `Sprintf`
(`fmt.Sprintf.wp_proofOne`, `fmt.pp.printsArg_strs_q`). Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Spec.fmt.SprintfStrs
public import Proof.fmt.PrintStrs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

theorem fmt.SprintfStrs.wp_proof [HasExt reflectExt] : fmt.SprintfStrs.spec (GF := GF) (hG := hG) := by
  intro text args_sl sl ss dq dqs htext
  iintro %Φ ⟨#Hpkg, Hargs, Hsl⟩ HΦ
  rw [show text ++ go!"%q" = text ++ [W8 37, _root_.Perennial.fmt.verb_q] from rfl]
  wp_apply (_root_.Perennial.fmt.Sprintf.wp_proofOne (_root_.Perennial.fmt.pp.printsArg_strs_q dqs sl ss)
    (by simp [_root_.Perennial.fmt.DirVerb]) text args_sl dq htext) $$ [$Hargs $Hsl] as %s -
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
