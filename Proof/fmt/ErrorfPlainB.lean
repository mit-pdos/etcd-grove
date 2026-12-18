/-
The proof of `Spec/fmt/ErrorfPlainB.lean`: as `ErrorfPlain.lean`, over Perennial's `fmt.wp_Errorf_bytes`; the
message's literal prefix by `fmt.SprintfOutB_litPrefix`.
-/
module

public import Spec.fmt.ErrorfPlainB
public import Proof.fmt.ErrorfBytes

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

theorem fmt.ErrorfPlainB.wp_proof : fmt.ErrorfPlainB.spec (GF := GF) (hG := hG) := by
  intro B dqb format args_sl xs dq ⟨ds, hds, hnw⟩
  iintro %Φ ⟨#Hpkg, Hsl, Hbs, Hok⟩ HΦ
  wp_apply (_root_.Perennial.fmt.wp_Errorf_bytes B dqb format args_sl xs dq) $$ [$Hpkg $Hsl $Hbs $Hok]
    as %err ⟨Hsl, Hbs, %s, %Hs, Herr⟩
  iunfold _root_.Perennial.fmt.errorfErr at Herr
  icases Herr with ⟨%-, #HE, Hcase⟩
  simp only [hds, _root_.Perennial.fmt.wrapArgs, fmt.wrapArgsFrom_noW hnw]
  icases Hcase with ⟨%x, %hx, #Hcell⟩
  subst hx
  iapply HΦ
  iframe
  iexists s
  isplitr
  · unfold errStrCell; iexact Hcell
  isplitr
  · ipureintro; exact fmt.SprintfOutB_litPrefix Hs
  iexact HE

end proof

end EtcdGrove
end Perennial
