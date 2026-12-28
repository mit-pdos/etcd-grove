/-
The proof of `Net/Spec/net/ListenConfig__Listen.lean`: `net.Listen`'s spec.
-/
module

public import Net.Spec.net.ListenConfig__Listen
public import Net.Spec.net.Listen

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]
variable [go.BasicIntoValInj]

theorem ListenConfig.Listen.wp_proof (hListen : _root_.Perennial.net.Listen.spec (GF := GF) (hG := hG)) :
    ListenConfig.Listen.spec (GF := GF) (hG := hG) := by
  intro lc v dq ctx nw hv hnw a
  wp_start as ⟨Hlc, %Hla, Htok⟩
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hlc
  iStructNamed Hlc
  wp_auto
  rw [hv]
  wp_auto
  wp_apply (hListen nw hnw a) $$ [Htok] as %li %err Hpost
  · iframe #
    iframe Htok
    ipureintro; exact Hla
  iapply HΦ
  isplitl [Control KeepAlive KeepAliveConfig mptcpStatus]
  · rw [← hv]
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · iexact Hpost

end proof

end net
end Perennial
