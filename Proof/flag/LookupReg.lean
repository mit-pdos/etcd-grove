/-
`(*FlagSet).Lookup` of a registered flag (its spec at a name that is registered): a pointer to that flag.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Spec.flag.FlagSet__Lookup
public import Proof.flag.Lemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section lookup
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

theorem flag.ownFlagSet_wf (f : Loc) (st : flag.FlagSetSt) :
    flag.ownFlagSet (GF := GF) f st ⊢ ⌜st.wf⌝ := by
  unfold flag.ownFlagSet
  iintro ⟨%v, %fm, %am, H⟩
  iNamed H
  ipureintro
  exact Hv.2.2

theorem flag.ownFlagSet_find (f : Loc) (st : flag.FlagSetSt) (fl : _root_.Perennial.flag.Flag) (hfl : fl ∈ st.flags) :
    flag.ownFlagSet (GF := GF) f st ⊢ ⌜st.flags.find? (fun g => decide (g.Name' = fl.Name')) = some fl⌝ := by
  unfold flag.ownFlagSet
  iintro ⟨%v, %fm, %am, H⟩
  iNamed H
  ipureintro
  exact Hv.2.2.find hfl

theorem flag.lookup_registered (wp_Lookup : flag.FlagSet.Lookup.spec (GF := GF) (hG := hG))
    (f : Loc) (st : flag.FlagSetSt) (fl : _root_.Perennial.flag.Flag) (hfl : fl ∈ st.flags) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st }}
      (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Lookup")) (Val #fl.Name'))
    {{ (l : Loc), RET #l; flag.ownFlagSet f st ∗ flag.isFlagPtr l fl }} := by
  iintro %Φ ⟨#Hpkg, Hf⟩ HΦ
  ihave %hfind := flag.ownFlagSet_find f st fl hfl $$ Hf
  wp_apply wp_Lookup f st fl.Name' $$ [Hf] as %l ⟨Hf, Hl⟩
  · iframe Hf
  rw [hfind]
  iapply HΦ
  iframe

end lookup

end EtcdGrove
end Perennial
