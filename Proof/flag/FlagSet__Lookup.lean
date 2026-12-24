/-
`(*FlagSet).Lookup` (see its spec).
-/
module

public import Spec.flag.FlagSet__Lookup
public import Proof.flag.Lemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

theorem flag.FlagSet.Lookup.wp_proof : flag.FlagSet.Lookup.spec (GF := GF) (hG := hG) := by
  intro f st name
  wp_start as H
  unfold flag.ownFlagSet
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  wp_auto
  wp_apply flag.wp_lookup1N $$ Hformal as Hformal
  iapply HΦ
  isplitl
  · iexists v, fm, am
    iframe Hf Hformal Hactual
    iframe #
    ipureintro
    exact ⟨Hv, Hfm, Ham⟩
  · cases hl : fm !! name with
    | none =>
      have hf : st.flags.find? (fun fl => decide (fl.Name' = name)) = none := by
        rw [List.find?_eq_none]
        intro x hx hd
        have h1 := (Hfm name).2 (List.mem_map.2 ⟨x, hx, of_decide_eq_true hd⟩)
        rw [hl] at h1; cases h1
      simp only [hf]
      ipureintro
      rfl
    | some l =>
      ihave ⟨%fl, %hfl, #Hl⟩ := Hptrs $$ %_ %_ %hl
      have hf : st.flags.find? (fun g => decide (g.Name' = name)) = some fl := by
        rw [← hfl.2]; exact Hv.2.2.find hfl.1
      simp only [hf, Option.getD_some]
      iexact Hl

end proof

end EtcdGrove
end Perennial
