/-
`(*FlagSet).Args` (see its spec).
-/
module

public import Spec.flag.FlagSet__Args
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

theorem flag.FlagSet.Args.wp_proof : flag.FlagSet.Args.spec (GF := GF) (hG := hG) := by
  intro f st
  wp_start as H
  unfold flag.ownFlagSet
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  wp_auto
  iapply HΦ
  isplitl
  rotate_left
  · iexact Hargs
  iexists v, fm, am
  iframe Hf Hformal Hactual
  iframe #
  ipureintro
  exact ⟨Hv, Hfm, Ham⟩

end proof

end EtcdGrove
end Perennial
