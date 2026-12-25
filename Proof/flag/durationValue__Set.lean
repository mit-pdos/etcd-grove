/-
`(*durationValue).Set` (see its spec). `time.ParseDuration`'s spec is a hypothesis.
-/
module

public import Spec.flag.durationValue__Set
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

theorem flag.durationValue.Set.wp_proof
    (wp_ParseDuration : time.ParseDuration.specText (GF := GF) (hG := hG)) :
    flag.durationValue.Set.spec (GF := GF) (hG := hG) := by
  intro p v d hd
  wp_start as Hp
  wp_auto
  wp_apply wp_ParseDuration d hd
  iapply HΦ
  iexact Hp

end proof

end EtcdGrove
end Perennial
