/-
The proof of `Match`: `MatchWithWriters` of the matchers, each made a `MatchWriter` that ignores the writer.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__Match
public import Spec.github_com.soheilhy.cmux.matchersToMatchWriters
public import Spec.github_com.soheilhy.cmux.cMux__MatchWithWriters

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.cMux.Match.wp_proof
    (hM : cmux.matchersToMatchWriters.spec (GF := GF) (hG := hG))
    (hW : cmux.cMux.MatchWithWriters.spec (GF := GF) (hG := hG)) :
    cmux.cMux.Match.spec (GF := GF) (hG := hG) := by
  intro m l la P Q V M sl fs
  wp_start as ⟨Hm, Hsl, #Hfs, #HV⟩
  wp_auto
  wp_apply hM sl fs V M $$ [$Hsl $Hfs] as %sl' %gs ⟨Hsl', #Hgs⟩
  wp_apply hW m l la P Q V M sl' gs $$ [$Hm $Hsl' $Hgs $HV] as %l' H
  iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
