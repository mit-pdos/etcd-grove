/- Lean-first (no Rocq counterpart).

The three entry points on a malformed deployment, or an index that is no machine's (`Orch.specBad`,
`Client.specBad`, `Server.specBad`): each calls `WellFormed(d)` first (its spec, `WellFormed.spec`:
`decide D.WF`) and, if it is false or the index is not below the number of clients or servers,
returns.
-/
module

public import Rabia.Spec.rabia.examples.rabianet.Orch
public import Rabia.Spec.rabia.examples.rabianet.Client
public import Rabia.Spec.rabia.examples.rabianet.Server
public import Rabia.Spec.rabia.examples.rabianet.WellFormed

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

set_option goose.wp.extras true

theorem Orch.wp_proofBad
    (wp_WellFormed : rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG)) :
    Orch.specBad (GF := GF) (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ
  itrivial

theorem Client.wp_proofBad
    (wp_WellFormed : rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG)) :
    Client.specBad (GF := GF) (hG := hG) := by
  intro v D c hbad
  wp_start as #Hrepr
  ihave %Hlen := rabia_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hc : D.nc ≤ uint.nat c := hbad.resolve_left (fun h => h hD)
    rw [decide_eq_true hD]
    wp_auto
    repeat' wp_if_destruct
    all_goals first
      | (iapply HΦ; itrivial)
      | (exfalso; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

theorem Server.wp_proofBad
    (wp_WellFormed : rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG)) :
    Server.specBad (GF := GF) (hG := hG) := by
  intro v D i hbad
  wp_start as #Hrepr
  ihave %Hlen := rabia_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hi : D.ns ≤ uint.nat i := hbad.resolve_left (fun h => h hD)
    rw [decide_eq_true hD]
    wp_auto
    repeat' wp_if_destruct
    all_goals first
      | (iapply HΦ; itrivial)
      | (exfalso; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

end proof

end Perennial.rabia.examples.rabianet
