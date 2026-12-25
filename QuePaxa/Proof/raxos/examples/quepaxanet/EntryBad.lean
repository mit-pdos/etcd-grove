/- Lean-first (no Rocq counterpart).

The three entry points on a malformed deployment, or an index that is no machine's (`Orch.specBad`,
`Client.specBad`, `Server.specBad`): each calls `WellFormed(d)` first (its spec, `WellFormed.spec`:
`decide D.WF`) and, if it is false or the index is not below the number of clients or servers,
returns (rabia's `EntryBad.lean`).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.ClientSpec
public import QuePaxa.Spec.raxos.examples.quepaxanet.WellFormed
public import QuePaxa.Spec.raxos.examples.quepaxanet.proxyEnvSet

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos.examples.quepaxanet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem' : raxos.examples.quepaxanet.Assumptions]

set_option goose.wp.extras true

theorem Orch.wp_proofBad
    (wp_WellFormed : raxos.examples.quepaxanet.WellFormed.spec (GF := GF) (hG := hG)) :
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
    (wp_WellFormed : raxos.examples.quepaxanet.WellFormed.spec (GF := GF) (hG := hG)) :
    Client.specBad (GF := GF) (hG := hG) := by
  intro v D c hbad
  wp_start as #Hrepr
  ihave %Hlen := quepaxa_dist.deployRepr_lens v D $$ Hrepr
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

theorem Server.wp_proofBad [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_WellFormed : raxos.examples.quepaxanet.WellFormed.spec (GF := GF) (hG := hG)) :
    Server.specBad (GF := GF) (hG := hG) := by
  intro v D i hbad
  wp_start as #Hrepr
  ihave %Hlen := quepaxa_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  -- `proxyEnvSet()`: return if a proxy variable is set
  ihave #Ptl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  wp_apply wp_proxyEnvSet $$ [$Ptl] as %bp Hnp
  cases bp
  rotate_left
  · (try wp_auto)
    iapply HΦ; itrivial
  try simp only [Bool.false_eq_true, ↓reduceIte]
  iclear Hnp
  (try wp_auto)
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

end Perennial.raxos.examples.quepaxanet
