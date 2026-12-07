/- Lean-first (no Rocq counterpart).

The four entry points on a malformed deployment, or an index that is no machine's
(`Orch.specBad`, `Client.specBad`, `Master.specBad`, `Replica.specBad`): each calls `WellFormed(d)`
first (its spec, `WellFormed.spec`: `decide D.WF`) and, if it is false or the index is not below
the number of clients or replicas, returns.
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Orch
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Client
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Master
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Replica
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.WellFormed

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section proof
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [client.Assumptions] [examples.swiftnet.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF]

set_option goose.wp.extras true

theorem examples.swiftnet.Orch.wp_proofBad
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG)) :
    examples.swiftnet.Orch.specBad (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ
  itrivial

theorem examples.swiftnet.Master.wp_proofBad
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG)) :
    examples.swiftnet.Master.specBad (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ
  itrivial

theorem examples.swiftnet.Client.wp_proofBad
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG)) :
    examples.swiftnet.Client.specBad (hG := hG) := by
  intro v D c hbad
  wp_start as #Hrepr
  ihave %Hlen := swiftpaxos_dist.deployRepr_lens v D $$ Hrepr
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

theorem examples.swiftnet.Replica.wp_proofBad
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG)) :
    examples.swiftnet.Replica.specBad (hG := hG) := by
  intro v D i hbad
  wp_start as #Hrepr
  ihave %Hlen := swiftpaxos_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hi : D.nr ≤ uint.nat i := hbad.resolve_left (fun h => h hD)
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

end Perennial.github_com.imdea_software.swiftpaxos
