/- Lean-first (no Rocq counterpart).

The entry points on a malformed deployment (or an index that is no machine's): each calls
`WellFormed(d)` (`RET #(decide D.WF)`), then returns at once (`Orch`, `Master`: `¬ D.WF`; `Client`,
`Replica`: also the index check `uint64(len(...)) <= c`).
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Orch
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Client
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Master
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Replica
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.WellFormed

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [master.Assumptions] [epaxos.Assumptions] [log.Assumptions] [net.http.Assumptions]

set_option goose.wp.extras true

theorem Orch.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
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

theorem Master.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Master.specBad (GF := GF) (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ
  itrivial

theorem Client.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Client.specBad (GF := GF) (hG := hG) := by
  intro v D c hbad
  wp_start as #Hrepr
  ihave %Hlen := epaxos_dist.deployRepr_lens v D $$ Hrepr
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
      | (apply False.elim; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

theorem Replica.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Replica.specBad (GF := GF) (hG := hG) := by
  intro v D i hbad
  wp_start as #Hrepr
  ihave %Hlen := epaxos_dist.deployRepr_lens v D $$ Hrepr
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
      | (apply False.elim; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
