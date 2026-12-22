/-
The orchestrator, `swiftnet.go`'s `Orch(d)` on the well-formed deployment (`SwCfg.cfgD`,
`examples.swiftnet.Orch.spec`): `WellFormed(d)` (true), `choose(len(d.Replicas))`, the configuration
written (`conf.write`), `plan(conf, len(d.Clients))`, `configure` (the configuration protocol,
`configure.spec`), a wait, then remote's `Check` of the client machines' operations at
`serveAddrs(d)` against porcupine's model `swS` of the store `swRK γk` (`ModelLemmas.lean`'s
`swS_pendDec`, `swR_encOut_inj`), as dsv-epaxos's `Orch.wp_proof`. (Until B3b-os, 2026-12-01, the
kit's `Orch()` = `orch(Addrs(), ClientAddrs())` with `New`.)
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Orch
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.WellFormed
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.OrchPartsDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Deps
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ModelLemmas
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check
public import Perennial.Proof.time
public import Proof.math.rand.IntnPos

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.imdea_software.swiftpaxos.examples.swiftnet
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace cnode

theorem lintestN_spN : (↑EtcdGrove.lintest.lintestN : CoPset) ⊆ (⊤ \ ↑sp.spN) \ ↑linkN := by
  unfold EtcdGrove.lintest.lintestN sp.spN linkN
  solve_ndisj

theorem pendN_spN : (↑pendN : CoPset) ⊆ (⊤ \ ↑sp.spN) \ ↑linkN := by
  unfold pendN remoteN sp.spN linkN
  solve_ndisj

theorem pendN_sw : (↑pendN : CoPset) ⊆ ⊤ \ swEop := by
  rw [swEop_diff]; exact pendN_spN

theorem lintestN_sw : (↑EtcdGrove.lintest.lintestN : CoPset) ⊆ ⊤ \ (swEop ∪ ↑pendN) := by
  intro p hp
  rw [LawfulSet.mem_diff, LawfulSet.mem_union, not_or]
  refine ⟨CoPset.mem_full, ?_, ?_⟩
  · intro h
    have h1 : p ∈ (⊤ \ swEop : CoPset) := by rw [swEop_diff]; exact lintestN_spN p hp
    rw [LawfulSet.mem_diff] at h1
    exact h1.2 h
  · intro h
    have h1 := nclose_subseteq (nroot.@"remote") "pend" p h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "remote" by decide) p ⟨hp, h1⟩

end cnode

section proof
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [client.Assumptions] [examples.swiftnet.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF]
variable [SwCfg] [ρ : RemoteGS]

set_option goose.wp.extras true

open cnode in
theorem examples.swiftnet.Orch.wp_proof
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG))
    (wp_choose : orch.choose.spec (hG := hG)) (wp_plan : orch.plan.spec (hG := hG))
    (wp_configure : ∀ γ, orch.configure.spec (hG := hG) γ)
    (wp_serveAddrs : orch.serveAddrs.spec (hG := hG))
    (wp_Model : Model.spec (GF := netDistGF) (hG := hG))
    (wp_Codec : Codec.spec (GF := netDistGF) (hG := hG))
    (wp_gens : gens.spec (GF := netDistGF) (hG := hG))
    (wp_Check : github_com.mit_pdos.etcd_grove.examples.lib.remote.Check.spec (GF := netDistGF)
      (hG := hG) (St := St) (I := KIn) (O := BStr)) :
    examples.swiftnet.Orch.spec (hG := hG) := by
  intro γ γk γp v hrb
  rw [pendCtx_swS, pendLib_swS]
  wp_start as ⟨#Hd, Hw, #Hcom, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave #Hcc : context.isClosedchanInit (GF := netDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hd
  ihave #Henv := common_confEnv γ $$ Hcom
  have hnr := nReplicas_bounds
  have hnc := nClients_bounds
  have hlr : SwCfg.cfgD.replicas.length = (sint.Z v.Replicas'.len).toNat := Hlens.1
  have hlr0 : 0 ≤ sint.Z v.Replicas'.len := Hlens.2.1
  have hlc : SwCfg.cfgD.clients.length = (sint.Z v.Clients'.len).toNat := Hlens.2.2.1
  have hlc0 : 0 ≤ sint.Z v.Clients'.len := Hlens.2.2.2
  have hnr' : SwCfg.cfgD.replicas.length ≤ 34 := hnr.2
  have hnr1 : 1 ≤ SwCfg.cfgD.replicas.length := hnr.1
  have hnc' : SwCfg.cfgD.clients.length ≤ 130 := hnc.2
  have hrn : uint.nat v.Replicas'.len = nReplicas := by
    show uint.nat v.Replicas'.len = SwCfg.cfgD.replicas.length
    rw [hlr]; word
  have hcl : v.Clients'.len = W64 (nClients : Int) := by
    show v.Clients'.len = W64 (SwCfg.cfgD.clients.length : Int)
    rw [hlc]; word
  wp_auto
  wp_apply wp_WellFormed v SwCfg.cfgD $$ [Hd]
  · iframe #
  rw [decide_eq_true SwCfg.cfgWF]
  wp_auto
  wp_apply wp_choose v.Replicas'.len (by rw [hrn]; exact hnr.1) (by rw [hrn]; exact hnr.2)
    as %c ⟨%hc, %hcn⟩
  rw [hrn] at hcn
  imod conf.write γ c $$ [Hw] with #Hconfis
  · iframe Hw; ipureintro; exact hc
  rw [hcl]
  wp_apply wp_plan c hc as %csl %cs ⟨Hcsl, %hcs⟩
  wp_apply wp_configure γ v csl c cs hc hcn hcs.1 hcs.2 $$ [Hcsl] as -
  · iframe #
    iframe Hcsl
  wp_apply time.wp_Sleep
  wp_apply wp_Model as %m #Hm
  wp_apply wp_serveAddrs v $$ [] as %addrs Haddrs
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Haddrs with #Haddrs
  imodintro
  wp_apply (wp_Codec (sysK γk) swEop) as %cd #Hcd
  wp_apply wp_gens v.Clients'.len hlc0 as %g #Hg
  ihave #Hrand : isPkgInit (PROP := IProp netDistGF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_apply (_root_.Perennial.math.rand.wp_Intn_pos (GF := netDistGF)) (W64 8) (by decide)
    as %x %Hx
  wp_apply callTime.wp_proof as %d -
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  have hlen' : sint.Z addrs.len = (nClients : Int) := by
    have h1 := Hal.1; have h2 := Hal.2
    simp only [clientAddrs, swiftpaxos_dist.Deployment.serveAddrs, List.length_map] at h1
    show sint.Z addrs.len = (SwCfg.cfgD.clients.length : Int)
    have h3 : sint.nat addrs.len = (sint.Z addrs.len).toNat := rfl
    rw [h1, h3]; omega
  have hx1 : sint.Z (W64 1 + x) ≤ 8 := by have := Hx; word
  have hx0 : 0 ≤ sint.Z (W64 1 + x) := by have := Hx; word
  have hprod : sint.Z addrs.len * sint.Z (W64 1 + x) < 2 ^ 60 := by
    rw [hlen']
    have h8 : (nClients : Int) ≤ 130 := by have := hnc.2; omega
    have := Int.mul_le_mul h8 hx1 hx0 (by omega)
    omega
  ihave #Hm' := EtcdGrove.lintest.isModel_const (swS (GF := netDistGF)) m $$ Hm
  wp_apply wp_Check (swRK γk) (EtcdGrove.lintest.LinFam.const swS) (swR.vals (sysK γk) swEop).dec γp m
    addrs clientAddrs cd g (W64 1 + x) d pendN_sw lintestN_sw
    (PendDecV.toF (swS_pendDec _ _)) (swR_encOut_inj _ _) (fun st => sysK_timeless γk st) hrb
    (by rw [hlen']; have := hnc.2; omega) hx0 hprod 24
    (by simp only [readTries]; word)
    $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    simp only [swRK, swR, swR.vals]
    iexact Hg
  iapply HΦ
  itrivial

end proof

end Perennial.github_com.imdea_software.swiftpaxos
