/-
The orchestrator (`rabianet.go`'s `Orch(d)`) on the well-formed deployment (`Orch.spec`): `WellFormed(d)`
(true), `choose(ns)` for the deployment's `ns` servers, the configuration recorded (`setCfg`, from
`orchCore`'s key set) and sent (`Configure`), `time.Sleep` for a random time, then `remote.Check` of the
clients' operations at their serve addresses (`serveAddrs(d)`), each a random `1 ≤ k ≤ K = 8`, against
the key-value map with pending puts (`kvS`, `Model()`), over `kvR γ` (`Codec()`), with the generator
`gens(nc)`. Its callees' specs are hypotheses (the linking module passes them).
-/
module

public import Rabia.Spec.rabia.examples.rabianet.Orch
public import Rabia.Spec.rabia.examples.rabianet.WellFormed
public import Rabia.Proof.rabia.examples.rabianet.ModelLemmas
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check
public import Perennial.Proof.time
public import Proof.math.rand.IntnPos

@[expose] public section

variable [Perennial.rabia.RbCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode model Net rabia
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [math.rand.Hyps GF]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [go.BasicIntoValInj]
variable [ρ : RemoteGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

set_option goose.wp.extras true

/-- `Orch(d)` (`Orch.spec`). -/
theorem Orch.wp_proof
    (wp_WellFormed : rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG))
    (wp_choose : choose.spec (GF := GF)) (wp_Configure : Configure.spec (GF := GF))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_serveAddrs : serveAddrs.spec (GF := GF))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_gens : gens.spec (GF := GF) (hG := hG))
    (wp_Check : github_com.mit_pdos.etcd_grove.examples.lib.remote.Check.spec (GF := GF) (hG := hG)
      (St := KSt) (I := KIn) (O := KOut))
    (wp_attempt : attempt.spec (GF := GF)) :
    Orch.spec (GF := GF) (hG := hG) := by
  intro γ γp v hrb
  rw [pendCtx_kvS, pendLib_kvS]
  wp_start as ⟨#Hd, Hcore, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave %Hlen := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hd
  ihave #Hcc : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  unfold orchCore
  icases Hcore with ⟨#Hsh, HK⟩
  wp_auto
  wp_apply wp_WellFormed v RbCfg.cfgD $$ [Hd]
  · iframe #
  rw [decide_eq_true RbCfg.cfgWF]
  wp_auto
  have hns : v.Servers'.len = W64 (maxS : Int) := by
    have h1 := Hlen.1; have h2 := Hlen.2.1; have := maxS_le
    unfold maxS at *; word
  rw [hns]
  wp_apply wp_choose as %cf %hc
  ihave #Hrab : isRabia γ.rab $$ [Hsh]
  · unfold shared; icases Hsh with ⟨#H, -⟩; iexact H
  iapply fupd_wp
  imod (setCfg γ.rab ⊤ (by simp) cf []) $$ [Hrab HK] with ⟨-, #Hcfg⟩
  · iframe #; iframe; ipureintro; exact ⟨by simp, hc⟩
  imodintro
  wp_apply wp_Configure γ v cf $$ []
  · iframe #
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  try wp_auto
  wp_apply math.rand.wp_Intn_pos (W64 3000 + W64 1) (by decide) as %w0 -
  wp_apply time.wp_Sleep
  try wp_auto
  wp_apply wp_Model as %m #Hm
  wp_apply wp_serveAddrs v RbCfg.cfgD $$ [] as %addrs Haddrs
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Haddrs with #Haddrs
  imodintro
  wp_apply (wp_Codec γ) as %cd #Hcd
  wp_apply wp_gens v.Clients'.len Hlen.2.2.2 as %g #Hg
  try wp_auto
  wp_apply math.rand.wp_Intn_pos (W64 8) (by decide) as %x %Hx
  wp_apply wp_attempt as %d -
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  have hlen' : sint.Z addrs.len = (nC : Int) := by
    have h1 := Hal.1
    have h2 := Hal.2
    rw [rabia_dist.Deployment.length_serveAddrs] at h1
    unfold nC; rw [h1]; exact (Int.toNat_of_nonneg h2).symm
  have hnc1 := nC_pos
  have hnc2 := nC_le27
  have hx8 : sint.Z (W64 8) = 8 := rfl
  have hops : sint.Z (W64 1 + x) = 1 + sint.Z x := by word
  have c1 : sint.Z addrs.len < 2 ^ 31 := by rw [hlen']; omega
  have c2 : 0 ≤ sint.Z (W64 1 + x) := by omega
  have c3 : sint.Z addrs.len * sint.Z (W64 1 + x) < 2 ^ 60 := by
    rw [hlen', hops]
    have : (nC : Int) * (1 + sint.Z x) ≤ 2 ^ 29 * 8 :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have c4 : sint.nat (W64 1 + x) * readTries ≤ 24 := by simp only [readTries]; word
  try wp_auto
  ihave #Hm' := EtcdGrove.lintest.isModel_const kvS m $$ Hm
  wp_apply wp_Check (kvR γ) (EtcdGrove.lintest.LinFam.const kvS) (kvR.vals γ).dec γp m addrs _ cd g
    (W64 1 + x) d pendN_rabia lintestN_rabia
    (PendDecV.toF (kvS_pendDec γ)) (kvR_encOut_inj γ) (fun st => kvR_timeless γ st) hrb c1 c2 c3 24 c4
    $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    simp only [kvR, kvR.vals]
    iexact Hg
  iapply HΦ
  itrivial

end proof

end Perennial.rabia.examples.rabianet
