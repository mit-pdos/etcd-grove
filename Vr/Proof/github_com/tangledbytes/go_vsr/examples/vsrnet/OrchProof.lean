/-
vr's orchestrator (`vsrnet.go`'s `Orch`, notes/dsv-vr.md): `Configure(CfgAddrs(), choose())`
(the orchestrator fixes the number of replicas of its chosen configuration with its size token,
`conf_size`, before it sends it), then `remote.Check(Model(), ClientAddrs(), Codec(), Gen, Ops,
attempt())` against the far side's store `kvR γ.gn` and the map's porcupine model `kvS`. Ported
from dsverify-lab `examples/vr/proof/VsrProof/Top/Orch.lean` (its `RunRemote`, recorder and
porcupine axiom replaced by remote's `Check`, as paxos's kit `Orch.wp_proof`).
-/
module

public import Proof.math.rand.IntnPos
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ConfDefs
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.KitProofDefs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check
public import Net.Spec.net.Dial
public import Net.Spec.net.Listen
public import Net.Spec.net.Listener__Accept
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Net.Spec.net.Conn__RemoteAddr
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.OrchProofDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## Masks, the model's decoder -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

set_option goose.wp.extras true

theorem Orch.wp_proof
    (wp_Check : github_com.mit_pdos.etcd_grove.examples.lib.remote.Check.spec (GF := GF) (hG := hG)
      (St := VsrModel.Store) (I := KIn) (O := KOut))
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_Configure : Configure.spec (GF := GF) (hG := hG))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG)) :
    Orch.spec (GF := GF) (hG := hG) := by
  intro γ γp v hrb
  rw [pendCtx_kvS, pendLib_kvS]
  wp_start as ⟨#Hd, #Hsys, Hsize, #Hcp, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  have hnc : VsrWire.Cfg.cfgD.nc ≤ 8192 := hwf.nc_le
  ihave #Hcc : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  wp_auto
  -- the deployment's check: well formed
  wp_apply (wp_WellFormed v VsrWire.Cfg.cfgD) $$ []
  · iframe #
  rw [decide_eq_true hwf]
  wp_auto
  -- the configuration
  iunfold vr_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  wp_apply choose.wp_proof as %h %r %Hc
  have hn : uint.nat v.Servers'.len = VsrWire.Cfg.cfgD.ns := by
    rw [show VsrWire.Cfg.cfgD.ns = VsrWire.Cfg.cfgD.servers.length from rfl]; word
  rw [hn]
  have hok : ConfOk VsrWire.Cfg.cfgD.ns VsrWire.Cfg.cfgD.ns h r := ⟨rfl, Hc⟩
  iapply fupd_wp
  imod conf_size γ hok $$ Hsys Hsize with #Hf
  imodintro
  wp_apply (wp_Configure γ v _ h r hok) $$ []
  · iframe #
    iunfold vr_dist.deployRepr
    iframe #
  -- the check
  wp_apply wp_Model as %m #Hm
  wp_apply (serveAddrs.wp_proof v VsrWire.Cfg.cfgD) $$ [] as %addrs Haddrs
  · iframe #
    iunfold vr_dist.deployRepr
    iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Haddrs with #Haddrs
  imodintro
  wp_apply (wp_Codec γ.gn) as %cd #Hcd
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_apply math.rand.wp_Intn_pos (W64 8) (by decide) as %x %Hx
  wp_apply attempt.wp_proof as %d -
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  have hlen' : sint.Z addrs.len = VsrWire.Cfg.cfgD.nc := by
    have := Hal.1
    rw [show VsrWire.Cfg.cfgD.serveAddrs.length = VsrWire.Cfg.cfgD.nc by
      simp [vr_dist.Deployment.serveAddrs]] at this
    word
  have hx8 : sint.Z (W64 1 + x) ≤ 8 := by word
  have hx0 : 0 ≤ sint.Z (W64 1 + x) := by word
  generalize hN : VsrWire.Cfg.cfgD.nc = N at hlen' hnc
  have hb1 : sint.Z addrs.len < 2 ^ 31 := by rw [hlen']; omega
  have hb3 : sint.Z addrs.len * sint.Z (W64 1 + x) < 2 ^ 60 := by
    rw [hlen']
    have : (N : Int) * sint.Z (W64 1 + x) ≤ 8192 * 8 :=
      Int.mul_le_mul (by omega) hx8 hx0 (by omega)
    omega
  ihave #Hm' := EtcdGrove.lintest.isModel_const kvS m $$ Hm
  wp_apply wp_Check (kvR γ.gn) (EtcdGrove.lintest.LinFam.const kvS) (kvR.vals γ.gn).dec γp m addrs
    VsrWire.Cfg.cfgD.serveAddrs cd _ (W64 1 + x) d
    pendN_vsr lintestN_vsr (PendDecV.toF (kvS_pendDec γ.gn)) (kvR_encOut_inj γ.gn) (fun st => kvR_timeless γ.gn st)
    hrb hb1 hx0 hb3 24 (by simp only [readTries]; word)
    $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    iapply (show ⊢ EtcdGrove.lintest.genSpec (GF := GF)
        (functions github_com.tangledbytes.go_vsr.examples.vsrnet.Gen [])
        (fun x => iprop(∃ i, ⌜x = (kvR.vals (Gg := hG.goose_globalGS) γ.gn).iv i⌝)) from wp_Gen)
  iapply HΦ
  itrivial

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
