/-
The driver's server machine (`rabianet.go`): `runServer(d, conf, i)` (claim and configure `Conf`,
`ServerInit` at `d.Servers[i]`'s proxy and network addresses, `Prologue`, `ServerMain`, which never
returns) and `Server(d, i)` (`WellFormed(d)` and the index check, both passed on the well-formed
deployment; wait for the configuration at `d.Servers[i].Conf`, then `runServer`). Every server runs
Rabia: the configuration's number of servers is the deployment's (`RCfg.Ok.n_eq`), so `i < n`. The
server package's specs (`roles/server/Spec.lean`) and the driver's callees are hypotheses here.
-/
module

public import Rabia.Spec.rabia.examples.rabianet.Server
public import Rabia.Spec.rabia.examples.rabianet.WellFormed
public import Rabia.Proof.rabia.roles.server.Spec

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode model Net rabia.internal.message
  rabia.internal.config rabia.internal.tcp rabia

/-- Server `k`'s entry of the deployment, as a Go value: its proxy, network and configuration
addresses. -/
theorem server_val_get [GooseExts] [RbCfg] {k : Nat} (hk : k < maxS) :
    (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val)[k]? =
      some ⟨proxyAddr k, netAddr k, cfgAddr k⟩ := by
  have hk' : k < RbCfg.cfgD.servers.length := hk
  simp [proxyAddr, netAddr, cfgAddr, rabia_dist.Deployment.proxyAddrs,
    rabia_dist.Deployment.netAddrs, rabia_dist.Deployment.cfgAddrs, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk', rabia_dist.ServerAddrs.val]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [srv_sem : rabia.roles.server.Assumptions]
variable [math.rand.Hyps GF]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [go.BasicIntoValInj]
variable [RbCfg]

set_option goose.wp.extras true

/-- `runServer(d, conf, i)` (`i < n`, `d` the well-formed deployment): `configure` with `Conf`
claimed, then server `i`'s `ServerInit`, `Prologue`, `ServerMain`; it never returns. -/
theorem runServer.wp_proof
    (wp_ServerInit : rabia.roles.server.ServerInit.spec (GF := GF))
    (wp_Prologue : rabia.roles.server.Server.Prologue.spec (GF := GF))
    (wp_ServerMain : rabia.roles.server.Server.ServerMain.spec (GF := GF))
    (wp_configure : configure.spec (GF := GF)) (wp_netAddrs : netAddrs.spec (GF := GF))
    (γ : Names) (v : rabia.examples.rabianet.Deployment) (cf : RCfg) (k : Nat)
    (σ : GMap GoString Bool) (hk : k < cf.n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗
        rabia_dist.deployRepr v RbCfg.cfgD ∗ cfgIs γ.rab cf ∗ serverCore γ k ∗
        ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }}
      (App (App (App (Val (@! rabia.examples.rabianet.runServer)) (Val #v)) (Val #(confV cf)))
        (Val #(W64 k)))
    {{ RET #(); False }} := by
  wp_start as ⟨#Hrepr, #Hcfg, Hcore, Hσ⟩
  ihave %Hok := cfgIs_ok' γ.rab cf $$ Hcfg
  have hkS : k < maxS := by have := Hok.n_le_maxS; omega
  have hS := maxS_le
  have hC := nC_le
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  ihave #Hsrv : isPkgInit (PROP := IProp GF) pkg_id.rabia.roles.server $$ []
  · iPkgInit
  ihave #Hsh : shared γ $$ [Hcore]
  · unfold serverCore; icases Hcore with ⟨#H, -⟩; iexact H
  wp_auto
  -- `configure(netAddrs(d), conf, uint64(len(d.Clients)))`
  wp_apply wp_netAddrs v RbCfg.cfgD $$ [Hrepr] as %ps Hps
  · iexact Hrepr
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod conf_claim σ ⊤ (by simp) $$ [$Hpkg $Hσ] with HC
  imodintro
  have hnc : v.Clients'.len = W64 (nC : Int) := by
    have h1 : nC = (sint.Z v.Clients'.len).toNat := hlc
    have hz : sint.Z v.Clients'.len = (nC : Int) := by omega
    have h2 : nC ≤ 2 ^ 27 := nC_le27
    word
  rw [hnc]
  ihave #Hps' : ps ↦*□ peerStrs cf $$ [Hps]
  · rw [peerStrs_eq cf Hok]; iexact Hps
  iclear Hps
  irename Hps' => Hps
  wp_apply wp_configure _ cf $$ [$Hpkg $HC $Hps] as #Hconf
  · ipureintro; exact Hok
  -- `ServerInit(uint32(i), d.Servers[i].Proxy, d.Servers[i].Net)`
  iunfold rabia_dist.deployRepr at Hrepr
  icases Hrepr with ⟨#Hss, -⟩
  have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by word
  have hk0 : 0 ≤ sint.Z (W64 (k : Int)) := by rw [hkz]; omega
  have hkl : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by
    have h1 : maxS = (sint.Z v.Servers'.len).toNat := hls
    rw [hkz]; omega
  have hlk : (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val)[(sint.Z (W64 (k : Int))).toNat]? =
      some ⟨proxyAddr k, netAddr k, cfgAddr k⟩ := by
    rw [hkz, Int.toNat_natCast]; exact server_val_get hkS
  icases ownSlice_elem_acc (sint.Z (W64 (k : Int))) _ v.Servers' DFrac.discard _ hk0 hlk $$ Hss
    with ⟨#Hel, -⟩
  iStructNamed Hel
  have hb : 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len :=
    ⟨hk0, hkl⟩
  repeat (first | (simp only [hb, _root_.and_self, ↓reduceIte]) | wp_auto)
  have hk32 : (W32 (uint.Z (W64 (k : Int)))).toNat = k := by
    have := lt_w32_of_lt_maxS hkS; word
  wp_apply (wp_ServerInit γ cf k _ hk32 hk) $$ [$Hsrv $Hconf $Hcfg $Hcore] as %s Hb
  try wp_auto
  wp_apply (wp_Prologue γ cf k s) $$ [$Hsrv $Hconf $Hsh $Hcfg $Hb] as Hr
  wp_apply (wp_ServerMain γ cf k s) $$ [$Hsrv $Hconf $Hsh $Hcfg $Hr] as Hf
  iexfalso; iexact Hf

/-- `Server(d, i)` (`Server.spec`). -/
theorem Server.wp_proof
    (wp_WellFormed : rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG))
    (wp_ServerInit : rabia.roles.server.ServerInit.spec (GF := GF))
    (wp_Prologue : rabia.roles.server.Server.Prologue.spec (GF := GF))
    (wp_ServerMain : rabia.roles.server.Server.ServerMain.spec (GF := GF))
    (wp_configure : configure.spec (GF := GF)) (wp_netAddrs : netAddrs.spec (GF := GF))
    (wp_waitConf : waitConf.spec (GF := GF)) :
    Server.spec (GF := GF) (hG := hG) := by
  intro γ k σ v hk
  wp_start as ⟨#Hrepr, Hshare, Hσ⟩
  have hS := maxS_le
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  have hlz : sint.Z v.Servers'.len = (maxS : Int) := by
    have h1 : maxS = (sint.Z v.Servers'.len).toNat := hls
    omega
  unfold serverShare
  icases Hshare with ⟨Hcore, -⟩
  ihave #Hsh : shared γ $$ [Hcore]
  · unfold serverCore; icases Hcore with ⟨#H, -⟩; iexact H
  ihave #Hproto := shared_cfgProto γ k hk $$ Hsh
  wp_auto
  wp_apply wp_WellFormed v RbCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true RbCfg.cfgWF]
  wp_auto
  have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by word
  wp_if_destruct
  · exfalso
    have : k < maxS := hk
    word
  ihave #Hrepr' := Hrepr
  iunfold rabia_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨#Hss, -⟩
  have hk0 : 0 ≤ sint.Z (W64 (k : Int)) := by rw [hkz]; omega
  have hkl : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by
    rw [hkz]; have : k < RbCfg.cfgD.ns := hk; omega
  have hlk : (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val)[(sint.Z (W64 (k : Int))).toNat]? =
      some ⟨proxyAddr k, netAddr k, cfgAddr k⟩ := by
    rw [hkz, Int.toNat_natCast]; exact server_val_get hk
  icases ownSlice_elem_acc (sint.Z (W64 (k : Int))) _ v.Servers' DFrac.discard _ hk0 hlk $$ Hss
    with ⟨#Hel, -⟩
  iStructNamed Hel
  have hb : 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len :=
    ⟨hk0, hkl⟩
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_auto
  have hns : v.Servers'.len = W64 (maxS : Int) := by word
  rw [hns]
  wp_apply wp_waitConf γ (cfgAddr k) $$ [] as %cv ⟨%cf, %Hv, #Hcfg⟩
  · iframe #
  subst Hv
  ihave %Hok := cfgIs_ok' γ.rab cf $$ Hcfg
  have hkn : k < cf.n := by rw [Hok.n_eq]; exact hk
  try wp_auto
  wp_apply (runServer.wp_proof wp_ServerInit wp_Prologue wp_ServerMain wp_configure wp_netAddrs
    γ v cf k σ hkn) $$ [$Hpkg $Hrepr $Hcfg $Hcore $Hσ] as Hf
  iexfalso; iexact Hf

end proof

end Perennial.rabia.examples.rabianet
