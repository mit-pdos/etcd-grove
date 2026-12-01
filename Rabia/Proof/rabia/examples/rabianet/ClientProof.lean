/-
(Ported from dsverify-lab `examples/rabia/proof/Proof/rabia/examples/rabianet/{Op,NewClient}.lean`,
run `rabia-r1wake-1`, onto our driver's Go and `Net/`.)

The driver's client machine (`rabianet.go`), over the well-formed deployment (`RbCfg`):
`mkClient(d, conf, c)` (claim and configure `Conf` with the servers' network addresses `netAddrs(d)`
and the deployment's number of clients, `ClientTcpInit` and `Connect` to the proxy of server
`c mod n`, `d.Servers[c % n].Proxy`, the mutex over the endpoint state), `runClient(d, c)` (wait for
the configuration at `d.Clients[c].Conf`, `mkClient`, then `remote.ServeClient` at
`d.Clients[c].Serve` with `Op`) and `Client(d, c)` (`WellFormed(d)` and the index check, both passed,
then `runClient`). `Op` is a hypothesis here (`Op.spec`).
-/
module

public import Rabia.Spec.rabia.examples.rabianet.Client
public import Rabia.Spec.rabia.examples.rabianet.WellFormed
public import Perennial.Proof.sync.Link
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode model Net rabia.internal.message
  rabia.internal.config rabia.internal.tcp rabia

/-- Server `k`'s entry of the deployment, as a Go value (`ServerProof`'s, which this file does not
import: a proof imports no proof). -/
theorem cl_server_val_get [GooseExts] [RbCfg] {k : Nat} (hk : k < maxS) :
    (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val)[k]? =
      some ⟨proxyAddr k, netAddr k, cfgAddr k⟩ := by
  have hk' : k < RbCfg.cfgD.servers.length := hk
  simp [proxyAddr, netAddr, cfgAddr, rabia_dist.Deployment.proxyAddrs,
    rabia_dist.Deployment.netAddrs, rabia_dist.Deployment.cfgAddrs,
    List.getElem?_eq_getElem hk', rabia_dist.ServerAddrs.val]

/-- Client `c`'s entry of the deployment, as a Go value: its serve and configuration addresses. -/
theorem client_val_get [GooseExts] [RbCfg] {c : Nat} (hc : c < nC) :
    (RbCfg.cfgD.clients.map rabia_dist.ClientAddrs.val)[c]? = some ⟨cliAddr c, cliCfgAddr c⟩ := by
  have hc' : c < RbCfg.cfgD.clients.length := hc
  simp [cliAddr, cliCfgAddr, rabia_dist.Deployment.serveAddrs, rabia_dist.Deployment.cliCfgAddrs,
    List.getElem?_eq_getElem hc', rabia_dist.ClientAddrs.val]

section pure
variable [RbCfg]

theorem outOk_outB (o : KvOutput GoString) (h : outOk o) : outB o := by
  cases o with
  | done => trivial
  | got w =>
    cases w with
    | none => trivial
    | some v => exact h

theorem clampO_val (o : KvOutput GoString) (h : outOk o) : (clampO o).1 = o := by
  simp [clampO_of o (outOk_outB o h)]

theorem kvOutV_outVal [GooseExts] (o : KvOutput GoString) : kvOutV o = outVal o := by
  rcases o with _ | _ | v <;> rfl

theorem kvInV_inVal [GooseExts] (i : KvInput GoString GoString) : kvInV i = inVal i := by
  cases i <;> rfl

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [math.rand.Hyps GF]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [go.BasicIntoValInj]
variable [sync.Assumptions] [_root_.Perennial.bufio.Assumptions]
variable [tcp_sem : rabia.internal.tcp.Assumptions] [msg_sem : rabia.internal.message.Assumptions]
variable [RbCfg]

set_option goose.wp.extras true

/-- `mkClient(d, conf, c)` (`mkClient.spec`). -/
theorem mkClient.wp_proof (wp_netAddrs : netAddrs.spec (GF := GF))
    (wp_configure : configure.spec (GF := GF))
    (wp_ClientTcpInit : ClientTcpInit.spec (GF := GF))
    (wp_ClientTCP_Connect : ClientTCP.Connect.spec (GF := GF)) :
    mkClient.spec (GF := GF) := by
  intro γ v cf c σ hc
  wp_start as ⟨#Hrepr, #Hcfg, Hcore, Hσ⟩
  ihave %Hok := cfgIs_ok' γ.rab cf $$ Hcfg
  have hS := maxS_le
  have hn : cf.n = maxS := Hok.n_eq
  have hn1 : 1 ≤ cf.n := by have := maxS_pos; omega
  have hc32 := lt_w32_of_lt_nC hc
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  unfold cliCore
  icases Hcore with ⟨#Hsh, HK, Hest, -⟩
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
    have h2 : nC ≤ 2 ^ 29 := nC_le29
    word
  rw [hnc]
  ihave #Hps' : ps ↦*□ peerStrs cf $$ [Hps]
  · rw [peerStrs_eq cf Hok]; iexact Hps
  iclear Hps
  wp_apply wp_configure _ cf $$ [$Hpkg $HC $Hps'] as #Hconf
  · ipureintro; exact Hok
  -- `ClientTcpInit(uint32(c), d.Servers[c % conf.N].Proxy)`
  have hm : c % cf.n < cf.n := Nat.mod_lt _ (by omega)
  have hmS : c % cf.n < maxS := by omega
  have hmod : sint.Z (W64 (c : Int) % W64 (cf.n : Int)) = ((c % cf.n : Nat) : Int) := by
    have e1 : (W64 (c : Int)).toNat = c := by simp; omega
    have e2 : (W64 (cf.n : Int)).toNat = cf.n := by simp; omega
    have e3 : (W64 (c : Int) % W64 (cf.n : Int)).toNat = c % cf.n := by
      rw [BitVec.toNat_umod, e1, e2]
    word
  ihave #Hrepr' := Hrepr
  iunfold rabia_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨#Hss, -⟩
  have hk0 : 0 ≤ sint.Z (W64 (c : Int) % W64 (cf.n : Int)) := by rw [hmod]; omega
  have hkl : sint.Z (W64 (c : Int) % W64 (cf.n : Int)) < sint.Z v.Servers'.len := by
    have h1 : maxS = (sint.Z v.Servers'.len).toNat := hls
    rw [hmod]; omega
  have hlk : (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val)[
      (sint.Z (W64 (c : Int) % W64 (cf.n : Int))).toNat]? =
      some ⟨proxyAddr (c % cf.n), netAddr (c % cf.n), cfgAddr (c % cf.n)⟩ := by
    rw [hmod, Int.toNat_natCast]; exact cl_server_val_get hmS
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int) % W64 (cf.n : Int))) _ v.Servers' DFrac.discard
    _ hk0 hlk $$ Hss with ⟨#Hel, -⟩
  iStructNamed Hel
  have hb : 0 ≤ sint.Z (W64 (c : Int) % W64 (cf.n : Int)) ∧
      sint.Z (W64 (c : Int) % W64 (cf.n : Int)) < sint.Z v.Servers'.len := ⟨hk0, hkl⟩
  have hnz : uint.Z (W64 (cf.n : Int)) ≠ 0 := by word
  simp only [confV]
  repeat (first | (simp only [hb, hnz, _root_.and_self, ↓reduceIte]) | wp_auto)
  ihave #Htcp : (isPkgInit (PROP := IProp GF) pkg_id.rabia.internal.tcp) $$ []
  · iPkgInit
  have hcw : (W32 (uint.Z (W64 (c : Int)))).toNat = c := by word
  wp_apply (wp_ClientTcpInit γ cf (W32 (uint.Z (W64 (c : Int)))) (proxyAddr (c % cf.n))
    (by rw [hcw]; exact hc)) $$ [$Htcp $Hconf] as %t ⟨%γc, #Hchs, Hprod, Hown⟩
  rw [hcw]
  ihave Hest1 := (BigSepL.bigSepL_lookup (i := c % cf.n)
    (by rw [List.getElem?_range hmS])) $$ Hest
  try wp_auto
  try wp_auto
  iapply wp_fupd
  wp_apply (wp_ClientTCP_Connect γ cf c γc t hc) $$ [$Htcp $Hconf $Hsh $Hcfg $Hown $Hest1]
  try wp_auto
  iStructNamed «$r0»
  irename t => Htf
  irename mu => Hmuf
  ipersist Htf
  ipersist Hmuf
  ihave Hat : clientAt γ c «$r0_ptr» γc $$ [next Hprod HK]
  · unfold clientAt
    iexists 0, [], []
    iframe Hprod HK
    isplitr
    · ipureintro; exact ⟨rfl, by omega, fun m hm => absurd hm (by simp)⟩
    rw [show (W32 ((0 : Nat) : Int) : w32) = 0 from rfl]
    iexact next
  imod sync.init_Mutex (clientAt γ c «$r0_ptr» γc) ⊤ _ $$ «$v2» [Hat] with #Hlock
  · inext; iexact Hat
  imodintro
  iapply HΦ
  unfold is_sys
  iexists t, «$v2_ptr», γc, cf
  iframe #

section client
variable [ρ : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]

open github_com.mit_pdos.etcd_grove.examples.lib.remote in
/-- `runClient(d, c)` (`c < nC`, `d` the well-formed deployment): the configuration, the client's
system (`mkClient`), then `remote.ServeClient` at its serve address; it never returns. -/
theorem runClient.wp_proof (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := KIn) (O := KOut))
    (wp_waitConf : waitConf.spec (GF := GF)) (wp_mkClient : mkClient.spec (GF := GF))
    (wp_Op : Op.spec (GF := GF)) (wp_attempt' : attempt.spec (GF := GF))
    (γ : Names) (c : Nat) (σ : GMap GoString Bool) (v : rabia.examples.rabianet.Deployment)
    (hc : c < nC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗
        rabia_dist.deployRepr v RbCfg.cfgD ∗ cliCore γ c ∗
        ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ ∗
        remoteAddr (Gg := hG.goose_globalGS) (kvR γ) (cliAddr c) ∗
        mapCtx (Gg := hG.goose_globalGS) (I := KIn) }}
      (App (App (Val (@! rabia.examples.rabianet.runClient)) (Val #v)) (Val #(W64 c)))
    {{ RET #(); False }} := by
  wp_start as ⟨#Hrepr, Hcore, Hσ, #Hra, #Hmap⟩
  have hc32 := lt_w32_of_lt_nC hc
  have hS := maxS_le
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  ihave #Hsh : shared γ $$ [Hcore]
  · unfold cliCore; icases Hcore with ⟨#H, -⟩; iexact H
  ihave #Hproto := shared_cliCfgProto γ c hc $$ Hsh
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Hrepr' := Hrepr
  iunfold rabia_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, #Hcs⟩
  have hcz : sint.Z (W64 (c : Int)) = (c : Int) := by word
  have hk0 : 0 ≤ sint.Z (W64 (c : Int)) := by rw [hcz]; omega
  have hkl : sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by
    have h1 : nC = (sint.Z v.Clients'.len).toNat := hlc
    rw [hcz]; omega
  have hlk : (RbCfg.cfgD.clients.map rabia_dist.ClientAddrs.val)[(sint.Z (W64 (c : Int))).toNat]? =
      some ⟨cliAddr c, cliCfgAddr c⟩ := by
    rw [hcz, Int.toNat_natCast]; exact client_val_get hc
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) _ v.Clients' DFrac.discard _ hk0 hlk $$ Hcs
    with ⟨#Hel, -⟩
  iStructNamed Hel
  have hb : 0 ≤ sint.Z (W64 (c : Int)) ∧ sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len :=
    ⟨hk0, hkl⟩
  have hns : v.Servers'.len = W64 (maxS : Int) := by
    have h1 : maxS = (sint.Z v.Servers'.len).toNat := hls
    have hz : sint.Z v.Servers'.len = (maxS : Int) := by omega
    word
  repeat (first | (simp only [hb, _root_.and_self, ↓reduceIte]) | wp_auto)
  rw [hns]
  wp_apply wp_waitConf γ (cliCfgAddr c) $$ [] as %cv ⟨%cf, %Hv, #Hcfg⟩
  · iframe #
  subst Hv
  wp_apply wp_mkClient γ v cf c σ hc $$ [$Hpkg $Hrepr $Hcfg $Hcore $Hσ] as %l #Hsys
  irename sys => Hsysp
  ipersist Hsysp
  irename c => Hcp
  ipersist Hcp
  repeat (first | (simp only [hb, _root_.and_self, ↓reduceIte]) | wp_auto)
  wp_apply (wp_Codec γ) as %cd #Hcd
  wp_apply wp_attempt' as %d -
  try wp_auto
  wp_apply wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (kvR γ)) _ _ _ _ cd d
    (fun sys => iprop(⌜sys = interface.mkOk (go.GoType.PointerType Sys.ty) #l⌝ ∗ is_sys γ c l))
    $$ [] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplit
  · -- the operation: client `c`'s request
    iapply opMaybe_svcOp
    unfold opMaybe
    iintro %sys %i %Φo
    iintro !> %Φr ⟨⟨%Hsys, #Hs⟩, HL, -⟩ HΦr
    subst Hsys
    ihave HAU := slotUpd_opAU γ i Φo $$ HL
    simp only [RBase.svc, kvR, inV]
    wp_auto
    rw [← kvInV_inVal]
    wp_apply wp_Op γ c l i.1 (fun _ _ o => Φo (clampO o)) hc i.2.1 $$ [$Hpkg $Hs $HAU]
      as %o Ho
    try wp_auto
    iapply HΦr
    isplitr
    · iframe #
    icases Ho with (%Ho | ⟨%σ, %σ', %out, %Hout, HQ⟩)
    · subst Ho
      iright; ipureintro; rfl
    · obtain ⟨rfl, -, hok⟩ := Hout
      ileft
      iexists clampO out
      iframe HQ
      ipureintro
      rw [clampO_val out hok, kvOutV_outVal]
  · -- the client's system
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    iframe #
    ipureintro; rfl

/-- `Client(d, c)` (`Client.spec`). -/
theorem Client.wp_proof
    (wp_WellFormed : rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := KIn) (O := KOut))
    (wp_waitConf : waitConf.spec (GF := GF)) (wp_mkClient : mkClient.spec (GF := GF))
    (wp_Op : Op.spec (GF := GF)) (wp_attempt' : attempt.spec (GF := GF)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro γ c σ v hc
  wp_start as ⟨#Hrepr, Hcore, Hσ, #Hra, #Hmap⟩
  have hc32 := lt_w32_of_lt_nC hc
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  have hlz : sint.Z v.Clients'.len = (nC : Int) := by
    have h1 : nC = (sint.Z v.Clients'.len).toNat := hlc
    omega
  have hC := nC_le29
  wp_auto
  wp_apply wp_WellFormed v RbCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true RbCfg.cfgWF]
  wp_auto
  wp_if_destruct
  · exfalso
    word
  try wp_auto
  wp_apply (runClient.wp_proof wp_Codec wp_ServeClient wp_waitConf wp_mkClient wp_Op wp_attempt'
    γ c σ v hc) $$ [$Hpkg $Hrepr $Hcore $Hσ $Hra $Hmap] as Hf
  iexfalso; iexact Hf

end client

end proof

end Perennial.rabia.examples.rabianet
