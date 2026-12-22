/-
`vsrnet.mkClient` (notes/dsv-vr.md): client `c`'s go-vsr client (id `c + 1`) over a new `*TCP` at
its machine's address `Addrs()[1 + c]`, with the configuration's replicas (`replicas`), a `*Real`
time and the discarding logger (`logger`): the system's resource at counter 1 (`sysRes`). Ported
from dsverify-lab `examples/vr/proof/VsrProof/Top/NewProof.lean` (`wp_mkClient`), without the
client's invariant (`ClientDefs.lean`).

The library pieces `logger` needs, which no model gives yet (notes/dsv-vr.md, "Hypotheses"), are
the callees' specs `log.slog.New.spec` and `log.slog.DiscardHandler.load_spec`
(`Spec/log/slog/Logger.lean`; `logger.wp_proof`, `KitLib.lean`).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.OpProofDefs
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.KitLib
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.time
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.MkClientProofDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

attribute [local instance] GooseGlobalGS.gooseInvGS
attribute [local instance] Perennial.github_com.tangledbytes.go_vsr.examples.vsrnet.jsonCodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [encoding.json.DecoderRep GF]

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

set_option goose.wp.extras true

theorem mkClient.wp_proof (wp_NewTCP : pkg.network.NewTCP.spec (GF := GF) (hG := hG))
    (wp_New : log.slog.New.spec (GF := GF) (hG := hG))
    (wp_Discard : log.slog.DiscardHandler.load_spec (GF := GF) (hG := hG))
    (wp_RegisterJSON : RegisterJSON.spec (GF := GF) (hG := hG))
    (wp_NewReal : pkg.time.NewReal.spec (GF := GF) (hG := hG))
    (wp_clientNew : pkg.client.New.spec (GF := GF) (hG := hG)) :
    mkClient.spec (GF := GF) (hG := hG) := by
  intro γ c v cf hc
  wp_start as ⟨#Hd, #Hcf, #Hprotos, #HsysI, #HregI, Hnext, #Hkit, Hfr⟩
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  have hns0 : 1 ≤ VsrWire.Cfg.cfgD.ns := hwf.ns_pos
  have hnc : VsrWire.Cfg.cfgD.nc ≤ 8192 := hwf.nc_le
  ihave #Hfd := kit_frameDecoderSet $$ []
  · iPkgInit
  unfold confOk
  icases Hcf with ⟨%n, %h, %r, ⟨%Hcf, %Hok⟩, #Hsize⟩
  subst Hcf
  ihave #Hnp : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.network $$ []
  · iPkgInit
  ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.client $$ []
  · iPkgInit
  ihave #Htp : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.time $$ []
  · iPkgInit
  ihave #Hd' := Hd
  iunfold vr_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  wp_auto
  wp_apply wp_RegisterJSON $$ [Hfr] as #Hcs
  · iframe
  have hcl : c < VsrWire.Cfg.cfgD.clients.length := hc
  have hb : 0 ≤ sint.Z (W64 (c : Int)) ∧ sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  obtain ⟨ca, hca⟩ : ∃ ca, VsrWire.Cfg.cfgD.clients[c]? = some ca := ⟨_, List.getElem?_eq_getElem hcl⟩
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) ca.val v.Clients' DFrac.discard
    (VsrWire.Cfg.cfgD.clients.map vr_dist.ClientAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (c : Int))).toNat = c by word, List.getElem?_map, hca]; rfl)
    $$ Hc with ⟨Hca, -⟩
  icases (ClientAddrs.ClientAddrs_access_load_VSR (GF := GF) _ ca.val DFrac.discard).access_strict $$ Hca with ⟨Hf, -⟩
  wp_auto
  have hma : ca.vsr = meC c := by
    simp [meC, List.getD_eq_getElem?_getD, List.getElem?_map, hca]
  rw [hma]
  wp_apply (wp_NewTCP vsrnet.scanF (meC c) γ (meC_mem c hc)) as %tcp ⟨#Htcp, Hsnd⟩
  · iframe #
  wp_apply (replicas.wp_proof v VsrWire.Cfg.cfgD) $$ [] as %ms Hms
  · iframe #
  wp_apply wp_NewReal as %rl %Hrl
  wp_apply (requestMs.wp_proof (W64 (r : Int)) (by have := Hok.2.2; word)) as %rq -
  wp_apply (logger.wp_proof wp_New wp_Discard) as %lg #Hlg
  have hlen : VsrWire.Cfg.cfgD.members.length = VsrWire.Cfg.cfgD.ns := by
    simp [vr_dist.Deployment.members]
  wp_apply (wp_clientNew vsrnet.scanF _ γ (DFrac.own 1) VsrWire.Cfg.cfgD.members
    (by rw [hlen]; omega) (by rw [hlen]; omega) (fun a ha => ha) Hrl) $$ [Hsnd Hms] as %vc ⟨-, Hvc⟩
  · iframe #
    iframe Hms
    dsimp only
    isplitr
    · unfold pkg.network.isNet
      iexists tcp, meC c
      iframe #
      ipureintro; rfl
    unfold pkg.network.netSender
    iexists tcp
    iframe
    ipureintro; rfl
  have hid : uint.nat (W64 (c : Int) + W64 1) = c + 1 := by word
  dsimp only at *
  rw [hid]
  have hlnc : v.Clients'.len = W64 (VsrWire.Cfg.cfgD.nc : Int) := by
    rw [show VsrWire.Cfg.cfgD.nc = VsrWire.Cfg.cfgD.clients.length from rfl]; word
  rw [hlnc]
  iapply HΦ
  unfold sysRes
  iexists _, tcp, vc, false, false, ⟨0, none⟩, n
  iframe
  iframe #
  ipureintro
  exact ⟨rfl, Nat.le_refl 1, fun _ => ⟨rfl, rfl⟩⟩

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
