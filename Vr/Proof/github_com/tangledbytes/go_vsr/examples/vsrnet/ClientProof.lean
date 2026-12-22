/-
Client machine `c`'s program (`vsrnet.go`'s `Client`, notes/dsv-vr.md): `mkClient(Addrs(),
waitConf(CfgAddrs(), 1 + c), c)`, then `remote.ServeClient(c, ClientAddrs()[c], newClient, Op,
Codec(), attempt())` with `newClient` returning the system made before.

Against remote's `ServeClient.spec` (remote-serveclient): `newClient` is a one-shot WP, which here
consumes the client's exclusive system (`sysRes`: its go-vsr client, the ghost layer's request
counter `nextReq`) and starts the far side's count of served calls (`budUsed_zero`); each call of
`Op` comes with one of the address's call units (`budUnit`), counted by `budUsed_add`, which bounds
the request counter by the address's budget (24 units: `Check`'s 8 operations of `readTries`
attempts), well below the ghost layer's 2^28 (`Op.spec`'s `n < 2 ^ 28`).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.MkClientProofDefs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ClientProofDefs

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

theorem Client.wp_proof
    (codec_ok : vsrnet.codecOk (GF := GF) (hG := hG))
    (wp_Op : Op.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec (GF := GF) (hG := hG) (I := KIn) (O := KOut))
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_waitConf : waitConf.spec (GF := GF) (hG := hG))
    (wp_mkClient : mkClient.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro γ c v hc
  wp_start as ⟨#Hd, #Hcp, #Hnp, #HsysI, #HregI, Hnext, #Hra, %Hbud, Hfr⟩
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  have hnc : VsrWire.Cfg.cfgD.nc ≤ 8192 := hwf.nc_le
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Hkit : encoding.json.kitCodecOk (GF := GF) vsrnet.scanF $$ []
  · have hk := codec_ok
    unfold vsrnet.codecOk at hk
    iapply hk
  ihave #Hd' := Hd
  iunfold vr_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls Hlc
  have hcl : c < VsrWire.Cfg.cfgD.clients.length := hc
  wp_auto
  -- the deployment's check and the index's
  wp_apply (wp_WellFormed v VsrWire.Cfg.cfgD) $$ []
  · iframe #
  rw [decide_eq_true hwf]
  wp_auto
  rw [decide_eq_false (show ¬ uint.Z v.Clients'.len ≤ uint.Z (W64 (c : Int)) by word)]
  wp_auto
  -- runClient
  wp_func_call
  wp_call
  wp_auto
  have hb : 0 ≤ sint.Z (W64 (c : Int)) ∧ sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  obtain ⟨ca, hca⟩ : ∃ ca, VsrWire.Cfg.cfgD.clients[c]? = some ca := ⟨_, List.getElem?_eq_getElem hcl⟩
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) ca.val v.Clients' DFrac.discard
    (VsrWire.Cfg.cfgD.clients.map vr_dist.ClientAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (c : Int))).toNat = c by word, List.getElem?_map, hca]; rfl)
    $$ Hc with ⟨#Hca, -⟩
  icases (ClientAddrs.ClientAddrs_access_load_Conf (GF := GF) _ ca.val DFrac.discard).access_strict $$ Hca with ⟨Hf, -⟩
  wp_auto
  have hcfa : ca.conf ∈ VsrWire.Cfg.cfgD.cfgAddrs := by
    unfold vr_dist.Deployment.cfgAddrs
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? hca))
  have hns' : v.Servers'.len = W64 (VsrWire.Cfg.cfgD.ns : Int) := by
    rw [show VsrWire.Cfg.cfgD.ns = VsrWire.Cfg.cfgD.servers.length from rfl]; word
  rw [hns']
  wp_apply (wp_waitConf γ ca.conf hcfa) $$ [] as %cf #Hcf
  · iframe #
  wp_apply (wp_mkClient γ c v cf hc) $$ [Hnext Hfr] as %x Hres
  · iframe; iframe #
  rw [ite_eq_left hb]
  icases (ClientAddrs.ClientAddrs_access_load_Serve (GF := GF) _ ca.val DFrac.discard).access_strict $$ Hca with ⟨Hf', -⟩
  wp_auto
  have hsa : ca.serve = VsrWire.Cfg.cfgD.serveAddrs.getD c [] := by
    simp [vr_dist.Deployment.serveAddrs, List.getD_eq_getElem?_getD, List.getElem?_map, hca]
  rw [hsa]
  wp_apply (wp_Codec γ.gn) as %cd #Hcd
  wp_apply attempt.wp_proof as %d -
  wp_apply (wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (kvR γ.gn)) (W64 (c : Int))
    (VsrWire.Cfg.cfgD.serveAddrs.getD c []) _
    (functions github_com.tangledbytes.go_vsr.examples.vsrnet.Op []) cd d
    (sysTok γ c (VsrWire.Cfg.cfgD.serveAddrs.getD c []))) $$ [Hres sys] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplitl []
  · iapply (Op_svcOp wp_Op γ c hc _ Hbud) $$ Hpkg
  -- `newClient(c)`: the system made before, with the far side's count at none
  iintro %Φn HΦn
  wp_auto
  iapply HΦn
  unfold sysTok
  iexists 1, 0
  isplitr
  · ipureintro; omega
  isplitl [Hres]
  · iexact Hres
  iapply budUsed_zero

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
