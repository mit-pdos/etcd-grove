/-
vr's server machines (`vsrnet.go`'s `Server`, `runReplica`, `logger`, `replicas`, `Addrs`;
notes/dsv-vr.md), ported from dsverify-lab `examples/vr/proof/VsrProof/Top/{Serve,NewProof,Shares}.lean`
(`wp_runReplica`, `wp_serve`, `wp_Server`, `wp_logger`, `wp_replicas`, `serverRes`).

* `srvShare γ id`: server machine `id`'s share of the start (the lab's `serverRes`): the protocols
  of the go-vsr addresses (`VsrWire.protos γ`) and of the configuration addresses (`confProtos γ`),
  the ghost layer's invariants, and replica `id - 1`'s initial model state (used only if `id ≤ N`:
  the start gives it to every server machine, N being chosen later by the orchestrator, as the lab).
  No address token: the net extension's `addrTok` is the pure `addrOk`, which `addrProto` holds.
* The driver's codec registered (`encoding.json.codecSet`, the lab's `registerJSON`) comes from
  `RegisterJSON()`'s call (`RegisterJSON.spec`, `KitLib.lean`), from the machine's boot resource
  `codecFresh`. The
  frame-decoder hook set (`events.frameDecoderSet`) and `network.ErrNoConn`'s value are the
  package facts of `vsrwire` (which the driver links) and `network` (`kit_frameDecoderSet`,
  `Conf.lean`).
* The `log/slog` hypotheses (no model here) are `Spec/log/slog/Logger.lean`'s; `logger()`,
  `Addrs()`, `RegisterJSON()` are `KitLib.lean`'s.
* `runReplica.spec`/`wp_proof`: replica `id - 1 < N` at `Addrs()[NC + id]`, the configuration's
  replicas its members; the event loop forever (`RET; False`).
* `Server.spec`/`wp_proof`: `waitConf` (`confOk γ`: N with `fact γ (.size N)`), `runReplica` if
  `id ≤ N`, then the sleep loop forever.
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.KitLib
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.replica
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.network
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.events
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.vsrkv
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.time
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.json
public import Perennial.Spec.time.Sleep
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ServerProofDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

attribute [local instance] Perennial.github_com.tangledbytes.go_vsr.examples.vsrnet.jsonCodec

/-! ## The server machine's share -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

end defs

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS] [encoding.json.DecoderRep GF]

end defs2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS]
variable [encoding.json.DecoderRep GF] [encoding.json.EncoderRep GF]
variable [vw_sem : github_com.tangledbytes.go_vsr.examples.vsrwire.Assumptions]

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

set_option goose.wp.extras true

theorem runReplica.wp_proof
    (wp_New : log.slog.New.spec (GF := GF) (hG := hG))
    (wp_Discard : log.slog.DiscardHandler.load_spec (GF := GF) (hG := hG))
    (codec_ok : examples.vsrnet.codecOk (GF := GF) (hG := hG))
    (wp_RegisterJSON : RegisterJSON.spec (GF := GF) (hG := hG))
    (wp_NewTCP : pkg.network.NewTCP.spec (GF := GF) (hG := hG))
    (wp_TCP_Run : pkg.network.TCP.Run.spec (GF := GF) (hG := hG))
    (wp_Recv : pkg.network.TCP.Recv.spec (GF := GF) (hG := hG))
    (wp_StoreNew : vsrkv.New.spec (GF := GF) (hG := hG))
    (wp_Handle_value : vsrkv.Store.Handle_value.spec (GF := GF) (hG := hG))
    (wp_NewReal : pkg.time.NewReal.spec (GF := GF) (hG := hG))
    (wp_ReplicaNew : pkg.replica.New.spec (GF := GF) (hG := hG))
    (wp_Run : pkg.replica.Replica.Run.spec (GF := GF) (hG := hG))
    (wp_Submit : pkg.replica.Replica.Submit.spec (GF := GF) (hG := hG)) :
    runReplica.spec (GF := GF) (hG := hG) := by
  intro γ i n h r hconf hi v
  wp_start as ⟨#Hd, #Hprotos, #HsysI, #HregI, Hrep, #Hsize, Hfr⟩
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  ihave #Hfd := kit_frameDecoderSet $$ []
  · iPkgInit
  have hk := codec_ok
  unfold examples.vsrnet.codecOk at hk
  ihave #Hkit := hk
  ihave #HnP : pkg.network.netProtos γ $$ [Hprotos]
  · unfold pkg.network.netProtos; iexact Hprotos
  ihave #Hd' := Hd
  iunfold vr_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  have hsl : i < VsrWire.Cfg.cfgD.servers.length := hi
  wp_auto
  wp_apply wp_RegisterJSON $$ [Hfr] as #Hset
  · iframe
  have hb : 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) < sint.Z v.Servers'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  obtain ⟨sa, hsa⟩ : ∃ sa, VsrWire.Cfg.cfgD.servers[i]? = some sa := ⟨_, List.getElem?_eq_getElem hsl⟩
  icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) sa.val v.Servers' DFrac.discard
    (VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (i : Int))).toNat = i by word, List.getElem?_map, hsa]; rfl)
    $$ Hs with ⟨#Hsa, -⟩
  icases (ServerAddrs.ServerAddrs_access_load_VSR (GF := GF) _ sa.val DFrac.discard).access_strict $$ Hsa with ⟨Hf, -⟩
  wp_auto
  have hmemb : sa.vsr ∈ VsrWire.members := by
    show sa.vsr ∈ VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.vsr
    exact List.mem_map_of_mem (List.mem_of_getElem? hsa)
  have hmem : sa.vsr ∈ VsrWire.addrs := VsrWire.members_sub _ hmemb
  ihave #Hnet : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.network $$ []
  · iPkgInit
  wp_apply (wp_NewTCP examples.vsrnet.scanF sa.vsr γ hmem) as %tcp ⟨#Htcp, Hts⟩
  · iframe #
  wp_apply wp_StoreNew as %st Hst
  ihave #Hh := wp_Handle_value st $$ []
  · iPkgInit
  wp_apply (wp_heartbeatMs _ (by have := hconf.2.1; word)) as %hb -
  wp_apply wp_NewReal as %rl %Hrl
  wp_apply (wp_replicas v VsrWire.Cfg.cfgD) $$ [] as %ms Hms
  · iframe #
  wp_apply (wp_logger wp_New wp_Discard) as %lg #Hlg
  have hmsl : VsrWire.Cfg.cfgD.members.length = n := by
    rw [hconf.1]; simp [vr_dist.Deployment.members]
  have hid : uint.nat (W64 (i : Int)) = i := by word
  ihave #Hrp : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.replica $$ []
  · iPkgInit
  wp_apply (wp_ReplicaNew examples.vsrnet.scanF
    ⟨hb * W64 1000000, methods (go.GoType.PointerType vsrkv.Store.ty) go!"Handle" #st,
      interface.mkOk (go.GoType.PointerType pkg.network.TCP.ty) #tcp,
      interface.mkOk (go.GoType.PointerType pkg.time.Real.ty) #rl, W64 (i : Int),
      ms, lg⟩ γ n i tcp sa.vsr (DFrac.own 1) _
      (vsrkv.isStore st) hid (by rw [hconf.1]; exact hi) hmsl (by rw [hconf.1]; omega)
      (fun a ha => ha) rfl Hrl) $$ [Hts Hst Hrep Hms]
    as %rp ⟨-, Hrp⟩
  · iframe; iframe #
  have hget : VsrWire.addrs[VsrWire.addrs.idxOf sa.vsr]? = some sa.vsr := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
  ihave #Hps := Hprotos
  iunfold VsrWire.protos at Hps
  ihave #Hpa := (BigSepL.bigSepL_lookup (PROP := IProp GF)
    (Φ := fun _ a => addrProto (Gg := hG.goose_globalGS) a (VsrWire.protoOf γ) (VsrWire.protoOf γ))
    hget) $$ Hps
  iunfold addrProto at Hpa
  icases Hpa with ⟨%γa, -, -, #Htok, -⟩
  wp_apply wp_fork $$ []
  · wp_apply (wp_TCP_Run tcp γ sa.vsr) as %e -
    · iframe; iframe #
    itrivial
  have hRun := wp_Run
  wp_for
  wp_apply (wp_Recv tcp γ sa.vsr) $$ [] as %ev %ok Hev
  · iframe #
  cases ok
  case true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply (wp_Submit rp γ i tcp ev) $$ [Hrp Hev] as Hrp
    · iframe
    wp_apply (hRun rp γ i tcp) $$ [Hrp] as Hrp
    · iframe
    wp_for_post
    iframe
  wp_auto
  wp_apply (hRun rp γ i tcp) $$ [Hrp] as Hrp
  · iframe
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

theorem Server.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_waitConf : waitConf.spec (GF := GF) (hG := hG))
    (wp_runReplica : runReplica.spec (GF := GF) (hG := hG)) :
    Server.spec (GF := GF) (hG := hG) := by
  intro γ i v hi
  wp_start as ⟨#Hd, Hsh, Hfr⟩
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  iunfold srvShare at Hsh
  icases Hsh with ⟨#Hprotos, #Hcps, #HsysI, #HregI, Hrep⟩
  ihave #Hd' := Hd
  iunfold vr_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  have hsl : i < VsrWire.Cfg.cfgD.servers.length := hi
  wp_auto
  wp_apply (wp_WellFormed v VsrWire.Cfg.cfgD) $$ []
  · iframe #
  rw [decide_eq_true hwf]
  wp_auto
  rw [decide_eq_false (show ¬ uint.Z v.Servers'.len ≤ uint.Z (W64 (i : Int)) by word)]
  wp_auto
  have hb : 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) < sint.Z v.Servers'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  obtain ⟨sa, hsa⟩ : ∃ sa, VsrWire.Cfg.cfgD.servers[i]? = some sa := ⟨_, List.getElem?_eq_getElem hsl⟩
  icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) sa.val v.Servers' DFrac.discard
    (VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (i : Int))).toNat = i by word, List.getElem?_map, hsa]; rfl)
    $$ Hs with ⟨#Hsa, -⟩
  icases (ServerAddrs.ServerAddrs_access_load_Conf (GF := GF) _ sa.val DFrac.discard).access_strict $$ Hsa with ⟨Hf, -⟩
  wp_auto
  have hcfa : sa.conf ∈ VsrWire.Cfg.cfgD.cfgAddrs := by
    unfold vr_dist.Deployment.cfgAddrs
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? hsa))
  have hns' : v.Servers'.len = W64 (VsrWire.Cfg.cfgD.ns : Int) := by
    rw [show VsrWire.Cfg.cfgD.ns = VsrWire.Cfg.cfgD.servers.length from rfl]; word
  rw [hns']
  wp_apply (wp_waitConf γ sa.conf hcfa) $$ [] as %cf HP
  · iframe #
  iunfold confOk at HP
  icases HP with ⟨%n, %h, %r, %Hcf, #Hsize⟩
  obtain ⟨rfl, hconf⟩ := Hcf
  wp_apply (wp_runReplica γ i n h r hconf hi v) $$ [Hrep Hfr] as %hf
  · iframe; iframe #
  exact hf.elim

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
