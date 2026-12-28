/-
**What `etcdmain.startEtcd` needs and gives** (`server/etcdmain/etcd.go:179`; p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart): the vocabulary
that takes `embed.StartEtcd`'s spec to the shape `startEtcd.law` that `startEtcdOrProxyV2` calls it by.

* `StartPick`: what the flags' texts mean: the initial cluster's entries, the TLS versions, the compaction's retention.
* `startMore s d`: what the flags' state `s` must meet beyond `stateOk` and `startOk`. **`metrics` is a restriction of this proof** (plan, P12: with an
  address for metrics `serveMetrics` runs, which is not verified); the others say that a flag is left at its default, or name what its text means.
* `startIn s r d`: `embed.StartEtcd`'s data for them.
* `startRet`: `startEtcd`'s postcondition, which `afterStart` starts from.
* The rule `memberStart.law`, of the member's storage, which is not proved here.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartValidate
public import Proof.go_etcd_io.etcd.server.v3.embed.StartReady
public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyRecv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Base
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd)

namespace etcdmain

/-- See the file header. -/
structure StartPick where
  es : List (GoString × GoString)
  vn : w16
  vx : w16
  ret : w64

/-- The initial cluster that `startEtcd` gets: the flag's, or the member alone if only its name was set (`UpdateDefaultClusterFromName`). -/
def clusterText [GooseExts] [GoGlobalContext] (s : MainSt) : GoString :=
  (embed.defaultedCluster s.cfg go!"default=http://localhost:2380" (embed.urlsSt s.vals.advertisePeer).urls).InitialCluster'

/-- See the file header. -/
structure startMore [GooseExts] [GoGlobalContext] (s : MainSt) (d : StartPick) : Prop where
  /-- no `--listen-metrics-urls` -/
  metrics : s.vals.listenMetrics = go!""
  httpUrls : s.vals.listenClientHttp = go!""
  minVersion : tlsutil.versionOf s.cfg.TlsMinVersion' = some d.vn
  maxVersion : tlsutil.versionOf s.cfg.TlsMaxVersion' = some d.vx
  noAutoTLS : s.cfg.ClientAutoTLS' = false ∧ s.cfg.PeerAutoTLS' = false
  noPeerTLS : s.cfg.PeerTLSInfo'.CertFile' = go!"" ∧ s.cfg.PeerTLSInfo'.KeyFile' = go!""
  /-- what `serveClients` needs: no certificate for clients, no gateway, no option, the defaults for keepalive -/
  clients : embed.clientsCfgOk s.cfg
  noSocketOpts : s.cfg.SocketOpts'.ReusePort' = false ∧ s.cfg.SocketOpts'.ReuseAddress' = false
  noHandlers : s.cfg.UserHandlers' = map.nil ∧ s.cfg.ServiceRegister' = zeroValDef
  noPprof : s.cfg.EnablePprof' = false
  basicMetrics : s.cfg.Metrics' ≠ go!"extensive"
  noTracing : s.cfg.EnableDistributedTracing' = false
  walDir : s.cfg.WalDir' ≠ go!""
  cluster : clusterText s = types.clusterStr d.es
  entries : ∀ e ∈ d.es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2
  clusterLen : (types.clusterStr d.es).length < 2 ^ 63
  clusterFits : embed.clusterFits d.es
  hasRetention : s.cfg.AutoCompactionRetention' ≠ go!""
  retention : (∃ n : Int, internal.strconv.parseInt s.cfg.AutoCompactionRetention' 10 0 = .ok n ∧ 0 ≤ sint.Z (W64 n) ∧
      (s.cfg.AutoCompactionMode' = go!"revision" ∧ d.ret = W64 n ∨
        s.cfg.AutoCompactionMode' = go!"periodic" ∧ d.ret = W64 n * W64 3600000000000)) ∨
    0 ≤ sint.Z d.ret ∧ s.cfg.AutoCompactionRetention' = time.durationText (sint.nat d.ret)
  tick : s.cfg.TickMs' ≠ W64 0
  dirLen : s.cfg.Dir'.length < 2 ^ 60
  gateLen : (go!",".intercalate (featuregate.gateLines s.gates)).length < 2 ^ 61
  noLocalAddr : featuregate.gateValue serverGateKnown s.gates go!"SetMemberLocalAddr" = false

/-- The URL lists of the state `s`. -/
def startURLs [GooseExts] [GoGlobalContext] (s : MainSt) : embed.CfgURLs :=
  { listenPeer := (embed.urlsSt s.vals.listenPeer).urls, listenClient := (embed.urlsSt s.vals.listenClient).urls
    listenMetrics := (embed.urlsSt s.vals.listenMetrics).urls, advertisePeer := (embed.urlsSt s.vals.advertisePeer).urls
    advertiseClient := (embed.urlsSt s.vals.advertiseClient).urls }

/-- They are plain (`stateOk.bindAll`, `startOk.plain`). -/
theorem startURLs_plain [GooseExts] [GoGlobalContext] {s : MainSt} {ws : List GoString} {r0 : embed.CfgRefs} (hs : stateOk r0 s ws)
    (hso : startOk s) : (startURLs s).plain where
  listenPeer u hu := (hs.bindAll u (by simp only [List.mem_append]; exact .inl (.inl (.inl hu)))).1
  listenClient u hu := (hs.bindAll u (by simp only [List.mem_append]; exact .inl (.inl (.inr hu)))).1
  listenMetrics u hu := (hs.bindAll u (by simp only [List.mem_append]; exact .inr hu)).1
  advertisePeer u hu := hso.plain u (List.mem_append_left _ hu)
  advertiseClient u hu := hso.plain u (List.mem_append_right _ hu)

/-- See the file header. -/
abbrev startIn [GooseExts] [GoGlobalContext] (s : MainSt) (gate : Loc) (d : StartPick) : embed.StartIn :=
  { us := startURLs s, u := netutil.peerURLOf s.vals.listenClient, es := d.es, g := gate, K := serverGateKnown, E := s.gates
    vn := d.vn, vx := d.vx, ret := d.ret }

/-- `SetMemberLocalAddr` is one of the server's features. -/
theorem serverGate_localAddr [GooseExts] : (serverGateKnown !! go!"SetMemberLocalAddr").isSome := by
  simp (config := { decide := true }) [serverFeatureSpecs, featuregate.defaultKnown, GMap.lookup_insert_eq_iff, GMap.lookup_union]

/-- **`embed.StartEtcd`'s conditions hold** of the configuration it gets. -/
theorem startMore.cfgOk [GooseExts] [GoGlobalContext] {s : MainSt} {ws : List GoString} {r0 : embed.CfgRefs} {r : embed.ParsedRefs} {d : StartPick}
    {c : Config} (h : startMore s d) (hso : startOk s) (hs : stateOk r0 s ws) (hkr : keepsRefs r0 r) (hc : startCfg s r c)
    (hm : r.listenMetrics.len = W64 0) (hh : r.listenClientHttp.len = W64 0) (hep : r.endpoints.len = W64 0) (hcs : r.cipherSuites.len = W64 0) :
    embed.startCfgOk (startIn s r.gate d) c := by
  have hall := hs.bindAll
  have hlc : (embed.urlsSt s.vals.listenClient).urls = [netutil.peerURLOf s.vals.listenClient] := by
    unfold embed.urlsSt; rw [ite_eq_right hso.listenClient]
  have hlp : (embed.urlsSt s.vals.listenPeer).urls = [netutil.peerURLOf s.vals.listenPeer] := by
    unfold embed.urlsSt; rw [ite_eq_right hso.listenPeer]
  obtain ⟨c0, h0, rfl⟩ := hc
  unfold embed.sameButLogging at h0
  have hcl : (embed.defaultedCluster c0 go!"default=http://localhost:2380" (embed.urlsSt s.vals.advertisePeer).urls).InitialCluster' = clusterText s := by
    rw [h0]; rfl
  refine
    { noMetrics := ?_, oneClient := hlc, bindClient := ?_, bindPeers := ?_, fewPeers := ?_, minVersion := ?_, maxVersion := ?_,
      client := { noCiphers := ?_, noAutoTLS := ?_, noSocketOpts := ?_, noHttpOnly := ?_, noHandlers := ?_, noDebug := ?_ }, clients := ?_,
      noAutoTLS := ?_, noPeerTLS := ?_, metrics := ?_, noTracing := ?_, walDir := ?_, noDiscovery := ?_, cluster := hcl.trans h.cluster, entries := h.entries
      clusterLen := h.clusterLen, clusterFits := h.clusterFits, hasRetention := ?_, retention := ?_, tick := ?_, dirLen := ?_, gate := ?_
      gateLen := h.gateLen, noLocalAddr := ⟨serverGate_localAddr, h.noLocalAddr⟩ }
  · rw [h0]; exact hm
  · exact hall _ (by simp only [List.mem_append]; exact .inl (.inl (.inr (by rw [hlc]; exact List.mem_singleton.2 rfl))))
  · intro u hu; exact hall u (by simp only [List.mem_append]; exact .inl (.inl (.inl hu)))
  · change (embed.urlsSt s.vals.listenPeer).urls.length < _
    rw [hlp]; simp
  · rw [h0]; exact h.minVersion
  · rw [h0]; exact h.maxVersion
  · rw [h0]; exact hcs
  · rw [h0]; exact h.noAutoTLS.1
  · rw [h0]; exact h.noSocketOpts
  · rw [h0]; exact hh
  · rw [h0]; exact h.noHandlers
  · rw [h0]; exact ⟨h.noPprof, hso.level⟩
  · rw [h0]; exact ⟨h.clients.1, h.clients.2, h.clients.3, h.clients.4⟩
  · rw [h0]; exact h.noAutoTLS.2
  · rw [h0]; exact h.noPeerTLS
  · rw [h0]; exact h.basicMetrics
  · rw [h0]; exact h.noTracing
  · rw [h0]; exact h.walDir
  · rw [h0]; exact ⟨hep, hs.noDNS.1⟩
  · rw [h0]; exact h.hasRetention
  · rw [h0]; exact h.retention
  · rw [h0]; exact h.tick
  · rw [h0]; exact h.dirLen
  · rw [h0]; change s.cfg.ServerFeatureGate' = _
    rw [hs.gate.1, ← hkr.2.2.2.2]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **What `startEtcd` returns**, `ec` the configuration's address: the configuration, whose fields the messages about an error read; and the running
server, `stopped` closed once it stops, `errc` with its errors; or an error of a listener or of `NewServer`. -/
def startRet (s : MainSt) (d : StartPick) (Er : GoInterface → IProp GF) (W : Loc → IProp GF) (ec stopped errc : Loc) (err : GoInterface) : IProp GF :=
  iprop(∃ (r : embed.ParsedRefs) (c : Config), ⌜startCfg s r c⌝ ∗ ec ↦ c ∗ embed.isCfgRefs c (startURLs s) ∗ zapLoggerOk c.logger' ∗
    ((⌜err = GoInterface.nil⌝ ∗ srvDoneChan stopped ∗ ∃ (e srv : Loc) (γ : embed.EtcdNames), embed.isErrc errc γ ∗
        embed.etcdRunning e (embed.startedCfg (startIn s r.gate d) c) (startURLs s) γ srv ∗ embed.ownHandlers e γ ∗ W srv) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ (errReadable err ∨ Er err))))

/-- **The parts of a started server that `startEtcd` reads**: its ready and done channels, and its member's ID. -/
def serverRuns (srv : Loc) : IProp GF :=
  iprop(srvReadyRecv srv ∗ (∃ ch : Loc, structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer go!"done" srv ↦□ ch ∗
    srvDoneChan ch) ∗ ∃ id : w64, srvMemberIDAddr srv ↦□ id)

instance serverRuns_persistent (srv : Loc) : Persistent (serverRuns (GF := GF) (hG := hG) srv) := by
  unfold serverRuns; infer_instance

end defs

end etcdmain

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **`s.StopNotify()`**, `return s.done`. -/
abbrev EtcdServer.StopNotify.law : Prop :=
  ∀ (srv ch : Loc),
  {{ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer go!"done" srv ↦□ ch : IProp GF) }}
    (App (Val (srv @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"StopNotify")) (Val #()))
  {{ RET #ch; True }}

/-- **The member's storage gives `embed.StartEtcd` its two contracts**, from its data directory, the package state and what the deployment has (`Fm`):
for the deployment's member, `newServer.lawE` (`examples/etcd/dist/crash/robust/EmbedStartServerLaw.lean`), `Fm` with the way back from the data
directory to the member's crash invariant. The ten later credits are from `startEtcd`'s first steps; the member's boot spends them. The law
consumes the package state (`ownInitLb`): the program's start is over (`startOver`), which `configurePeerListeners` needs. -/
abbrev etcdmain.memberStart.law (Fm : IProp GF) (s : etcdmain.MainSt) (d : etcdmain.StartPick) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir)
    (Er : GoInterface → IProp GF) (G : Loc → IProp GF) : Prop :=
  ∀ (g : GoString → IProp GF) (σ0 : GMap GoString Bool) (r0 : embed.CfgRefs) (ws : List GoString) (r : embed.ParsedRefs) (c : Config),
    etcdmain.stateOk r0 s ws → etcdmain.keepsRefs r0 r → etcdmain.startCfg s r c →
    zapLoggerOk c.logger' ∗ embed.isCfgRefs c (etcdmain.startURLs s) ∗ isFeatureGate c.ServerFeatureGate' ∗
      featuregate.isGate r.gate serverGateKnown s.gates ∗ etcdmain.gateLaw r.gate ∗ D.own R c.Dir' qc ∗ ownInitLb g σ0 ∗ £ 10 ∗ Fm ⊢
      |={⊤}=> startOver ∗ embed.serverAsk (etcdmain.startIn s r.gate d) c Er G

end laws

end EtcdGrove
end Perennial
