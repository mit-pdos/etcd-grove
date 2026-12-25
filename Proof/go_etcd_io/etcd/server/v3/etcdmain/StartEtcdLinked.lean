/-
**`startEtcd` and `startEtcdOrProxyV2` linked** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart). The hypotheses left:

* pieces of `embed.StartEtcd` not proved: `configurePeerListeners.law` (P3), `configureClientListeners.law` (P4), `Etcd.Close.lawEarly` (P5),
  `print.spec` (P2), `Etcd.servePeers.law` (P8), `Etcd.serveClients.law` (P9 to P11);
* the member: `memberStart.law` (its storage), `hStart` (`EtcdServer.Start`), `hEr` and `hW` (what `Er` and `W` say);
* `EtcdServer.StopNotify.law` and `osutil.RegisterInterruptHandler.law` (P14);
* functions translated by name only: `time.ParseDuration`, `net.ParseIP`, `slices.Compact`;
* for `startEtcdOrProxyV2`, those of `StartLinked.lean` but `startEtcd.law`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.startEtcd
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartValidateLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.StartEtcd
public import Proof.go_etcd_io.etcd.server.v3.embed.StartDeferLaw
public import Proof.go_etcd_io.etcd.server.v3.embed.StartServerLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.serveCtx__close
public import Proof.go_etcd_io.etcd.server.v3.embed.Etcd__serveMetrics
public import Proof.go_etcd_io.etcd.server.v3.embed.parseCompactionRetention
public import Proof.go_etcd_io.etcd.server.v3.embed.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Proof.strconv.FormatUint
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.SocketOpts__Empty

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **`embed.StartEtcd`** (see the file header). -/
theorem embed.StartEtcd.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF)
    (Lp Lc : GoInterface → IProp GF) (Er : GoInterface → IProp GF) (G U V W : Loc → IProp GF)
    (hEr : ∀ err, Er err ⊢ ⌜err ≠ GoInterface.nil⌝)
    (hW : ∀ srv, W srv ⊢ W srv ∗ ∃ id : w64, srvMemberIDAddr srv ↦□ id)
    (hStart : ∀ srv : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ G srv ∗ threadTok }}
        (App (Val (srv @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Start")) (Val #()))
      {{ RET #(); U srv }})
    (wp_peerListeners : embed.configurePeerListeners.law (GF := GF) (hG := hG) Ap Lp)
    (wp_clientListeners : embed.configureClientListeners.law (GF := GF) (hG := hG) Ac Lc)
    (wp_CloseEarly : embed.Etcd.Close.lawEarly (GF := GF) (hG := hG) Lp)
    (wp_servePeers : embed.Etcd.servePeers.law (GF := GF) (hG := hG) Lp U V)
    (wp_serveClients : embed.Etcd.serveClients.law (GF := GF) (hG := hG) Lc V W)
    (wp_print : embed.print.spec (GF := GF) (hG := hG))
    (wp_ParseDuration : time.ParseDuration.spec (GF := GF) (hG := hG)) :
    embed.StartEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W :=
  embed.StartEtcd.wp_proof Ap Ac Lp Lc Er G U V W hEr hW hStart wp_peerListeners wp_clientListeners
    (embed.startDefer.lawFail_holds Lp Lc (embed.serveCtx.close.wp_proof _root_.Perennial.sync.Once.wp_Do) wp_CloseEarly)
    wp_servePeers wp_serveClients wp_print embed.startServer.law_linked embed.startDefer.lawOk_holds embed.Etcd.serveMetrics.wp_proof
    embed_config.embed.wp_isMemberInitialized embed_config.embed.wp_parseBackendFreelistType
    (embed.parseCompactionRetention.wp_proof _root_.Perennial.strconv.wp_Atoi wp_ParseDuration)
    embed_config.embed.Config.wp_PeerURLsMapAndToken embed_config.embed.Config.wp_InferLocalAddr embed_config.embed.Config.wp_IsNewCluster
    embed_config.embed.Config.wp_ElectionTicks embed_config.embed.Config.wp_getListenPeerURLs embed_config.embed.Config.wp_getListenClientURLs
    embed_config.embed.Config.wp_getAdvertisePeerURLs embed_config.embed.Config.wp_getAdvertiseClientURLs embed_config.embed.Config.wp_getMetricsURLs
    EtcdServer.MemberID.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof) transport.SocketOpts.Empty.wp_proof
    (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write) zap.Strings.wp_proof flags.zap.wp_String

variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **`startEtcd`** (see the file header), over any proof of `embed.StartEtcd`. -/
theorem etcdmain.startEtcd.wp_linked (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF)
    (Er : GoInterface → IProp GF) (G W : Loc → IProp GF)
    (hW : ∀ srv, W srv ⊢ W srv ∗ etcdmain.serverRuns srv)
    (wp_StartEtcd : embed.StartEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W)
    (wp_Register : osutil.RegisterInterruptHandler.law (GF := GF) (hG := hG))
    (wp_StopNotify : EtcdServer.StopNotify.law (GF := GF) (hG := hG))
    (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    etcdmain.startEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W :=
  etcdmain.startEtcd.wp_proof Ap Ac Er G W hW wp_StartEtcd (etcdmain.ownStart_Validate_linked wp_ParseIP wp_Compact) wp_Register wp_StopNotify
    EtcdServer.ReadyNotify.wp_proof embed_config.embed.Etcd.wp_Err

/-- What `startEtcd` needs at a command line's settings: the rights to listen on its peer URLs `ps` and its client URL `u`, and the member's `Fm`. -/
abbrev etcdmain.startNeeds (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF) (Fm : IProp GF)
    (ps : List _root_.Perennial.net.url.URL) (u : _root_.Perennial.net.url.URL) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil ∗
    Ap ps ∗ Ac u ∗ Fm)

/-- **`startEtcd`, as `startEtcdOrProxyV2` calls it**, at the settings `sets`: `etcdmain.startEtcdOrProxyV2.wp_linked`'s hypothesis `wp_startEtcd`, and
the `Q` of its hypothesis `wp_afterStart`. The configuration's references `r0` are `NewConfig`'s, so the conditions are for any. -/
theorem etcdmain.startEtcd.wp_atArgs (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF)
    (Er : GoInterface → IProp GF) (G W : Loc → IProp GF) (wp_startEtcd : etcdmain.startEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W)
    (Fm : IProp GF) (lvl : GoString) (sets : List etcdmain.MainArg) (d : etcdmain.StartPick) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir)
    (ps : List _root_.Perennial.net.url.URL) (u : _root_.Perennial.net.url.URL)
    (hmore : ∀ r0 : embed.CfgRefs, etcdmain.startMore (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) d ∧
      (etcdmain.startURLs (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets)).listenPeer = ps ∧
      netutil.peerURLOf (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).vals.listenClient = u)
    (Hb : threadBound GF ≤ 2 ^ 30 - 1)
    (hmem : ∀ r0 : embed.CfgRefs,
      etcdmain.memberStart.law (GF := GF) (hG := hG) Fm (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) d R qc D Er G) :
    ∀ r0 : embed.CfgRefs, etcdmain.startEtcd.law (GF := GF) (hG := hG) (etcdmain.startNeeds Ap Ac Fm ps u)
      (fun ec stopped errc err => iprop(∃ r0 : embed.CfgRefs,
        etcdmain.startRet (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) d Er W ec stopped errc err))
      (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) (sets.map (·.name)) R qc D := by
  intro r0 g σ0 ec r c
  obtain ⟨hm, h1, h2⟩ := hmore r0
  iintro %Φ ⟨Hs, HF⟩ HΦ
  unfold etcdmain.startNeeds
  iapply wp_startEtcd Fm _ d (sets.map (·.name)) R qc D hm Hb (hmem r0) g σ0 ec r c $$ [Hs HF]
  · rw [h1, h2]
    iframe Hs HF
  inext
  iintro %stopped %errc %err HQ
  iapply HΦ
  iexists r0
  iexact HQ

end linked

end EtcdGrove
end Perennial
