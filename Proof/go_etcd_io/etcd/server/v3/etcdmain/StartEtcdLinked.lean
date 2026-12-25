/-
**`startEtcd` and `startEtcdOrProxyV2` linked** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

**WARNING: with today's trusted model of `FDLimit`, `embed.StartEtcd.wp_linked` says nothing.** Its hypothesis `wp_FDLimit`
(`runtime.FDLimit.lawBound`: a returned limit is below `2 ^ 31`) is false: `FDLimit.impl` (`TrustedCode/go_etcd_io/etcd/pkg/v3/runtime.lean`) may return
any 64-bit number with a nil error. So the hypothesis cannot be proved, and nobody can use the theorem, until the model is bounded (Linux bounds the real
limit: `notes/real-startup-plan.md`, "StartEtcd's open laws"). An axiom that states the bound beside the present model would be inconsistent. The same
holds of `embed.configureClientListeners.wp_linked`, and of every theorem built on either.

The hypotheses left:

* pieces of `embed.StartEtcd` not proved: `configurePeerListeners.law` (P3), `Etcd.Close.lawEarly` (P5),
  `Etcd.servePeers.law` (P8), `Etcd.serveClients.law` (P9 to P11);
* `configureClientListeners` is proved (P4) over `Config.ClientSelfCert.law` (translated by name only) and `runtime.FDLimit.lawBound` (a limit on file
  descriptors below `2 ^ 31`: a fact of the kernel that the trusted model of `FDLimit` does not say);
* `print` is proved (P2) over `runtime.GOMAXPROCS.law`, `runtime.NumCPU.law` (translated by name only) and `version.GitSHA.law` (the package's
  initialization fact does not name `GitSHA`);
* the member: `memberStart.law` (its storage), `hStart` (`EtcdServer.Start`), `hEr` and `hW` (what `Er` and `W` say). For a member of the
  deployment these are proved: `Stage1.memberStart_linked`, `Stage1.serverStart_linked` (`examples/etcd/dist/crash/m1/MemberStartLinked.lean`),
  `embed.errReadable_ne_nil` and `etcdmain.serving_memberID`/`serving_runs` (`crash/robust/MemberStart.lean`), over one Go law,
  `transport.NewTimeoutTransport.specReadable`, and the facts of `Robust.memberFm`;
* `EtcdServer.StopNotify.law` (P14);
* functions translated by name only: `time.ParseDuration`, `net.ParseIP`, `slices.Compact`;
* for `startEtcdOrProxyV2`, those of `StartLinked.lean` but `startEtcd.law`.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.osutil.RegisterInterruptHandler
public import Perennial.Proof.sync.Link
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
public import Proof.go_etcd_io.etcd.server.v3.embed.configureClientListeners
public import Proof.go_etcd_io.etcd.server.v3.embed.newServeCtx
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Link
public import Proof.context.WithCancelBackground
public import Proof.go_uber_org.zap.Uint64
public import Proof.go_uber_org.zap.Int
public import Proof.go_uber_org.zap.Bool
public import Proof.go_uber_org.zap.Int64
public import Proof.go_uber_org.zap.Uint
public import Proof.go_uber_org.zap.Uint32
public import Proof.go_uber_org.zap.Duration
public import Proof.go_etcd_io.etcd.server.v3.embed.print
public import Proof.go_etcd_io.etcd.server.v3.config.ServerConfig__MemberDir
public import Proof.go_etcd_io.etcd.server.v3.storage.datadir.ToMemberDir
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__StringNil
public import Proof.path.filepath.Join
public import Proof.path.filepath.join
public import Proof.path.filepath.Clean
public import Proof.internal.filepathlite.Clean
public import Proof.internal.filepathlite.lazybuf__index
public import Proof.internal.filepathlite.lazybuf__append
public import Proof.internal.filepathlite.lazybuf__string
public import Proof.internal.filepathlite.IsPathSeparator
public import Proof.internal.filepathlite.volumeNameLen
public import Proof.internal.filepathlite.postClean
public import Proof.internal.filepathlite.FromSlash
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

/-- **`configureClientListeners`**, over the two laws that no proof gives. **Vacuous today**: `wp_FDLimit` is false of the trusted model of `FDLimit`
(see the file header). -/
theorem embed.configureClientListeners.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_SelfCert : embed.Config.ClientSelfCert.law (GF := GF) (hG := hG))
    (wp_FDLimit : runtime.FDLimit.lawBound (GF := GF) (hG := hG)) :
    embed.configureClientListeners.spec (GF := GF) (hG := hG) :=
  embed.configureClientListeners.wp_proof wp_SelfCert wp_FDLimit embed_config.embed.wp_updateCipherSuites embed_config.embed.wp_updateMinMaxVersions
    embed_config.embed.wp_resolveURL (embed.newServeCtx.wp_proof context.WithCancelBackground.wp_proof) transport.TLSInfo.wp_Empty
    transport.wp_NewListenerWithOpts transport.wp_WithSocketOpts transport.wp_WithSkipTLSInfoCheck transport.wp_LimitListener
    flags.zap.Logger.wp_Warn flags.zap.Logger.wp_Fatal http.URLStringAny_ok flags.zap.wp_String zap.Uint64.wp_proof zap.Int'.wp_proof

/-- **`print`**, over the three laws that no proof gives. -/
theorem embed.print.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions] [HasExt reflectExt]
    (wp_GOMAXPROCS : runtime.GOMAXPROCS.law (GF := GF) (hG := hG)) (wp_NumCPU : runtime.NumCPU.law (GF := GF) (hG := hG))
    (wp_GitSHA : version.GitSHA.law (GF := GF) (hG := hG)) : embed.print.spec (GF := GF) (hG := hG) :=
  embed.print.wp_proof wp_GOMAXPROCS wp_NumCPU wp_GitSHA _root_.Perennial.runtime.wp_Version _root_.Perennial.time.Duration.wp_String
    _root_.Perennial.sort.wp_Strings _root_.Perennial.strings.wp_Join _root_.Perennial.fmt.wp_Sprintf
    embed_config.embed.Config.wp_getAdvertisePeerURLs embed_config.embed.Config.wp_getListenPeerURLs
    embed_config.embed.Config.wp_getAdvertiseClientURLs embed_config.embed.Config.wp_getListenClientURLs embed_config.embed.Config.wp_getMetricsURLs
    (types.URLsMap.String.wp_proof http.URLStringAny_ok _root_.Perennial.fmt.wp_Sprintf _root_.Perennial.sort.wp_Strings
      _root_.Perennial.strings.wp_Join)
    (types.URLsMap.String.wp_proofNil _root_.Perennial.sort.wp_Strings _root_.Perennial.strings.wp_Join)
    embed_config.featuregate.featureGate.wp_String (config.ServerConfig.MemberDir.wp_proof (datadir.ToMemberDir.wp_proof (filepath.Join.wp_proof
      (filepath.join.wp_proof (filepath.Clean.wp_proof (filepathlite.Clean.wp_proof filepathlite.lazybuf.index.wp_proof
        filepathlite.lazybuf.append.wp_proof filepathlite.lazybuf.string.wp_proof filepathlite.IsPathSeparator.wp_proof
        filepathlite.volumeNameLen.wp_proof filepathlite.postClean.wp_proof filepathlite.FromSlash.wp_proof))))))
    flags.zap.wp_String zap.Strings.wp_proof zap.Bool.wp_proof zap.Int'.wp_proof zap.Int64.wp_proof zap.Uint.wp_proof zap.Uint32.wp_proof
    zap.Uint64.wp_proof zap.Duration.wp_proof (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write)

/-- **`embed.StartEtcd`** (see the file header). **Vacuous today: the hypothesis `wp_FDLimit` is false of the trusted model of `FDLimit`**, whose limit
is any 64-bit number; the theorem says nothing until that model is bounded below `2 ^ 31`. Its client URL is at the address `la`, whose connections have the protocols `P` and `Q`. -/
theorem embed.StartEtcd.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (Ap : List _root_.Perennial.net.url.URL → IProp GF) (la : GoString) (P Q : GoString → Proto GF)
    (Lp : GoInterface → IProp GF) (Er : GoInterface → IProp GF) (G U V W : Loc → IProp GF)
    (hEr : ∀ err, Er err ⊢ ⌜err ≠ GoInterface.nil⌝)
    (hW : ∀ srv, W srv ⊢ W srv ∗ ∃ id : w64, srvMemberIDAddr srv ↦□ id)
    (hStart : ∀ srv : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ G srv ∗ threadTok }}
        (App (Val (srv @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Start")) (Val #()))
      {{ RET #(); U srv }})
    (wp_peerListeners : embed.configurePeerListeners.law (GF := GF) (hG := hG) Ap Lp)
    (wp_SelfCert : embed.Config.ClientSelfCert.law (GF := GF) (hG := hG))
    (wp_FDLimit : runtime.FDLimit.lawBound (GF := GF) (hG := hG))
    (wp_CloseEarly : embed.Etcd.Close.lawEarly (GF := GF) (hG := hG) Lp)
    (wp_servePeers : embed.Etcd.servePeers.law (GF := GF) (hG := hG) Lp U V)
    (wp_serveClients : embed.Etcd.serveClients.law (GF := GF) (hG := hG) (fun l => lisServe l (netAccepted la P Q)) V W)
    (wp_GOMAXPROCS : runtime.GOMAXPROCS.law (GF := GF) (hG := hG)) (wp_NumCPU : runtime.NumCPU.law (GF := GF) (hG := hG))
    (wp_GitSHA : version.GitSHA.law (GF := GF) (hG := hG))
    (wp_ParseDuration : time.ParseDuration.spec (GF := GF) (hG := hG)) :
    embed.StartEtcd.spec (GF := GF) (hG := hG) Ap (fun u => iprop(⌜u.Host' = la⌝ ∗ lisAddrProto la P Q)) Er G W :=
  embed.StartEtcd.wp_proof Ap _ Lp (fun l => lisServe l (netAccepted la P Q)) Er G U V W hEr hW hStart wp_peerListeners
    (embed.configureClientListeners.wp_linked wp_SelfCert wp_FDLimit la P Q)
    (embed.startDefer.lawFail_holds Lp _ (embed.serveCtx.close.wp_proof _root_.Perennial.sync.Once.wp_Do) wp_CloseEarly)
    wp_servePeers wp_serveClients (embed.print.wp_linked wp_GOMAXPROCS wp_NumCPU wp_GitSHA) embed.startServer.law_linked embed.startDefer.lawOk_holds embed.Etcd.serveMetrics.wp_proof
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
    (wp_StopNotify : EtcdServer.StopNotify.law (GF := GF) (hG := hG))
    (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    etcdmain.startEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W :=
  etcdmain.startEtcd.wp_proof Ap Ac Er G W hW wp_StartEtcd (etcdmain.ownStart_Validate_linked wp_ParseIP wp_Compact)
    (osutil.RegisterInterruptHandler.wp_proof _root_.Perennial.sync.Mutex.wp_Lock _root_.Perennial.sync.Mutex.wp_Unlock) wp_StopNotify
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
    [ThreadBoundLe GF (2 ^ 30 - 1)]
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
  iapply wp_startEtcd Fm _ d (sets.map (·.name)) R qc D hm (hmem r0) g σ0 ec r c $$ [Hs HF]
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
