/-
**`startEtcd` and `startEtcdOrProxyV2` linked** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

The hypotheses left:

* `Etcd.serveClients.law` (P9 to P11): proved for a member of the deployment, over the Go laws of `embed.ServeClientsLaws`
  (`Stage1.serveClients_linked`, `examples/etcd/dist/crash/m1/MemberClientsLinked.lean`);
* `configurePeerListeners` (P3) and `Etcd.servePeers` (P8) are proved, for one peer URL. What `servePeers` needs of the member is a
  hypothesis, `embed.NewPeerHandler.law`: for a member of the deployment, `Stage1.newPeerHandler_linked` (`examples/etcd/dist/crash/m1/MemberPeersLinked.lean`);
* the early `Close` is proved (P5), for a process with `ETCD_VERIFY` unset (`etcdVerifyUnset`, a premise of the two specs);
* `configureClientListeners` is proved (P4), with no hypothesis left. That a limit on file descriptors is
  below `2 ^ 31` (`runtime.FDLimit.lawBound`) is proved from the trusted model of `FDLimit`, which has no run with a larger one: these theorems say
  nothing of such a run, and Linux has none (`TrustedCode/go_etcd_io/etcd/pkg/v3/runtime.lean`);
* `print` is proved (P2) over `runtime.GOMAXPROCS.law`, `runtime.NumCPU.law` (proved in `Proof/runtime/ProcsLinked.lean`, passed by `EtcdMainLinked.lean`);
* the member: `memberStart.law` (its storage), `hStart` (`EtcdServer.Start`), `hEr`, `hW` and `hSt` (what `Er`, `W` and `U` say). For a member of the
  deployment these are proved: `Stage1.memberStart_linked`, `Stage1.serverStart_linked` (`examples/etcd/dist/crash/m1/MemberStartLinked.lean`),
  `embed.errReadable_ne_nil` and `etcdmain.serving_memberID`/`serving_runs` (`crash/robust/MemberStart.lean`), over
  `transport.NewTimeoutTransport.specReadable` (from an axiom: approved, #102 8088818225), and the facts of `Robust.memberFm`;
* `slices.Compact`, which Perennial does not translate;
* for `startEtcdOrProxyV2`, those of `StartLinked.lean` but `startEtcd.law` and `afterStart.law`, which rests on `osutil.HandleInterrupts.law`
  and `etcdmain.notifySystemd.law`; `afterStart.wp_linkedQuiet` proves both, from `os.signal.NotifyQuiet.spec os.signal.quietSigs` (no signal
  is sent, B5) and `etcdmain.notifySocketUnset` (B6).
-/
module

public import Proof.net.http.URLStringPlainLinked
public import Proof.go_etcd_io.etcd.pkg.v3.osutil.RegisterInterruptHandler
public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Exit
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.AfterStart
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.AfterStartLaws
public import Proof.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.notifySystemd
public import Proof.github_com.coreos.go_systemd.v22.daemon.SdNotify
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Assert
public import Proof.os.GetenvLinked
public import Proof.go_uber_org.zap.Logger__Info
public import Proof.strings.Contains
public import Perennial.Proof.sync.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.startEtcd
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartValidateLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.StartEtcd
public import Proof.go_etcd_io.etcd.server.v3.embed.StartDeferLaw
public import Proof.go_etcd_io.etcd.server.v3.embed.StartServerLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.serveCtx__close
public import Proof.go_etcd_io.etcd.server.v3.embed.Etcd__Close
public import Proof.go_etcd_io.etcd.server.v3.embed.Etcd__GetLogger
public import Proof.go_etcd_io.etcd.server.v3.verify.VerifyIfEnabledLinked
public import Proof.go_uber_org.zap.Logger__Sync
public import Proof.context.WithTimeoutBackground
public import Proof.go_etcd_io.etcd.server.v3.embed.Etcd__serveMetrics
public import Proof.go_etcd_io.etcd.server.v3.embed.parseCompactionRetention
public import Proof.go_etcd_io.etcd.server.v3.embed.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StopNotify
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Proof.strconv.FormatUint
public import Proof.go_etcd_io.etcd.server.v3.embed.configureClientListeners
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__ClientSelfCert
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__PeerSelfCert
public import Proof.go_etcd_io.etcd.server.v3.embed.configurePeerListeners
public import Proof.go_etcd_io.etcd.server.v3.embed.Etcd__servePeers
public import Proof.github_com.soheilhy.cmux.Link
public import Perennial.Proof.log.Link
public import Proof.go_etcd_io.etcd.pkg.v3.runtime.FDLimit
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
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs__String
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlice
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

open Iris Iris.BI Iris.ProofMode Net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **A returned limit on file descriptors is below `2 ^ 31`**: `FDLimit`'s trusted model returns no other. -/
theorem runtime.FDLimit.lawBound_holds [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions] :
    runtime.FDLimit.lawBound (GF := GF) (hG := hG) := by
  iintro %Φ #Hp HΦ
  iapply runtime.FDLimit.wp_proofBounded $$ Hp
  inext
  iintro %n %err ⟨%h, #He⟩
  iapply HΦ
  isplitr
  · ipureintro; intro _; exact h.2
  iexact He

/-- **`configureClientListeners`**. -/
theorem embed.configureClientListeners.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    embed.configureClientListeners.spec (GF := GF) (hG := hG) :=
  embed.configureClientListeners.wp_proof embed.Config.ClientSelfCert.wp_proof runtime.FDLimit.lawBound_holds embed_config.embed.wp_updateCipherSuites embed_config.embed.wp_updateMinMaxVersions
    embed_config.embed.wp_resolveURL (embed.newServeCtx.wp_proof context.WithCancelBackground.wp_proof) transport.TLSInfo.wp_Empty
    transport.wp_NewListenerWithOpts transport.wp_WithSocketOpts transport.wp_WithSkipTLSInfoCheck transport.wp_LimitListener
    flags.zap.Logger.wp_Warn flags.zap.Logger.wp_Fatal http.wp_URLStringPlain flags.zap.wp_String zap.Uint64.wp_proof zap.Int'.wp_proof

/-- **`configureClientListeners` keeps what comes with its URL**: `X` goes to the listener, or nowhere if there is none. -/
theorem embed.configureClientListeners.law_frame [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    (Ac : _root_.Perennial.net.url.URL → IProp GF) (Lc : GoInterface → IProp GF) (X : IProp GF)
    (h : embed.configureClientListeners.law (GF := GF) (hG := hG) Ac Lc) :
    embed.configureClientListeners.law (GF := GF) (hG := hG) (fun u => iprop(Ac u ∗ X)) (fun l => iprop(Lc l ∗ X)) := by
  intro p c vn vx u h1 h2 h3 h4
  iintro %Φ ⟨#Hpkg, Hp, #Hlg, #Hu, HA, HX⟩ HΦ
  iapply h p c vn vx u h1 h2 h3 h4 $$ [Hp HA]
  · iframe Hpkg Hp Hlg Hu HA
  inext
  iintro %sctxs %err ⟨Hp, H⟩
  iapply HΦ
  iframe Hp
  icases H with (⟨%he, %sc, Hm, Hsc⟩ | H)
  · ileft
    isplitr
    · ipureintro; exact he
    iexists sc
    iframe Hm
    iunfold embed.ownServeCtx at Hsc
    icases Hsc with ⟨%l, %ch, %γ, %mh, H⟩
    simp only [named]
    icases H with ⟨H1, H2, H3, HL, Hrest⟩
    iunfold embed.ownServeCtx
    iexists l, ch, γ, mh
    simp only [named]
    iframe H1 H2 H3 HL HX Hrest
  · iright
    iexact H

/-- **`configurePeerListeners`** of one peer URL. -/
theorem embed.configurePeerListeners.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    embed.configurePeerListeners.spec (GF := GF) (hG := hG) :=
  embed.configurePeerListeners.wp_proof embed.Config.PeerSelfCert.wp_proof embed_config.embed.wp_updateCipherSuites embed_config.embed.wp_updateMinMaxVersions
    transport.TLSInfo.wp_Empty (fun π => transport.wp_NewListenerWithOpts (π := π)) transport.wp_WithTLSInfo transport.wp_WithSocketOpts
    transport.wp_WithTimeout flags.zap.Logger.wp_Warn embed_config.zap.Logger.wp_Error http.wp_URLStringPlain embed_config.zap.wp_Error flags.zap.wp_String

/-- **`(e *Etcd).servePeers()`**, over the member's peer handler. -/
theorem embed.Etcd.servePeers.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    [ThreadBoundLe GF (2 ^ 30)] (H : http.HttpNet GF) (pa : GoString) (U V : Loc → IProp GF)
    (hU : ∀ srv, U srv ⊢ levelTok 1 ∗ (levelTok 1 -∗ U srv)) (hV : ∀ srv, V srv ⊢ levelTok 1 ∗ (levelTok 1 -∗ V srv))
    (wp_NewPeerHandler : embed.NewPeerHandler.law (GF := GF) (hG := hG) H pa U V) :
    embed.Etcd.servePeers.law (GF := GF) (hG := hG) (embed.peerLis pa (H.proto pa)) U V :=
  embed.Etcd.servePeers.wp_proof H pa U V hU hV wp_NewPeerHandler embed_config.embed.Etcd.wp_startHandler embed.Etcd.GetLogger.wp_proof
    (fun π => cmux_links.cmux.wp_New (π := π)) cmux_links.cmux.wp_Any (fun π => cmux_links.cmux.cMux.wp_Match (π := π))
    (fun π => cmux_links.cmux.cMux.wp_Serve (π := π)) _root_.Perennial.log.wp_New
    (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write) flags.zap.wp_String

/-- **`print`**, over the two laws that no proof gives. -/
theorem embed.print.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions] [HasExt reflectExt]
    (wp_GOMAXPROCS : runtime.GOMAXPROCS.law (GF := GF) (hG := hG)) (wp_NumCPU : runtime.NumCPU.law (GF := GF) (hG := hG)) : embed.print.spec (GF := GF) (hG := hG) :=
  embed.print.wp_proof wp_GOMAXPROCS wp_NumCPU _root_.Perennial.runtime.wp_Version _root_.Perennial.time.Duration.wp_String
    _root_.Perennial.sort.wp_Strings _root_.Perennial.strings.wp_Join _root_.Perennial.fmt.wp_Sprintf
    embed_config.embed.Config.wp_getAdvertisePeerURLs embed_config.embed.Config.wp_getListenPeerURLs
    embed_config.embed.Config.wp_getAdvertiseClientURLs embed_config.embed.Config.wp_getListenClientURLs embed_config.embed.Config.wp_getMetricsURLs
    (types.URLsMap.String.wp_proof http.wp_URLStringPlain _root_.Perennial.fmt.wp_Sprintf _root_.Perennial.sort.wp_Strings
      _root_.Perennial.strings.wp_Join)
    (types.URLsMap.String.wp_proofNil _root_.Perennial.sort.wp_Strings _root_.Perennial.strings.wp_Join)
    embed_config.featuregate.featureGate.wp_String (config.ServerConfig.MemberDir.wp_proof (datadir.ToMemberDir.wp_proof (filepath.Join.wp_proof
      (filepath.join.wp_proof (filepath.Clean.wp_proof (filepathlite.Clean.wp_proof filepathlite.lazybuf.index.wp_proof
        filepathlite.lazybuf.append.wp_proof filepathlite.lazybuf.string.wp_proof filepathlite.IsPathSeparator.wp_proof
        filepathlite.volumeNameLen.wp_proof filepathlite.postClean.wp_proof filepathlite.FromSlash.wp_proof))))))
    flags.zap.wp_String zap.Strings.wp_proof zap.Bool.wp_proof zap.Int'.wp_proof zap.Int64.wp_proof zap.Uint.wp_proof zap.Uint32.wp_proof
    zap.Uint64.wp_proof zap.Duration.wp_proof (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write)

/-- **The early `Close`**, of an `Etcd` that has no server. -/
theorem embed.Etcd.Close.wp_linkedEarly [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (Lp : GoInterface → IProp GF) :
    embed.Etcd.Close.specEarly (GF := GF) (hG := hG) Lp :=
  embed.Etcd.Close.wp_proofEarly Lp embed.Etcd.GetLogger.wp_proofSlot embed_config.embed.Config.wp_getAdvertisePeerURLs
    embed_config.embed.Config.wp_getAdvertiseClientURLs srvverify.MustVerifyIfEnabled.wp_linkedUnset zap.Logger.Sync.wp_proof
    (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write) zap.Strings.wp_proof flags.zap.wp_String
    context.WithTimeoutBackground.wp_proof _root_.Perennial.sync.Once.wp_Do

/-- **`embed.StartEtcd`** (see the file header). Its one peer URL is at the address `pa`, with the HTTP protocol `H.proto pa`; its client URL is at `la`,
whose connections have the protocols `P` and `Q`. `X` is what else its caller gives for serving the clients: `serveClients` gets it with the listener. -/
theorem embed.StartEtcd.wp_linked [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    [ThreadBoundLe GF (2 ^ 30)] (H : http.HttpNet GF) (pa : GoString) (la : GoString) (P Q : GoString → Proto GF) (X : IProp GF)
    (Er : GoInterface → IProp GF) (G U V W : Loc → IProp GF)
    (hEr : ∀ err, Er err ⊢ ⌜err ≠ GoInterface.nil⌝)
    (hW : ∀ srv, W srv ⊢ W srv ∗ ∃ id : w64, srvMemberIDAddr srv ↦□ id)
    -- what the started server shows to `errHandler`: its `stopping` channel (#102 item 6)
    (hSt : ∀ srv, U srv ⊢ U srv ∗ embed.serverStopping srv)
    (hStart : ∀ srv : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ G srv ∗ threadTok }}
        (App (Val (srv @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Start")) (Val #()))
      {{ RET #(); U srv }})
    (hU : ∀ srv, U srv ⊢ levelTok 1 ∗ (levelTok 1 -∗ U srv)) (hV : ∀ srv, V srv ⊢ levelTok 1 ∗ (levelTok 1 -∗ V srv))
    (wp_NewPeerHandler : embed.NewPeerHandler.law (GF := GF) (hG := hG) H pa U V)
    (wp_serveClients : embed.Etcd.serveClients.law (GF := GF) (hG := hG) (fun l => iprop(lisServe l (netAccepted la P Q) ∗ X)) V W)
    (wp_GOMAXPROCS : runtime.GOMAXPROCS.law (GF := GF) (hG := hG)) (wp_NumCPU : runtime.NumCPU.law (GF := GF) (hG := hG)) :
    embed.StartEtcd.spec (GF := GF) (hG := hG) (embed.peerAp pa (H.proto pa)) (fun u => iprop((⌜u.Host' = la⌝ ∗ lisAddrProto la P Q) ∗ X)) Er G W :=
  embed.StartEtcd.wp_proof (embed.peerAp pa (H.proto pa)) _ (embed.peerLis pa (H.proto pa)) (fun l => iprop(lisServe l (netAccepted la P Q) ∗ X)) Er G U V W
    (embed.peerAp_one pa (H.proto pa)) hEr hW hSt hStart (embed.configurePeerListeners.wp_linked pa (H.proto pa))
    (embed.configureClientListeners.law_frame _ _ X (embed.configureClientListeners.wp_linked la P Q))
    (embed.startDefer.lawFail_holds _ _ (embed.serveCtx.close.wp_proof _root_.Perennial.sync.Once.wp_Do) (embed.Etcd.Close.wp_linkedEarly _))
    (embed.Etcd.servePeers.wp_linked H pa U V hU hV wp_NewPeerHandler) wp_serveClients (embed.print.wp_linked wp_GOMAXPROCS wp_NumCPU) embed.startServer.law_linked embed.startDefer.lawOk_holds embed.Etcd.serveMetrics.wp_proof
    embed_config.embed.wp_isMemberInitialized embed_config.embed.wp_parseBackendFreelistType
    (embed.parseCompactionRetention.wp_proof _root_.Perennial.strconv.wp_Atoi (time.ParseDuration.wp_proofText _root_.Perennial.time.wp_ParseDuration))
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
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    etcdmain.startEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W :=
  etcdmain.startEtcd.wp_proof Ap Ac Er G W hW wp_StartEtcd (etcdmain.ownStart_Validate_linked wp_Compact)
    (osutil.RegisterInterruptHandler.wp_proof _root_.Perennial.sync.Mutex.wp_Lock _root_.Perennial.sync.Mutex.wp_Unlock) EtcdServer.StopNotify.wp_proof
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
    [ThreadBoundLe GF (2 ^ 30 - 1)] (hverify : etcdVerifyUnset (hG := hG))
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
  iapply wp_startEtcd Fm _ d (sets.map (·.name)) R qc D hverify hm (hmem r0) g σ0 ec r c $$ [Hs HF]
  · rw [h1, h2]
    iframe Hs HF
  inext
  iintro %stopped %errc %err HQ
  iapply HΦ
  iexists r0
  iexact HQ

/-- **The statements after `startEtcd`**, at a command line's settings: `etcdmain.startEtcdOrProxyV2.wp_linked`'s hypothesis `wp_afterStart`, at the `Q` of
`etcdmain.startEtcd.wp_atArgs` for errors that can be read. The two laws left are `AfterStartDefs.lean`'s. -/
theorem etcdmain.afterStart.wp_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (W : Loc → IProp GF) (lvl : GoString) (sets : List etcdmain.MainArg) (d : etcdmain.StartPick)
    (hstart : ∀ r0 : embed.CfgRefs, etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets))
    (wp_HandleInterrupts : osutil.HandleInterrupts.law (GF := GF) (hG := hG)) (wp_notifySystemd : etcdmain.notifySystemd.law (GF := GF) (hG := hG)) :
    etcdmain.afterStart.law (GF := GF) (hG := hG) (fun ec stopped errc err => iprop(∃ r0 : embed.CfgRefs,
      etcdmain.startRet (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) d (errReadable (hG := hG)) W ec stopped errc err)) :=
  etcdmain.afterStart.law_holds (fun r0 => etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) d W hstart wp_HandleInterrupts wp_notifySystemd
    (types.URLs.String.wp_proof (types.URLs.StringSlice.wp_proofP http.wp_URLStringPlain))
    (osutil.Exit.wp_proof _root_.Perennial.sync.Mutex.wp_Lock flags.os.wp_Exit) flags.os.wp_Exit strings.Contains.wp_proof
    embed_config.embed.Config.wp_InitialClusterFromName flags.zap.Logger.wp_Warn flags.zap.Logger.wp_Fatal flags.zap.wp_String zap.Strings.wp_proof
    zap.Error.wp_proof

/-- **`afterStart.wp_linked` with its two laws proved** (`AfterStartLaws.lean`): `HandleInterrupts` over `signal.Notify` with no signal sent
(`wp_Notify`, B5) and `notifySystemd` over `daemon.SdNotify`'s early return, for a process launched with `NOTIFY_SOCKET` unset (`hns`, B6). -/
theorem etcdmain.afterStart.wp_linkedQuiet [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (W : Loc → IProp GF) (lvl : GoString)
    (sets : List etcdmain.MainArg) (d : etcdmain.StartPick)
    (hstart : ∀ r0 : embed.CfgRefs, etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets))
    (wp_Notify : os.signal.NotifyQuiet.spec (GF := GF) (hG := hG) os.signal.quietSigs)
    (hns : etcdmain.notifySocketUnset (GF := GF) (hG := hG)) :
    etcdmain.afterStart.law (GF := GF) (hG := hG) (fun ec stopped errc err => iprop(∃ r0 : embed.CfgRefs,
      etcdmain.startRet (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) d (errReadable (hG := hG)) W ec stopped errc err)) :=
  etcdmain.afterStart.wp_linked W lvl sets d hstart
    (osutil.HandleInterrupts.law_of_spec (osutil.HandleInterrupts.wp_proof verify.Assert.wp_proof wp_Notify))
    (etcdmain.notifySystemd.law_of_spec hns (etcdmain.notifySystemd.wp_proof (daemon.SdNotify.wp_proof os.Getenv.wp_linked)
      (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write)))

end linked

end EtcdGrove
end Perennial
