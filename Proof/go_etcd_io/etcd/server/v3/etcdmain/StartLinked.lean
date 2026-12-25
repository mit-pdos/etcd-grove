/-
**`startEtcdOrProxyV2` linked** (p2-su-main, 2026-12-24; Lean-first, no Rocq counterpart): the functions between `parse` and `startEtcd`, and the body
around them, at the linked results of what they call, for a deployment's logging. The hypotheses left are

* the functions translated by name only: `os.IsNotExist`, `zap.ReplaceGlobals`, `grpclog.NewLoggerV2`, and `strings.LastIndexByte`
  (`url.URL.Hostname` and `Port`; Perennial's);
* `parse`'s six (`ParseLinked.lean`);
* `etcdmain.storeTracing.law`, and the pieces not proved here, `etcdmain.startEtcd.law` and `etcdmain.afterStart.law`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.ParseLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.identifyDataDirOrDie
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__GetLogger
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__SetupGlobalLoggers
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__UpdateDefaultClusterFromName
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__defaultPeerHost
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__defaultClientHost
public import Proof.google_golang_org.grpc.grpclog.SetLoggerV2
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_uber_org.zap.Strings
public import Proof.go_uber_org.zap.Error
public import Proof.net.url.URL__Hostname
public import Proof.net.url.URL__Port
public import Proof.net.url.splitHostPort
public import Proof.net.url.validOptionalPort

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- `SetupGlobalLoggers`, but for the two functions translated by name only. -/
theorem embed.Config.SetupGlobalLoggers.wp_linked (wp_ReplaceGlobals : zap.ReplaceGlobals.spec (GF := GF) (hG := hG))
    (wp_NewLoggerV2 : grpclog.NewLoggerV2.spec (GF := GF) (hG := hG)) :
    embed.Config.SetupGlobalLoggers.spec (GF := GF) (hG := hG) :=
  embed.Config.SetupGlobalLoggers.wp_proof embed.Config.GetLogger.wp_proof wp_ReplaceGlobals wp_NewLoggerV2 grpclog.SetLoggerV2.wp_proof

/-- `UpdateDefaultClusterFromName`, but for `strings.LastIndexByte`. -/
theorem embed.Config.UpdateDefaultClusterFromName.wp_linked (wp_LastIndexByte : strings.LastIndexByte.spec (GF := GF) (hG := hG)) :
    embed.Config.UpdateDefaultClusterFromName.spec (GF := GF) (hG := hG) :=
  have hSplit := _root_.Perennial.net.url.splitHostPort.wp_proof wp_LastIndexByte _root_.Perennial.net.url.validOptionalPort.wp_proof
    _root_.Perennial.strings.wp_HasPrefix _root_.Perennial.strings.wp_HasSuffix
  embed.Config.UpdateDefaultClusterFromName.wp_proof (_root_.Perennial.net.url.URL.Hostname.wp_proof hSplit)
    (_root_.Perennial.net.url.URL.Port.wp_proof hSplit) (embed.Config.defaultPeerHost.wp_proof http.URLStringAny_ok)
    (embed.Config.defaultClientHost.wp_proof http.URLStringAny_ok) embed_config.embed.Config.wp_InitialClusterFromName

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- `identifyDataDirOrDie`, but for `os.IsNotExist`. -/
theorem etcdmain.identifyDataDirOrDie.wp_linked (wp_IsNotExist : os.IsNotExist.spec (GF := GF) (hG := hG)) :
    etcdmain.identifyDataDirOrDie.spec (GF := GF) (hG := hG) :=
  etcdmain.identifyDataDirOrDie.wp_proof
    walfs.fileutil.wp_ReadDirErrno walfs.fileutil.wp_ReadDirAbsentErr
    wp_IsNotExist flags.zap.Logger.wp_Fatal flags.zap.Logger.wp_Warn flags.zap.wp_String zap.Error.wp_proof

/-- **`startEtcdOrProxyV2`**, for a deployment's logging (see the file header). -/
theorem etcdmain.startEtcdOrProxyV2.wp_linked [HasExt reflectExt] (F : IProp GF) (Q : Loc → Loc → Loc → GoInterface → IProp GF)
    (lvl : GoString) (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir)
    (wp_storeTracing : etcdmain.storeTracing.law (GF := GF) (hG := hG))
    (wp_startEtcd : ∀ r0 : embed.CfgRefs, etcdmain.startEtcd.law (GF := GF) (hG := hG) F Q
      (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) (sets.map (·.name)) R qc D)
    (wp_afterStart : etcdmain.afterStart.law (GF := GF) (hG := hG) Q)
    (wp_IsNotExist : os.IsNotExist.spec (GF := GF) (hG := hG))
    (wp_ReplaceGlobals : zap.ReplaceGlobals.spec (GF := GF) (hG := hG))
    (wp_NewLoggerV2 : grpclog.NewLoggerV2.spec (GF := GF) (hG := hG))
    (wp_LastIndexByte : strings.LastIndexByte.spec (GF := GF) (hG := hG))
    (wp_ToUpper : strings.ToUpper.specAscii (GF := GF) (hG := hG))
    (wp_ReplaceAll : strings.ReplaceAll.specByte (GF := GF) (hG := hG))
    (wp_ParseDuration : time.ParseDuration.spec (GF := GF) (hG := hG))
    (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (hlaw : featuregate.sprintfEnabled.law (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    etcdmain.startEtcdOrProxyV2.spec (GF := GF) (hG := hG) embed.defaultLogging F lvl sets R qc D :=
  etcdmain.startEtcdOrProxyV2.wp_proof embed.defaultLogging F Q lvl sets R qc D wp_storeTracing wp_startEtcd wp_afterStart
    etcdmain.newConfig.wp_linked
    (etcdmain.config.parse.wp_linked wp_ToUpper wp_ReplaceAll wp_ParseDuration wp_ParseIP hlaw wp_Compact)
    embed.Config.GetLogger.wp_proof (embed.Config.SetupGlobalLoggers.wp_linked wp_ReplaceGlobals wp_NewLoggerV2)
    (embed.Config.UpdateDefaultClusterFromName.wp_linked wp_LastIndexByte) (etcdmain.identifyDataDirOrDie.wp_linked wp_IsNotExist)
    (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write) zap.Strings.wp_proof flags.zap.wp_String
    zap.Error.wp_proof

end linked

end EtcdGrove
end Perennial
