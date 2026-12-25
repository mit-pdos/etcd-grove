/-
**`newConfig` and `parse` over linked results** (real start-up, 2026-12-24; Lean-first, no Rocq counterpart): the proofs of
`etcdmain`'s configuration composed with the linked results of `flag`, `pkg/v3/flags`, `featuregate` and `embed`, so that
each theorem's hypotheses are exactly the specs that have no proof yet: functions Perennial does not translate at this
pin (`strings.ToUpper`, `strings.ReplaceAll`, `time.ParseDuration`, `slices.Compact`) or this repository does not (`net.ParseIP`), and a log line Perennial's `reflect` model is stuck on
(`featuregate.sprintfEnabled.law`). `parse` is for a deployment's logging (`embed.defaultLogging`).
-/
module

public import Proof.fmt.SprintfStrs
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.newConfig
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.config__parse
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.config__configFromCmdLine
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.config__validate
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.config__parseWarningUnaryRequestDuration
public import Proof.go_etcd_io.etcd.server.v3.embed.Link
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__Validate
public import Proof.go_etcd_io.etcd.server.v3.embed.checkBindURLs
public import Proof.go_etcd_io.etcd.server.v3.embed.NewZapLoggerBuilder
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__setupLogging
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapLevel
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.mergePaths
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger
public import Proof.slices.Contains
public import Proof.slices.Index
public import Proof.go_etcd_io.etcd.pkg.v3.flags.FlagToEnv
public import Proof.go_etcd_io.etcd.pkg.v3.flags.setFlagFromEnv
public import Proof.go_etcd_io.etcd.pkg.v3.flags.SetFlagsFromEnv
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__Set
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__SetFromMap
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetAlphaGates
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetBetaGates
public import Proof.flag.durationValue__Set
public import Proof.fmt.ErrorfErrs
public import Proof.go_uber_org.zap.Logger__Info
public import Proof.go_uber_org.zap.Config__Build
public import Proof.go_uber_org.zap.NewNop
public import Proof.os.GetenvLinked
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.slices.Link
public import Perennial.Proof.sync.atomic.Link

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

theorem etcdmain.newConfig.wp_linked [HasExt reflectExt] : etcdmain.newConfig.spec (GF := GF) (hG := hG) :=
  etcdmain.newConfig.wp_proof embed_config.embed.wp_NewConfig embed_config.embed.Config.wp_AddFlags flag.wp_NewFlagSet
    flag.FlagSet.wp_StringVar flag.FlagSet.wp_BoolVar flag.FlagSet.wp_Var flags.wp_NewSelectiveStringValue
    flags.SelectiveStringValue.wp_Valids flags.SelectiveStringValue.wp_String flags.IgnoredFlag.wp_String
    flags.IgnoredFlag.wp_IsBoolFlag fmt.SprintfStrs.wp_proof

/-- `--feature-gates`' `Set`, but for the log line Perennial's `fmt` does not cover. -/
theorem featuregate.featureGate.Set.wp_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hlaw : featuregate.sprintfEnabled.law (GF := GF) (hG := hG)) :
    featuregate.featureGate.Set.spec (GF := GF) (hG := hG) :=
  featuregate.featureGate.Set.wp_proof _root_.Perennial.strings.wp_Split _root_.Perennial.strings.wp_SplitN
    _root_.Perennial.strings.wp_TrimSpace _root_.Perennial.strconv.wp_ParseBool _root_.Perennial.strconv.NumError.wp_Error
    fmt.ErrorfErrs.wp_proof
    (featuregate.featureGate.SetFromMap.wp_proof embed_config.maps.wp_Copy featuregate.setUnsetAlphaGates.wp_proof
      featuregate.setUnsetBetaGates.wp_proof fmt.ErrorfErrs.wp_proof _root_.Perennial.fmt.wp_Sprintf flags.zap.Logger.wp_Warn
      (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write) hlaw)

/-- `setupLogging` of a deployment's logging, but for `slices.Compact`. -/
theorem embed.Config.setupLogging.wp_linked (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    embed.Config.setupLogging.spec (GF := GF) (hG := hG) embed.defaultLogging :=
  embed.Config.setupLogging.wp_proof
    (logutil.MergeOutputPaths.wp_proof (logutil.mergePaths.wp_proof (slices.Contains.wp_proof slices.Index.wp_proof)
      _root_.Perennial.slices.wp_Clone _root_.Perennial.slices.wp_Sort _root_.Perennial.cmp.wp_Less wp_Compact))
    logutil.ConvertToZapLevel.wp_proof (logutil.ConvertToZapFormat.wp_proof fmt.ErrorfErrs.wp_proof) _root_.Perennial.sync.atomic.Int32.wp_Store
    (zap.Config.Build.wp_proof zap.NewNop.wp_proof) embed.NewZapLoggerBuilder.wp_proof

/-- `Validate` of a deployment's logging, not yet set up or set up already, but for `net.ParseIP` and `slices.Compact`. -/
theorem embed.Config.Validate.wp_linked (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    embed.Config.Validate.spec (GF := GF) (hG := hG) embed.defaultLogging :=
  embed.Config.Validate.wp_proof embed.defaultLogging (embed.Config.setupLogging.wp_linked wp_Compact)
    (embed.checkBindURLs.wp_proof _root_.Perennial.net.SplitHostPort.wp_linked wp_ParseIP) embed_config.embed.wp_checkHostURLs
    embed_config.featuregate.featureGate.wp_Enabled clientpkg.tlsutil.wp_GetTLSVersion flags.zap.Logger.wp_Warn flags.zap.wp_String

/-- `parse`, for a deployment's logging. -/
theorem etcdmain.config.parse.wp_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (wp_ToUpper : strings.ToUpper.specAscii (GF := GF) (hG := hG))
    (wp_ReplaceAll : strings.ReplaceAll.specByte (GF := GF) (hG := hG))
    (wp_ParseDuration : time.ParseDuration.spec (GF := GF) (hG := hG))
    (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (hlaw : featuregate.sprintfEnabled.law (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    etcdmain.config.parse.spec (GF := GF) (hG := hG) embed.defaultLogging :=
  have wp_FlagToEnv := flags.FlagToEnv.wp_proof wp_ReplaceAll wp_ToUpper
  have wp_Validate := embed.Config.Validate.wp_linked wp_ParseIP wp_Compact
  etcdmain.config.parse.wp_proof embed.defaultLogging flag.FlagSet.wp_Parse flag.FlagSet.wp_Args flag.boolValue.wp_Set flag.stringValue.wp_Set
    flag.uintValue.wp_Set flag.uint64Value.wp_Set (flag.durationValue.Set.wp_proof wp_ParseDuration) flags.UniqueURLs.wp_Set
    flags.SelectiveStringValue.wp_Set (featuregate.featureGate.Set.wp_linked hlaw) wp_FlagToEnv os.Getenv.wp_linked
    (etcdmain.config.configFromCmdLine.wp_proof embed.defaultLogging
      (logutil.CreateDefaultZapLogger.wp_proof (zap.Config.Build.wp_proof zap.NewNop.wp_proof) _root_.Perennial.sync.atomic.Int32.wp_Store) os.Getenv.wp_linked
      (flags.SetFlagsFromEnv.wp_proof flag.FlagSet.wp_Visit flag.FlagSet.wp_VisitAll wp_FlagToEnv
        (flags.setFlagFromEnv.wp_proof wp_FlagToEnv os.Getenv.wp_linked) flags.wp_verifyEnv)
      flags.wp_UniqueURLsFromFlag flags.wp_UniqueURLsMapFromFlag flags.wp_UniqueStringsFromFlag
      flags.wp_UniqueStringsMapFromFlag flags.wp_StringsFromFlag flags.wp_Uint32FromFlag flags.SelectiveStringValue.wp_String
      flags.wp_IsSet flag.FlagSet.wp_Visit
      (etcdmain.config.validate.wp_proof embed.defaultLogging flags.SelectiveStringValue.wp_String wp_Validate))
    etcdmain.config.parseWarningUnaryRequestDuration.wp_proof

end linked

end EtcdGrove
end Perennial
