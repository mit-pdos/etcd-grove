/-
klog's `init` at `klog.go:426` (goose's `init.0`; klog v2.140.0), which sets the default settings and registers klog's
fifteen flags in its package variable `commandLine`: on the zero `logging` and the zero `commandLine` it returns, with
the settings klog's package fact `klogInit` speaks of as it
states them: `verbosity` and `filterLength` 0, `logger`, `loggerOptions.contextualLogger`, `filter`, `skipHeaders`,
`addDirHeader` and `traceLocation` zero, `toStderr` and `legacyStderrThresholdBehavior` `true`. It is called by klog's `initialize'`, before klog is initialized: so no `isPkgInit` of klog.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

@[expose] public section


noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev klog.init_0.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.sync ∗
      isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗
      isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      globalAddr k8s_io.klog.v2.logging ↦ (zero_val k8s_io.klog.v2.loggingT) ∗
      globalAddr k8s_io.klog.v2.commandLine ↦ (zero_val _root_.Perennial.flag.FlagSet) }}
    (App (Val (@! k8s_io.klog.v2.init.«0»)) (Val #()))
  {{ RET #(); k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"verbosity" ↦ W32 0 ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"filterLength" ↦ W32 0 ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"logger" ↦ null ∗
      structFieldRef k8s_io.klog.v2.loggerOptions go!"contextualLogger"
        (k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"loggerOptions") ↦ false ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"filter" ↦ GoInterface.nil ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"skipHeaders" ↦ false ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"addDirHeader" ↦ false ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"toStderr" ↦ true ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"legacyStderrThresholdBehavior" ↦ true ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"traceLocation" ↦ (zero_val k8s_io.klog.v2.traceLocation) }}

end spec

end EtcdGrove
end Perennial
