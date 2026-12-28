/-
`(*loggingT).output(s, nil, buf, depth, file, line, false)` of klog's `logging`, for a warning or an error, with the default
settings its body branches on (premises: `toStderr`, `legacyStderrThresholdBehavior`, no `-log_backtrace_at`): it takes the
buffer and returns. The trust boundary: `klog.loggingT.output.implOk` (`Proof/k8s_io/klog/v2/ImplOk.lean`).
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
abbrev klog.loggingT.output.spec : Prop :=
  ∀ (s : w32) (b : Loc) (bs : List w8) (depth : w64) (file : GoString) (line : w64),
  (s = W32 1 ∨ s = W32 2) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"toStderr" ↦□ true ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"legacyStderrThresholdBehavior" ↦□ true ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"traceLocation" ↦□ (zero_val k8s_io.klog.v2.traceLocation) ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b bs }}
    (App (App (App (App (App (App (App (Val ((globalAddr k8s_io.klog.v2.logging) @!! go.GoType.PointerType k8s_io.klog.v2.loggingT.ty @!! go!"output")) (Val #s)) (Val #(null : Loc))) (Val #b)) (Val #depth)) (Val #file)) (Val #line)) (Val #false))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
