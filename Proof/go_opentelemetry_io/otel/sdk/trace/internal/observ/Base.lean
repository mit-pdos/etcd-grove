/-
The package fact of `go.opentelemetry.io/otel/sdk/trace/internal/observ` (`True`): its variables are read by etcd's
tracing only, which no configuration of the deployment turns on (real start-up's initializers,
2026-12-24, `notes/real-startup-plan.md`, section 10). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.sdk.trace.internal.observ
public import Perennial.Proof.context.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_opentelemetry_io.otel.sdk.Base
public import Proof.go_opentelemetry_io.otel.sdk.internal.x.Base
public import Proof.go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace go_opentelemetry_io.otel.sdk.trace.internal.observ

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.sdk.trace.internal.observ :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.sdk.trace.internal.observ :=
  build_get_is_pkg_init_wf

end init

end go_opentelemetry_io.otel.sdk.trace.internal.observ
end Perennial
