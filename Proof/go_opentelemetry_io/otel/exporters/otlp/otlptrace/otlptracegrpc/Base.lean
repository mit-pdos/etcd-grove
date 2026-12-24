/-
The package fact of `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc` (`True`): its variables are read by etcd's
tracing only, which no configuration of the deployment turns on (real start-up's initializers,
2026-12-24, `notes/real-startup-plan.md`, section 10). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc
public import Perennial.Proof.context.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.Base
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.Base
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.counter.Base
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.observ.Base
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.otlpconfig.Base
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.retry.Base
public import Proof.go_opentelemetry_io.proto.otlp.collector.trace.v1.Base
public import Proof.go_opentelemetry_io.proto.otlp.trace.v1.Base
public import Proof.google_golang_org.genproto.googleapis.rpc.errdetails.Base
public import Proof.google_golang_org.protobuf.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc :=
  build_get_is_pkg_init_wf

end init

end go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc
end Perennial
