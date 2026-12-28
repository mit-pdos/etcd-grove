/-
The package fact of `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/envconfig` (`True`): its variables are read by etcd's
tracing only, which no configuration of the deployment turns on (real start-up's initializers,
2026-12-24, `notes/real-startup-plan.md`, section 10). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.envconfig
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.unicode.Base
public import Proof.crypto.tls.PkgInit
public import Proof.net.url.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.envconfig

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.envconfig :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.envconfig :=
  build_get_is_pkg_init_wf

end init

end go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.envconfig
end Perennial
