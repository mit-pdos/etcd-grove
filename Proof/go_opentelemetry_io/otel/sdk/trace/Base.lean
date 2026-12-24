/-
The package fact of `go.opentelemetry.io/otel/sdk/trace` (`True`): its variables are read by etcd's
tracing only, which no configuration of the deployment turns on (real start-up's initializers,
2026-12-24, `notes/real-startup-plan.md`, section 10). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.sdk.trace
public import Perennial.Proof.context.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.time.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_opentelemetry_io.otel.sdk.instrumentation.Base
public import Proof.go_opentelemetry_io.otel.sdk.internal.attrnorm.Base
public import Proof.go_opentelemetry_io.otel.sdk.resource.Base
public import Proof.go_opentelemetry_io.otel.sdk.trace.internal.env.Base
public import Proof.go_opentelemetry_io.otel.sdk.trace.internal.observ.Base
public import Proof.os.PkgInit
public import Proof.runtime.trace.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace go_opentelemetry_io.otel.sdk.trace

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.sdk.trace :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.sdk.trace :=
  build_get_is_pkg_init_wf

end init

end go_opentelemetry_io.otel.sdk.trace
end Perennial
