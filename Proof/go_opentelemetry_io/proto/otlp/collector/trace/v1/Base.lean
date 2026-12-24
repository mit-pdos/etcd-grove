/-
`go.opentelemetry.io/proto/otlp/collector/trace/v1` (names only but its initializer, `Code/go_opentelemetry_io/proto/otlp/collector/trace/v1.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.go_opentelemetry_io.proto.otlp.collector.trace.v1
public import Proof.go_opentelemetry_io.proto.otlp.trace.v1.Base
public import Proof.google_golang_org.protobuf.PkgInit
public import Perennial.Proof.errors.Base
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Base
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace go_opentelemetry_io.proto.otlp.collector.trace.v1

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.proto.otlp.collector.trace.v1 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.proto.otlp.collector.trace.v1 :=
  build_get_is_pkg_init_wf

end init

end go_opentelemetry_io.proto.otlp.collector.trace.v1
end Perennial
