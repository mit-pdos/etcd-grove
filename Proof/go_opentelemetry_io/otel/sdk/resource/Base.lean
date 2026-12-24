/-
The package fact of `go.opentelemetry.io/otel/sdk/resource` (`True`): its variables are read by etcd's
tracing only, which no configuration of the deployment turns on (real start-up's initializers,
2026-12-24, `notes/real-startup-plan.md`, section 10). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.sdk.resource
public import Perennial.Proof.context.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.runtime.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Proof.github_com.google.uuid.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_opentelemetry_io.otel.sdk.Base
public import Proof.go_opentelemetry_io.otel.sdk.internal.attrnorm.Base
public import Proof.go_opentelemetry_io.otel.sdk.internal.x.Base
public import Proof.golang_org.x.sys.unix.PkgInit
public import Proof.net.url.PkgInit
public import Proof.os.PkgInit
public import Proof.os.user.Base
public import Proof.path.filepath.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace go_opentelemetry_io.otel.sdk.resource

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.sdk.resource :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.sdk.resource :=
  build_get_is_pkg_init_wf

end init

end go_opentelemetry_io.otel.sdk.resource
end Perennial
