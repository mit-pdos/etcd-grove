/-
`recordMetrics(checkType, name, status)` (`server/etcdserver/api/etcdhttp/health.go`): the check's outcome in the
package's two metric vectors.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.unicode.utf8.Valid

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- It returns: the gauge set, the counter incremented (`etcdhttpInit`). The three strings are label values, which
prometheus requires to be valid UTF-8 (`With` panics otherwise); every caller passes constants. -/
abbrev etcdhttp.recordMetrics.spec : Prop :=
  ∀ (ct name status : GoString), utf8Valid ct → utf8Valid name → utf8Valid status →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.recordMetrics)) (Val #ct)) (Val #name)) (Val #status))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
