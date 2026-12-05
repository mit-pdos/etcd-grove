/-
`leasehttp.ClientDo.spec`, assumed: a trust-boundary contract of Go's `net/http` client (T1 (A) of
`notes/ttlhttp-plan.md`; its statement file's docstring says why it holds). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `Client.Do` of `leasehttp`'s client (trust boundary; review `notes/axiom-review/leasehttp-clientdo.md`). -/
axiom leasehttp.ClientDo.wp_proof : leasehttp.ClientDo.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
