/-
The trust boundary: `schema.UnsafeGetAllLeases` (names-only: it decodes each record with
`google.golang.org/protobuf/proto`'s `Unmarshal`, which no proof here models, iterating bbolt's
writer through `tx.UnsafeForEach`, which no spec here covers; the lease-expiry plan's step 3,
2026-11-04: its spec's docstring says why it is true of Go; `MustUnsafeGetAllLeases` until
etcd#22861, which made the panic an error result).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeGetAllLeases

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

axiom schema.UnsafeGetAllLeases.wp_proof :
  schema.UnsafeGetAllLeases.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
