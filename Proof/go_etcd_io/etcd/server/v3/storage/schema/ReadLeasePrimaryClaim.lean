/-
The trust boundary: `schema.ReadLeasePrimaryClaim` (names only: the fork's claim record, which the schema's
translation does not yet carry with bodies; lease timing S5 stage B, #90, 2026-12-06). Why the contract is
faithful: see the spec's header (`RLock`, one `UnsafeRange` of the meta bucket, `RUnlock`, and a decode of a
16-byte value only).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadLeasePrimaryClaim

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- Names only: a trust-boundary contract (see the file header). -/
axiom schema.ReadLeasePrimaryClaim.wp_proof : schema.ReadLeasePrimaryClaim.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
