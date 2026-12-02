/-
The trust boundary: `proto.MarshalAppendCachedPb.spec` (names-only; registered message types at their wire content,
`InvProto.lean`, and the freshness witness of `PbCacheFresh.lean`). **Interim, retired by #37 S3c** (proved
from the protobuf model's bodies, `PbModelSize`/`PbModelAppend`). DRAFT for review (branch
`pb37-cached`): not linked, not in `etc/tcb-baseline.txt` or any collection.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedPb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Interim trust boundary, retired by #37 S3c (see the file header). -/
axiom proto.MarshalAppendCachedPb.wp_proof : proto.MarshalAppendCachedPb.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
