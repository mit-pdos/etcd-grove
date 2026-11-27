/-
The trust boundary: `context.AfterFunc` for a `*cancelCtx` (`Spec/context/AfterFunc.lean`: Perennial
has no spec of it; a proof over Perennial's translation of `context.go` would give `*afterFuncCtx`
(its `cancel` method, over the embedded `cancelCtx`'s and `sync.Once.Do`) the `childCancelSpec` that
`propagateCancel` takes (`wp_propagateCancel_any`), a Perennial change: `notes/perennial-changes.md`).
-/
module

public import Spec.context.AfterFunc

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
variable [package_sem : context.Assumptions]

axiom context.AfterFunc.wp_proof : context.AfterFunc.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
