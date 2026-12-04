/-
`ccr.close()` (the grpc model's `model_clientconn.go`, ccResolverWrapper.close; called under
`cc.idleMu` by `enterIdleMode` and `ClientConn.Close`): nothing on a `nil` wrapper; else, under `ccr.mu`,
the wrapper marked closed and its waiters woken (the notification channel closed and replaced), then
its resolver closed, if built, and the field cleared. Lean-first (#81 group C).
-/
module

public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`ccr.close()`** of the wrapper `cc.idleMu`'s invariant holds (`connIdleInv`'s arms): `nil`, or a
wrapper of the connection (`ccrOk`) with its `resolver` field, not built (`nil`) or a built resolver
(`grpcResolverBuilt`), each with the builder's state `S`: returns `S`, the field cleared. -/
abbrev grpc.ccResolverWrapper.close.spec : Prop :=
  ∀ (ccr conn : Loc) (addrs : List GoString) (S : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      ((⌜ccr = null⌝ ∗ S) ∨
        (⌜ccr ≠ null⌝ ∗ ccrOk ccr conn addrs ∗ ∃ r : GoInterface,
          structFieldRef google_golang_org.grpc.ccResolverWrapper go!"resolver" ccr ↦ r ∗
          ((⌜r = GoInterface.nil⌝ ∗ S) ∨ grpcResolverBuilt r S))) }}
    (App (Val (ccr @!! go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty @!!
      go!"close")) (Val #()))
  {{ RET #(); S ∗ (⌜ccr = null⌝ ∨
      structFieldRef google_golang_org.grpc.ccResolverWrapper go!"resolver" ccr ↦ GoInterface.nil) }}

end spec

end EtcdGrove
end Perennial
