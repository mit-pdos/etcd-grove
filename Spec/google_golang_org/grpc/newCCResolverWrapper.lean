/-
`newCCResolverWrapper(cc)` (the grpc model's `model_clientconn.go:71`): a new resolver wrapper of the
connection `cc`, open, with no address yet. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`newCCResolverWrapper(cc)`**: a new wrapper of `cc` (`ccrOk`, at any addresses `addrs`: it has
recorded none) whose resolver is not built yet (`resolver` `nil`, owned). -/
abbrev grpc.newCCResolverWrapper.spec : Prop :=
  ∀ (cc : Loc) (addrs : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.newCCResolverWrapper)) (Val #cc))
  {{ (ccr : Loc), RET #ccr; ⌜ccr ≠ null⌝ ∗ ccrOk ccr cc addrs ∗
      structFieldRef google_golang_org.grpc.ccResolverWrapper go!"resolver" ccr ↦ GoInterface.nil }}

end spec

end EtcdGrove
end Perennial
