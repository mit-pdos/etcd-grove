/-
`(*passthroughBuilder).Build(target, cc, opts)` (grpc's `internal/resolver/passthrough/passthrough.go:32`,
translated with its body since #81 group D, 2026-12-03): the passthrough resolver of the target's endpoint.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.Init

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

open google_golang_org.grpc.internal.resolver.passthrough (passthroughBuilder passthroughResolver)

/-- **`p.Build(pt, ccv, opts)`**, for a resolver wrapper `ccv` that accepts addresses among `addrs`
(`grpcResolverCCOk`), the target's endpoint among them: no error if the endpoint is not empty; then a
built resolver (it reported the endpoint, synchronously) whose `ResolveNow` and `Close` do nothing, so it
gives back any state `S` given (`grpcResolverBuilt`); else (an empty endpoint and no dialer) an error
whose `Error()` returns. -/
abbrev grpc.internal.resolver.passthrough.passthroughBuilder.Build.spec : Prop :=
  ∀ (p : Loc) (pt : google_golang_org.grpc.resolver.Target) (ccv : GoInterface)
    (opts : google_golang_org.grpc.resolver.BuildOptions) (addrs : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.resolver.passthrough ∗
      grpcResolverCCOk ccv addrs ∗ ⌜targetEndpoint pt ∈ addrs⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType passthroughBuilder.ty @!! go!"Build")) (Val #pt))
      (Val #ccv)) (Val #opts))
  {{ (res err : GoInterface), RET (PairV #res #err);
      ⌜targetEndpoint pt ≠ [] → err = GoInterface.nil⌝ ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∀ S : IProp GF, S -∗ grpcResolverBuilt res S) ∨
        (∃ e : GoInterfaceOk, ⌜err = GoInterface.ok e⌝ ∗ fmt.stringMethodSpec e go!"Error")) }}

end spec

end EtcdGrove
end Perennial
