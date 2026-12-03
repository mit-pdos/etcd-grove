/-
`chainStreamClientInterceptors(cc)` (the grpc model's `clientconn.go:357-376`): chains the connection's
stream interceptors, then `defaultStreamInterceptor`, into `dopts.streamInt`. Lean-first (no Rocq
counterpart).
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

/-- **`chainStreamClientInterceptors(cc)`** with no chained interceptors (`dopts.chainStreamInts` nil, as
no dial option descriptor sets them): `dopts.streamInt` becomes the chain of the one it held, `si`
(`streamChainIs … (some si)`: `defaultStreamInterceptor` if `si` is `nil`, else the chaining closure over
a read-only `[si, defaultStreamInterceptor]`). -/
abbrev grpc.chainStreamClientInterceptors.spec : Prop :=
  ∀ (cc : Loc) (d : google_golang_org.grpc.dialOptions),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      ⌜d.chainStreamInts' = slice.nil⌝ }}
    (App (Val (@! google_golang_org.grpc.chainStreamClientInterceptors)) (Val #cc))
  {{ (v : GoFunc), RET #();
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ { d with streamInt' := v } ∗
      streamChainIs v (some d.streamInt') }}

end spec

end EtcdGrove
end Perennial
