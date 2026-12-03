/-
`(*attributes.Attributes).Value(key)` (grpc's `attributes/attributes.go:75`, translated with its body
since #81 group C, C-F4, 2026-12-03): of a `nil` attribute set, `nil`. `networktype.Get` calls it on
the address the model's `ClientConn.dialAddr` dials, and the addresses grpc's dial admits carry no
attributes (`grpcAddrIn`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.attributes.Init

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

/-- **`a.Value(key)` of a `nil` attribute set** is `nil` (the loop over the chain does not run). Only
this case is specified: on a chain it compares `key` with each entry's with `==`, which panics on an
uncomparable dynamic type. -/
abbrev attributes.Attributes.Value.spec : Prop :=
  ∀ (a : Loc) (key : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.attributes ∗ ⌜a = null⌝ }}
    (App (Val (a @!! go.GoType.PointerType google_golang_org.grpc.attributes.Attributes.ty @!!
      go!"Value")) (Val #key))
  {{ (v : GoInterface), RET #v; ⌜v = interface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
