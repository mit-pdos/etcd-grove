/-
`networktype.Get(address)` (grpc's `internal/transport/networktype/networktype.go:40`, translated with
its body since #81 group C, C-F4, 2026-12-03): of an address with no attributes, `("", false)`. The
model's `ClientConn.dialAddr` calls it on the address it dials, and the addresses grpc's dial admits
carry no attributes (`grpcAddrIn`), so it dials over `"tcp"`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.internal.transport.networktype.Init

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

/-- **`networktype.Get(a)` of an address with no attributes**: no network type, `("", false)`. Only
this case is specified (with attributes it is the attribute chain's lookup, and a value under the
key that is not a string panics). -/
abbrev networktype.Get.spec : Prop :=
  ∀ (a : google_golang_org.grpc.resolver.Address),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.transport.networktype ∗
      ⌜a.Attributes' = null⌝ }}
    (App (Val (@! google_golang_org.grpc.internal.transport.networktype.Get)) (Val #a))
  {{ RET (PairV #(go!"") #false); True }}

end spec

end EtcdGrove
end Perennial
