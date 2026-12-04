/-
`leasehttp.NewHandler(l, waitch)` (`server/lease/leasehttp/http.go:49`). Lean-first; #85 (2026-12-04).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease.leasehttp

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `NewHandler(l, waitch)` of the lessor at `lp` (as its `Lessor` interface value, `lessorIface lp`,
with its invariant and reader pool) and a `waitch` keeping `waitchOk`, with at most `2^30 - 1` live
threads: a `*leaseHandler` `h`, as an `http.Handler`, keeping `leaseHandlerOk`. -/
abbrev leasehttp.NewHandler.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (wc : GoFunc),
  {{ lease.lessorInv (GF := GF) lp γl ∗ lease.lessorRdPool γl ∗ leasehttp.waitchOk wc ∗
      ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.leasehttp.NewHandler))
      (Val #(lease.lessorIface lp))) (Val #wc))
  {{ (h : Loc), RET #(interface.mkOk (go.GoType.PointerType leaseHandler.ty) #h : GoInterface);
      leasehttp.leaseHandlerOk h γl }}

end spec

end EtcdGrove
end Perennial
