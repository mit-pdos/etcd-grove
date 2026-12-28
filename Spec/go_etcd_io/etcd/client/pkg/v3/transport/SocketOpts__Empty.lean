/-
`(*transport.SocketOpts).Empty()` (`client/pkg/transport/sockopt.go`). (p2-su-start, 2026-12-24) Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.transport
public import Perennial.Golang.Theory

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]

/-- **`sopts.Empty()`**: neither option is on. -/
abbrev transport.SocketOpts.Empty.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (so : transport.SocketOpts),
  {{ (p ↦{dq} so : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType transport.SocketOpts.ty @!! go!"Empty")) (Val #()))
  {{ RET #(!so.ReuseAddress' && !so.ReusePort'); p ↦{dq} so }}

end spec

end EtcdGrove
end Perennial
