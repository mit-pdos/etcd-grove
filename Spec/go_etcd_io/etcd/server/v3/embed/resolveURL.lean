/-
`embed.resolveURL(u)` (`server/embed/etcd.go:748`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/resolveURL.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`embed.resolveURL(u)`**: the address, whether it is secure, and the network: a unix socket's is host and path, any
other's the host over TCP. -/
abbrev embed.resolveURL.spec : Prop :=
  ∀ (u : _root_.Perennial.net.url.URL),
  {{ (True : IProp GF) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.resolveURL)) (Val #u))
  {{ RET (PairV (PairV #(if u.Scheme' = go!"unix" ∨ u.Scheme' = go!"unixs" then u.Host' ++ u.Path' else u.Host')
        #(decide (u.Scheme' = go!"https" ∨ u.Scheme' = go!"unixs")))
        #(if u.Scheme' = go!"unix" ∨ u.Scheme' = go!"unixs" then go!"unix" else go!"tcp")); True }}

end spec

end EtcdGrove
end Perennial
