/-
`embed.checkHostURLs(urls)` (`server/embed/config.go:1317`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/checkHostURLs.lean`. Lean-first.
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

/-- **`embed.checkHostURLs(urls)`** of URLs that meet its condition (`embed.hostURLOk`): no error. -/
abbrev embed.checkHostURLs.spec : Prop :=
  ∀ (sl : GoSlice) (dqu : DFrac) (us : List _root_.Perennial.net.url.URL), (∀ u ∈ us, embed.hostURLOk u) →
  {{ (sl ↦*{dqu} us : IProp GF) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.checkHostURLs)) (Val #sl))
  {{ RET #interface.nil; sl ↦*{dqu} us }}

end spec

end EtcdGrove
end Perennial
