/-
`embed.parseBackendFreelistType(t)` (`server/embed/config.go:1373`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/parseBackendFreelistType.lean`. Lean-first.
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

/-- **`embed.parseBackendFreelistType(t)`**: bbolt's freelist type, `"array"` for `"array"`, else `"hashmap"`. -/
abbrev embed.parseBackendFreelistType.spec : Prop :=
  ∀ (t : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.parseBackendFreelistType)) (Val #t))
  {{ RET #(if t = go!"array" then go!"array" else go!"hashmap"); True }}

end spec

end EtcdGrove
end Perennial
