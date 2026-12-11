/-
`(*types.URLs).Sort()` (`urls.go:71-73`: `sort.Sort(us)`; m1-adv, 2026-12-11: translated with its body,
`advertiseMatchesCluster`'s `urls.Sort()`, `server/config/config.go:263`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.types
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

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

/-- **`p.Sort()` of a `URLs` of at most one URL** (`*p` read at any fraction, its elements at any fraction, a
read-only configuration's entry included): it stores nothing. Go: `sort.Sort(us)` asks `us.Len()` and returns at
`n <= 1` (`sort.go:48-55`, go1.27.3). (At most one: on a longer list already in order `sort.Sort` also stores
nothing, by pdqsort's code on sorted input, which no spec here states; every member here has one peer URL.) -/
abbrev types.URLs.Sort.spec : Prop :=
  ∀ (p : Loc) (dp : DFrac) (sl : GoSlice) (dq : DFrac) (us : List _root_.Perennial.net.url.URL),
  us.length ≤ 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ p ↦{dp} sl ∗ sl ↦*{dq} us }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.types.URLs.ty @!! go!"Sort")) (Val #()))
  {{ RET #(); p ↦{dp} sl ∗ sl ↦*{dq} us }}

end spec

end EtcdGrove
end Perennial
