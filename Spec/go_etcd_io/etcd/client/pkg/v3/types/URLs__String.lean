/-
`types.URLs.String()` (`client/pkg/types/urls.go:68`): the URLs' texts, joined by commas. Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Code.go_etcd_io.etcd.client.pkg.v3.types
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.types
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlice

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

/-- **`us.String()` returns**, for at most one URL. (`strings.Join` of more panics if the text is too long for an `int`.) The URL has only the scheme `http` and a
plain host: `URL.String` reads what a `User` field points to, which nothing here owns. Proved: `types.URLs.String.wp_proof`. -/
abbrev types.URLs.String.law : Prop :=
  ∀ (sl : GoSlice) (us : List _root_.Perennial.net.url.URL), us.length ≤ 1 → (∀ u ∈ us, http.urlRootPlain u) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ sl ↦*□ us }}
    (App (Val (sl @!! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.URLs.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
