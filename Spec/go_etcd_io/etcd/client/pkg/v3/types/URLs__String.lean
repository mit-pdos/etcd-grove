/-
`types.URLs.String()` (`client/pkg/types/urls.go:68`): the URLs' strings, joined by `,`. (real start-up,
2026-12-24) Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/types/URLs__String.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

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

/-- **`us.String()`** of plain URLs (`http.urlRootPlain`: scheme `http`, a host, nothing else), read-only: each
one's `http://host`, joined by `,`. The result is shorter than `2^61` bytes (`strings.Join`'s bound, which its
capacity computation needs). -/
abbrev types.URLs.String.spec : Prop :=
  ∀ (sl : GoSlice) (us : List _root_.Perennial.net.url.URL),
  (∀ u ∈ us, http.urlRootPlain u) →
  ((go!"," : GoString).intercalate (us.map (fun u => go!"http://" ++ u.Host'))).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ sl ↦*□ us }}
    (App (Val (sl @!! go_etcd_io.etcd.client.pkg.v3.types.URLs.ty @!! go!"String")) (Val #()))
  {{ RET #((go!"," : GoString).intercalate (us.map (fun u => go!"http://" ++ u.Host'))); True }}

end spec

end EtcdGrove
end Perennial
