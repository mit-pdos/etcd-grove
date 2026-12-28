/-
`types.parse(s)` (`client/pkg/types/urlsmap.go:88`), of an initial cluster's text (`types.clusterStr`,
`Proof/go_etcd_io/etcd/client/pkg/v3/types/ClusterStr.lean`): each name's URL strings. (real start-up, 2026-12-24)
Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/types/parse.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr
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

/-- **`types.parse`** of the text of the entries `es`, each without a `,` and with no `=` in its name (a text of fewer than `2^63` bytes, as every Go string): a new map
from the entries' names, each to a new slice of its URL strings, in the entries' order. -/
abbrev types.parse.spec : Prop :=
  ∀ (es : List (GoString × GoString)), (∀ e ∈ es, types.entryOk e) → (types.clusterStr es).length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.types.parse)) (Val #(types.clusterStr es)))
  {{ (mp : Loc) (M : GMap GoString GoSlice), RET #mp;
      mp ↦$ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦* types.urlsAt es n) ∗
      ⌜∀ n, (M.lookup n).isSome ↔ n ∈ es.map (·.1)⌝ }}

end spec

end EtcdGrove
end Perennial
