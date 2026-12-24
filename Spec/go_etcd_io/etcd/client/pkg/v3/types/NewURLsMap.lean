/-
`types.NewURLsMap(s)` (`client/pkg/types/urlsmap.go:29`), of an initial cluster's text whose URLs are plain
(`http://host:port`): what `embed.Config.PeerURLsMapAndToken` runs on `--initial-cluster`. (real start-up,
2026-12-24) Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/types/NewURLsMap.lean`. Lean-first.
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`types.NewURLsMap`** of the text of the entries `es` (names without `,` and `=`, URLs plain; fewer than `2^63` bytes, as every
Go string): no error, and a
new map from the entries' names, each to a new slice of its URLs: as many as its entries, each the parse of one of
their strings (in some order: `types.NewURLs` sorts them). With distinct names, that is each entry's one URL
(`types.urlsAt_nodup`). -/
abbrev types.NewURLsMap.spec : Prop :=
  ∀ (es : List (GoString × GoString)),
  (∀ e ∈ es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) → (types.clusterStr es).length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap)) (Val #(types.clusterStr es)))
  {{ (mp : Loc) (M : GMap GoString GoSlice), RET (PairV #mp #GoInterface.nil);
      mp ↦$ M ∗
      ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗
        ⌜us.length = (types.urlsAt es n).length ∧ ∀ u ∈ us, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s u⌝) ∗
      ⌜∀ n, (M.lookup n).isSome ↔ n ∈ es.map (·.1)⌝ }}

end spec

end EtcdGrove
end Perennial
