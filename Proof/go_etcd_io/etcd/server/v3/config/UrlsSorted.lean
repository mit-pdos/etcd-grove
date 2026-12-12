/- Lean-first (no Rocq counterpart). **A configured URL list already in `URL.String()` order** (pending-callees,
etcd-grove-d4 M1, 2026-12-11; ledger 2026-12-11 "advertiseMatchesCluster: the in-place sort"). Go:
`(*ServerConfig).advertiseMatchesCluster` (`server/config/config.go:262-263` at the fork pin `8b012706e`) sorts the
configuration's own entry of `InitialPeerURLsMap` in place (`urls.Sort()`, `sort.Sort` over `types.URLs`, whose `Swap`
stores into the elements, `client/pkg/types/urls.go:72-77`). On a list already sorted by `Less`
(`us[i].String() < us[j].String()`) `sort.Sort` stores nothing: insertion sort (at most 12 elements) swaps only when
`Less(data[j], data[j-1])`, and pdqsort's first round on sorted data sees `increasingHint` and returns from
`partialInsertionSort` without a swap. etcd builds every entry with `types.NewURLs`, which sorts it (`urls.go:56`), and
this repository's deployments give each member one URL. So the configuration's slices stay read-only (`↦*□`). -/
module

public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The URLs `us` in `URL.String()` order** (I-B: the boot configuration's shape; `config.go:263`,
`types/urls.go:56,72-77`): each before every later one, by Go's string order of the plain rendering `http://host`
(`URL.String()` of a plain URL, `http.URLStringAny_spec`); the premise under which `urls.Sort()` writes nothing. -/
def config.urlsSorted [GooseExts] (us : List _root_.Perennial.net.url.URL) : Prop :=
  us.Pairwise (fun a b => go.GoStringLe (go!"http://" ++ a.Host') (go!"http://" ++ b.Host'))

/-- A list of at most one URL is sorted (every deployment's entries). -/
theorem config.urlsSorted_of_length_le_one [GooseExts] (us : List _root_.Perennial.net.url.URL)
    (h : us.length ≤ 1) : config.urlsSorted us := by
  unfold config.urlsSorted
  match us, h with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _

end EtcdGrove
end Perennial
