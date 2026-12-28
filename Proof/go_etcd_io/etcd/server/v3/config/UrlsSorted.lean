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
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The URLs `us` in `URL.String()` order** (I-B: the boot configuration's shape; `config.go:263`,
`types/urls.go:56,72-77`): each before every later one, by Go's string order of the plain rendering `http://host`
(`URL.String()` of a plain URL, `http.URLStringPlain_spec`); the premise under which `urls.Sort()` writes nothing. -/
def config.urlsSorted [GooseExts] (us : List _root_.Perennial.net.url.URL) : Prop :=
  us.Pairwise (fun a b => go.GoStringLe (go!"http://" ++ a.Host') (go!"http://" ++ b.Host'))

/-- A list of at most one URL is sorted (every deployment's entries). -/
theorem config.urlsSorted_of_length_le_one [GooseExts] (us : List _root_.Perennial.net.url.URL)
    (h : us.length ≤ 1) : config.urlsSorted us := by
  unfold config.urlsSorted
  match us, h with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _

/-- **This member advertises exactly its entry of the initial cluster, as one plain `http://host:port` URL**
(I-B: the boot configuration's shape; m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real
code"). `advertiseMatchesCluster` (`config.go:249-298`) compares the advertised peer URLs `peer` with the configuration's
own entry `entry` through `netutil.URLStringsEqual`, which on lists that differ (or that do not parse) resolves their
hosts by DNS (`resolveTCPAddrs`, untranslated); on equal lists of plain `http://host:port` URLs it parses and compares
them only (`netutil.URLStringsEqual.spec`; `normalizeHost` of a canonical dotted-IPv4 `host:port`,
`netutil.ipv4HostPort`, is the host: ledger 2026-12-12 "adv: `netutil.normalizeHost`'s axiom narrowed"). At
most one URL: `urls.Sort()` then stores nothing into the read-only slice, and `sort.Strings` of the strings changes
nothing. The deployments meet it: each member's peer URL is `[http://Peer]` and its entry in the cluster the same
(`examples/etcd/dist/server`: `inCluster`, checked by `MainLogger`, with the names distinct, `WellFormed`), and each
address is a canonical dotted-IPv4 `host:port` (dist's members check `scw.AddrOk`, `Net.addrOk`; etcdstart's
`addrFits`). -/
def config.advOk [GooseExts] (peer entry : List _root_.Perennial.net.url.URL) : Prop :=
  peer = entry ∧ peer.length ≤ 1 ∧ ∀ u ∈ peer, http.urlRootPlain u ∧ netutil.ipv4HostPort u.Host'

/-- One plain URL, advertised and configured. -/
theorem config.advOk_single [GooseExts] (u : _root_.Perennial.net.url.URL) (hp : http.urlRootPlain u)
    (hh : netutil.ipv4HostPort u.Host') : config.advOk [u] [u] :=
  ⟨rfl, by simp, fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact ⟨hp, hh⟩⟩

theorem config.urlsSorted_of_advOk [GooseExts] (peer entry : List _root_.Perennial.net.url.URL)
    (h : config.advOk peer entry) : config.urlsSorted entry := by
  obtain ⟨rfl, hl, -⟩ := h
  exact config.urlsSorted_of_length_le_one _ hl

end EtcdGrove
end Perennial
