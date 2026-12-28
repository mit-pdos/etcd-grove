/-
`(*embed.Config).GetDNSClusterNames()` (`server/embed/config.go:1109`): the initial cluster's entries from the DNS SRV records
of `etcd-server-ssl` and `etcd-server` (discovery through DNS, `--discovery-srv`; 2026-12-28). Proved in
`Proof/go_etcd_io/etcd/server/v3/embed/Config__GetDNSClusterNames.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Defs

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
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.GetDNSClusterNames()`**: a list of entries, each `name=scheme://host:port` of some SRV record (`srv.clusterEntry`),
and an error. Which records the entries come from, and how many there are, is not said: DNS answered whatever it answered,
and a record whose target did not resolve is left out without an error (`issues/etcd-dns-discovery-unresolved-member-dropped.md`).
The error is any value: the caller's test is the list's length (the function's comment, and `PeerURLsMapAndToken`). -/
abbrev embed.Config.GetDNSClusterNames.spec : Prop :=
  ∀ (p : Loc) (dq dqu : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (us : List _root_.Perennial.net.url.URL)
    (P : Qp → IProp GF),
  (∀ u ∈ us, http.urlRootPlain u) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ p ↦{dq} c ∗ c.AdvertisePeerUrls' ↦*{dqu} us ∗
      _root_.Perennial.sync.ownRWMutex c.loggerMu' P ∗ zapLoggerOk c.logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"GetDNSClusterNames")) (Val #()))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); p ↦{dq} c ∗ c.AdvertisePeerUrls' ↦*{dqu} us ∗
      _root_.Perennial.sync.ownRWMutex c.loggerMu' P ∗ ∃ ss : List GoString, sl ↦* ss ∗
      ⌜∀ s ∈ ss, srv.clusterEntry go!"https" c.Name' s ∨ srv.clusterEntry go!"http" c.Name' s⌝ }}

end spec

end EtcdGrove
end Perennial
