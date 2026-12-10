/-
`(*config.ServerConfig).advertiseMatchesCluster()` at a one-URL entry (`config.go:249-298`; #85 A10, 2026-12-10,
coordinator-E #85 7589218584 (c)): `advertiseMatchesCluster.specOne`, the corrected text of the false
`advertiseMatchesCluster.spec` (ledger 2026-11-24: Go's `urls.Sort()` sorts this member's initial-cluster URL slice in
place, which that spec gives read-only). With this member's entry of at most one URL the in-place sort writes nothing
(`sort.Sort` of a slice of length ≤ 1 swaps nothing), so the slice stays as the precondition holds it.
**Not proved: a pending hypothesis** of the server `Link` (names only: `netutil.URLStringsEqual` is untranslated). To be
discharged by translating `normalizeHost`'s IPv4 path (`pkg/netutil/host_normalize.go:24-47`, `net`, `net/netip`)
plus a `TrustedCode` model of `netip`'s `z4`/`z6noz` initializers over `unique.Make` (#85 7589179295, deferred).
Why it holds of Go: it reads the configuration's fields, copies `PeerURLs` to strings, sorts both lists, compares them
with `netutil.URLStringsEqual` (equal after `normalizeHost`, else a DNS resolution under a 30-second context, whose
failures are returned as errors) and formats a difference into an error; it does not panic on these values. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.config
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.net.http.Boundary

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`c.advertiseMatchesCluster()` at a one-URL entry** (see the file header; the premise `(urls cfg.Name').length ≤ 1`
is the only difference from `advertiseMatchesCluster.spec`) (the configuration's URLs read-only, a zap logger): some
error. Go: it sorts the advertised and the configured URLs of this member, compares them with
`netutil.URLStringsEqual` (resolving host names under a 30-second context) and formats the
difference into an error; it writes nothing the caller owns and does not panic on these values. -/
abbrev config.ServerConfig.advertiseMatchesCluster.specOne : Prop :=
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL) (peer : List _root_.Perennial.net.url.URL),
  (urls cfg.Name').length ≤ 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"PeerURLs" p ↦□ cfg.PeerURLs' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Logger" p ↦□ cfg.Logger' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DiscoveryCfg" p ↦□ cfg.DiscoveryCfg' ∗
      cfg.InitialPeerURLsMap' ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ∗ cfg.PeerURLs' ↦*□ peer ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"advertiseMatchesCluster")) (Val #()))
  {{ (err : GoInterface), RET #err; True }}

end spec

end EtcdGrove
end Perennial
