/-
`(*config.ServerConfig).advertiseMatchesCluster()` (`config.go:249-298`; claim #34, stage 2, 2026-11-25: specified,
names only, `netutil` untranslated; m1-adv, 2026-12-11: translated with its body and proved, over
`netutil.URLStringsEqual`'s equal-lists path). Lean-first. The
configuration's fields are read through `p`, read-only (`↦□`), as the other `ServerConfig` specs.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.config
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.config.UrlsSorted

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

/-- **`c.advertiseMatchesCluster()`** (the configuration's URLs read-only, a zap logger), when the configuration's name
is an entry of the initial cluster and the member advertises exactly that entry (`config.advOk`: one plain
`http://host:port` URL): some error (nil, in fact: the lists are equal). Go: it sorts the configured and the advertised
URLs of this member (`urls.Sort()`, in place on the configuration's own slice: stores nothing on one element;
`sort.Strings`), compares them with `netutil.URLStringsEqual` under a 30-second `context.WithTimeout(context.TODO())`
(equal lists of plain URLs: parsed and compared, no DNS) and returns. (m1-adv, 2026-12-11, ledger
"advertiseMatchesCluster: unprovable over the real code") Until 2026-12-11 the premise was the entry plain and sorted
only, which does not exclude `URLStringsEqual`'s resolving path (`resolveTCPAddrs`, DNS lookups, untranslated), and the
function had no proof; before that day without the premise, false (an unsorted entry's swap stores into a read-only
slice). -/
abbrev config.ServerConfig.advertiseMatchesCluster.spec : Prop :=
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL) (peer : List _root_.Perennial.net.url.URL),
  (m.lookup cfg.Name').isSome → config.advOk peer (urls cfg.Name') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"PeerURLs" p ↦□ cfg.PeerURLs' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Logger" p ↦□ cfg.Logger' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DiscoveryCfg" p ↦□ cfg.DiscoveryCfg' ∗
      cfg.InitialPeerURLsMap' ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ∗ cfg.PeerURLs' ↦*□ peer ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"advertiseMatchesCluster")) (Val #()))
  {{ (err : GoInterface), RET #err; True }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`; p2-su-err): at `errNe` it is
`spec`, at `errReadable` its error is one a program can read. -/
abbrev config.ServerConfig.advertiseMatchesCluster.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL) (peer : List _root_.Perennial.net.url.URL),
  (m.lookup cfg.Name').isSome → config.advOk peer (urls cfg.Name') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"PeerURLs" p ↦□ cfg.PeerURLs' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Logger" p ↦□ cfg.Logger' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DiscoveryCfg" p ↦□ cfg.DiscoveryCfg' ∗
      cfg.InitialPeerURLsMap' ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ∗ cfg.PeerURLs' ↦*□ peer ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"advertiseMatchesCluster")) (Val #()))
  {{ (err : GoInterface), RET #err; errOrNil Er err }}

theorem config.ServerConfig.advertiseMatchesCluster.specErr_errNe
    (h : config.ServerConfig.advertiseMatchesCluster.spec (GF := GF) (hG := hG)) :
    config.ServerConfig.advertiseMatchesCluster.specErr errNe (GF := GF) (hG := hG) := by
  intro p cfg m urls peer h1 h2
  iintro %Φ Hpre HΦ
  wp_apply (h p cfg m urls peer h1 h2) $$ Hpre as %err -
  iapply HΦ
  iapply errOrNil_errNe

end spec

end EtcdGrove
end Perennial
