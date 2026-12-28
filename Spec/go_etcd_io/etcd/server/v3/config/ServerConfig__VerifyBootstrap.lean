/-
`(*config.ServerConfig).VerifyBootstrap()` (`config.go:207-221`) (claim #34, stage 2, 2026-11-25: translated with its body). Lean-first. The
configuration's fields are read through `p`, read-only (`↦□`), as the other `ServerConfig` specs.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.config
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.config.UrlsSorted
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String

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

/-- **`c.VerifyBootstrap()`** (the configuration's URLs read-only, a zap logger; the initial
cluster's URLs at most `2^62` in all: `URLsMap.String`'s `sort.Strings`; plain, and its pieces shorter than
`2^61` bytes, `types.urlsMapStrLen`: `URLsMap.String`'s `strings.Join`, claim #34 stage 2, 2026-11-25): an error, or the
configuration's name an entry of the initial cluster (`hasLocalMember`). -/
abbrev config.ServerConfig.VerifyBootstrap.spec : Prop :=
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL) (peer : List _root_.Perennial.net.url.URL),
  (m.domList.map (fun k => (urls k).length)).sum ≤ 2 ^ 62 →
  (∀ k, (m.lookup k).isSome → ∀ u ∈ urls k, http.urlRootPlain u) → types.urlsMapStrLen m urls < 2 ^ 61 →
  -- (m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real code") the member advertises
  -- exactly its entry, one plain `http://host:port` URL (`config.advOk`: `advertiseMatchesCluster`'s premise; until
  -- that day every entry sorted, `config.urlsSorted`, which left its DNS path open)
  ((m.lookup cfg.Name').isSome → config.advOk peer (urls cfg.Name')) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"PeerURLs" p ↦□ cfg.PeerURLs' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Logger" p ↦□ cfg.Logger' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DiscoveryCfg" p ↦□ cfg.DiscoveryCfg' ∗
      cfg.InitialPeerURLsMap' ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ∗ cfg.PeerURLs' ↦*□ peer ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"VerifyBootstrap")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ GoInterface.nil ∨ err = GoInterface.nil ∧ (m.lookup cfg.Name').isSome⌝ }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`; p2-su-err): at `errNe` it is
`spec`, at `errReadable` its error is one a program can read. -/
abbrev config.ServerConfig.VerifyBootstrap.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL) (peer : List _root_.Perennial.net.url.URL),
  (m.domList.map (fun k => (urls k).length)).sum ≤ 2 ^ 62 →
  (∀ k, (m.lookup k).isSome → ∀ u ∈ urls k, http.urlRootPlain u) → types.urlsMapStrLen m urls < 2 ^ 61 →
  -- (m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real code") the member advertises
  -- exactly its entry, one plain `http://host:port` URL (`config.advOk`: `advertiseMatchesCluster`'s premise; until
  -- that day every entry sorted, `config.urlsSorted`, which left its DNS path open)
  ((m.lookup cfg.Name').isSome → config.advOk peer (urls cfg.Name')) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"PeerURLs" p ↦□ cfg.PeerURLs' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Logger" p ↦□ cfg.Logger' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DiscoveryCfg" p ↦□ cfg.DiscoveryCfg' ∗
      cfg.InitialPeerURLsMap' ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ∗ cfg.PeerURLs' ↦*□ peer ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"VerifyBootstrap")) (Val #()))
  {{ (err : GoInterface), RET #err;
      Er err ∨ ⌜err = GoInterface.nil ∧ (m.lookup cfg.Name').isSome⌝ }}

theorem config.ServerConfig.VerifyBootstrap.specErr_errNe (h : config.ServerConfig.VerifyBootstrap.spec (GF := GF) (hG := hG)) :
    config.ServerConfig.VerifyBootstrap.specErr errNe (GF := GF) (hG := hG) := by
  intro p cfg m urls peer h1 h2 h3 h4
  iintro %Φ Hpre HΦ
  wp_apply (h p cfg m urls peer h1 h2 h3 h4) $$ Hpre as %err %H
  iapply HΦ
  rcases H with H | H
  · ileft; ipureintro; exact H
  · iright; ipureintro; exact H

end spec

end EtcdGrove
end Perennial
