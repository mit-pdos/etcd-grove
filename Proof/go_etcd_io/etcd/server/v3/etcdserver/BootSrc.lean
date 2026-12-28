/-
**Where a first start's members come from** (`bootSrc`): the configuration's own initial cluster, or the discovery
service. Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSrcCongr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.NewDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Members
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A configuration that discovers its members**: it has endpoints, its own initial cluster `U0` is this member alone, at
its one URL `u`, and the cluster `U` has the member at the same URL. (etcd's `embed` makes `U0` so when it is given a
discovery token.) -/
structure bootDiscOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U0 U : BootURLs) (u : _root_.Perennial.net.url.URL) : Prop where
  eps : 0 < sint.Z cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len
  dom : U0.initMap.domList = [cfg.Name']
  url : U0.initURLs cfg.Name' = [u]
  self : (U.initMap.lookup cfg.Name').isSome
  selfUrl : (U.initURLs cfg.Name').map bootGo.urlStr = [bootGo.urlStr u]
  tokLen : cfg.DiscoveryCfg'.Token'.length ≤ 2 ^ 27
  textLen : (types.urlPiece cfg.Name' u).length ≤ 2 ^ 27

/-- **The discovery service that gives `cfg` the cluster `U`**: what `v3discovery.JoinCluster` takes (its configuration, and
the service's KV `γ`, whose law, reads and this member's registration the caller gives), and that the text of a complete
set of registrations is `U`'s. The last is the deployment's: the members that register are `U`'s, each at its URL. The
thread's `levelTok 0` is lent. -/
def bootDisc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U0 U : BootURLs) : IProp GF :=
  iprop(∃ (_ : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions) (u : _root_.Perennial.net.url.URL)
      (au : go_etcd_io.etcd.client.v3.AuthConfig) (eps : List GoString) (V : WEnv GF) (P : GoString → IProp GF)
      (dqs dqa : DFrac) (γ : KVNames) (dup : Bool) (size : w64),
    ⌜bootDiscOk cfg U0 U u⌝ ∗
    ⌜ThreadBoundLe GF (2 ^ 30) ∧ ∃ (_ : ExtSemantics Fs.fsExt) (_ : HasExt Fs.fsExt), Fs.FsSemOk ∧ clientDebugOff (hG := hG)⌝ ∗
    levelTok 0 ∗ v3discovery.discCfgOk cfg.DiscoveryCfg' dqs dqa au eps P ∗ v3discovery.discServes eps V P γ dup ∗
    v3discovery.discLaw γ cfg.DiscoveryCfg'.Token' size ∗ v3discovery.discReads γ ∗
    v3discovery.discPuts γ (v3discovery.memberKey cfg.DiscoveryCfg'.Token' (types.idStr (bootGo.id cfg U0)))
      (types.urlPiece cfg.Name' u) ∗
    □ ∀ s : GoString, v3discovery.joined γ cfg.DiscoveryCfg'.Token' size
        (v3discovery.memberKey cfg.DiscoveryCfg'.Token' (types.idStr (bootGo.id cfg U0))) (types.urlPiece cfg.Name' u) s
      ={⊤}=∗ ⌜bootGo.textOf U s⌝)

/-- **Where the members `U` of the new cluster come from**, for a configuration whose own initial cluster is `U0`: it has no
discovery endpoints and `U` is `U0`; or the discovery service gives `U` (`bootDisc`). Lent to `bootstrap`. -/
def bootSrc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U0 U : BootURLs) : IProp GF :=
  iprop(⌜cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0 ∧ U0 = U⌝ ∨ bootDisc cfg U0 U)

/-- **The members `ds` (`(id, name, url)`) are those of `U`**: distinct names that a cluster text can carry, each at its one plain URL. -/
structure discClusterIs (U : BootURLs) (ds : List (w64 × GoString × GoString)) : Prop where
  nodup : (ds.map (·.2.1)).Nodup
  plain : ∀ d ∈ ds, W8 44 ∉ d.2.1 ∧ W8 61 ∉ d.2.1 ∧ types.plainPeerURL d.2.2
  dom : ∀ k, (U.initMap.lookup k).isSome ↔ k ∈ ds.map (·.2.1)
  urls : ∀ d ∈ ds, (U.initURLs d.2.1).map bootGo.urlStr = [d.2.2]

/-- **`bootDisc`'s last part, of the deployment's members**: the registrations are those of `ds` (`discMembers`), and `ds` is `U`. -/
theorem bootDisc_text (γ : KVNames) (tok : GoString) (size : w64) (key config : GoString) (U : BootURLs)
    (ds : List (w64 × GoString × GoString)) (hn : sint.nat size = ds.length) (h : discClusterIs U ds) :
    v3discovery.discMembers (GF := GF) γ tok ds ⊢
      □ ∀ s : GoString, v3discovery.joined γ tok size key config s ={⊤}=∗ ⌜bootGo.textOf U s⌝ := by
  iintro #Hm
  imodintro
  iintro %s Hj
  imod v3discovery.joined_members γ tok size key config s ds hn $$ [Hj] with %he
  · iframe Hj Hm
  imodintro
  ipureintro
  obtain ⟨es, hp, hs, -⟩ := he
  have hk : (es.map (·.1)).Perm (ds.map (·.2.1)) := by
    have := hp.map (·.1); rwa [List.map_map] at this
  have hmem : ∀ e ∈ es, ∃ d ∈ ds, d.2 = e := fun e he => List.mem_map.1 (hp.mem_iff.1 he)
  refine ⟨es, hs, hk.nodup_iff.2 h.nodup, fun e he => ?_, fun k => (h.dom k).trans hk.mem_iff.symm, fun e he => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := hmem e he; exact h.plain d hd
  · obtain ⟨d, hd, rfl⟩ := hmem e he; exact h.urls d hd

/-- Without discovery, nothing is needed. -/
theorem bootSrc_own (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (h : cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0) :
    ⊢ bootSrc (GF := GF) cfg U U := by
  unfold bootSrc; ileft; ipureintro; exact ⟨h, rfl⟩

/-- This member's id is that of its entry, in both. -/
theorem bootDiscOk.id {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {U0 U : BootURLs} {u : _root_.Perennial.net.url.URL} (h : bootDiscOk cfg U0 U u) :
    bootGo.id cfg U0 = bootGo.id cfg U := by
  unfold bootGo.id bootGo.memberOf
  rw [h.url, h.selfUrl]; rfl

end defs

end EtcdGrove
end Perennial
