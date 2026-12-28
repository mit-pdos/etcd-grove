/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__PeerURLsMapAndToken.lean`: the default case of the switch. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__PeerURLsMapAndToken

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_InitialClusterToken
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_DiscoveryCfg
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_DNSCluster
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_AdvertisePeerUrls
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_Name
  go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig.DiscoveryConfig_access_store_Token
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_InitialCluster
  go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig.DiscoveryConfig_access_store_ConfigSpec
  go_etcd_io.etcd.client.v3.ConfigSpec.ConfigSpec_access_store_Endpoints

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.PeerURLsMapAndToken.wp_proof
    (hNew : types.NewURLsMap.spec (GF := GF) (hG := hG)) :
    embed.Config.PeerURLsMapAndToken.spec (GF := GF) (hG := hG) := by
  intro p dq c which es h1 h2 h3 hes hlen
  wp_start as Hc
  wp_auto
  rw [h1, decide_eq_false (by decide)]
  wp_auto
  simp only [h2, _root_.decide_true, Bool.not_true]
  wp_auto
  rw [h3]
  wp_apply hNew es hes hlen $$ [$Hpkg] as %mp %M ⟨Hmp, Hsl, %Hdom⟩
  iapply HΦ
  iframe
  ipureintro
  exact Hdom

theorem embed.Config.PeerURLsMapAndToken.wp_proofDisc :
    embed.Config.PeerURLsMapAndToken.specDisc (GF := GF) (hG := hG) := by
  intro p dq c which h1
  wp_start as Hc
  wp_auto
  rw [decide_eq_true (show sint.Z (W64 0) < sint.Z c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len from h1)]
  wp_auto
  wp_apply wp_map_make1 (K := GoString) (V := GoSlice) as %mp Hmp
  wp_apply wp_mapInsert $$ Hmp as Hmp
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
