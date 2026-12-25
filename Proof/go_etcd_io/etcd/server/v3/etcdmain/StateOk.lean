/-
**A valid state of `etcdmain`'s flags** (`etcdmain.stateOk`; real start-up, 2026-12-24; Lean-first): what makes
`configFromCmdLine` succeed, as pure facts. The deployments' command lines meet it (`examples/etcd/dist/server`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **What `configFromCmdLine` needs of the flags' state `s`**, the flags `ws` having been set: no DNS discovery; a
client address to listen on comes with one to advertise; the URLs that the flags hold are plain, the listened ones
IPv4 addresses, and there is one to advertise to clients; the resulting configuration passes `Validate`'s tests. -/
structure etcdmain.stateOk [GooseExts] [GoGlobalContext] (r0 : embed.CfgRefs) (s : etcdmain.MainSt) (ws : List GoString) : Prop where
  noDNS : s.cfg.DNSCluster' = go!"" ∧ s.cfg.DNSClusterServiceName' = go!""
  advertised : go!"listen-client-urls" ∈ ws → go!"advertise-client-urls" ∈ ws
  gate : s.cfg.ServerFeatureGate' = fgOf r0.gate ∧ s.cfg.FlagsExplicitlySet' = r0.flagsSet ∧ s.cfg.loggerMu' = r0.loggerMu
  discovery : s.cfg.DiscoveryCfg'.ConfigSpec'.Secure' = r0.secure ∧ s.cfg.DiscoveryCfg'.ConfigSpec'.Auth' = r0.auth
  registered : ∀ n ∈ ws, n ∈ etcdmain.mainNames
  bind : ∀ t ∈ [s.vals.listenPeer, s.vals.listenClient, s.vals.listenClientHttp, s.vals.listenMetrics], t ≠ [] →
    embed.bindURLOk (netutil.peerURLOf t)
  host : ∀ t ∈ [s.vals.advertisePeer, s.vals.advertiseClient], embed.hostURLOk (netutil.peerURLOf t)
  advertise : s.vals.advertiseClient ≠ []
  checkpoint : featuregate.gateValue serverGateKnown s.gates go!"LeaseCheckpointPersist" = true →
    featuregate.gateValue serverGateKnown s.gates go!"LeaseCheckpoint" = true
  valid : ∀ r : embed.ParsedRefs, etcdmain.keepsRefs r0 r → r.advertiseClient ≠ slice.nil → r.endpoints.len = W64 0 →
    r.cipherSuites.len = W64 0 → embed.validCfg (etcdmain.parsedCfg s r)

/-- The URLs to listen on are ones that `Validate` accepts. -/
theorem etcdmain.stateOk.bindAll [GooseExts] [GoGlobalContext] {r0 : embed.CfgRefs} {s : etcdmain.MainSt} {ws : List GoString}
    (hs : etcdmain.stateOk r0 s ws) :
    ∀ u ∈ (embed.urlsSt s.vals.listenPeer).urls ++ (embed.urlsSt s.vals.listenClient).urls ++
      (embed.urlsSt s.vals.listenClientHttp).urls ++ (embed.urlsSt s.vals.listenMetrics).urls, embed.bindURLOk u := by
  have hb : ∀ t ∈ [s.vals.listenPeer, s.vals.listenClient, s.vals.listenClientHttp, s.vals.listenMetrics],
      ∀ u ∈ (embed.urlsSt t).urls, embed.bindURLOk u := by
    intro t ht u hu
    unfold embed.urlsSt at hu
    split at hu
    · simp at hu
    · next h0 => rw [List.mem_singleton.1 hu]; exact hs.bind t ht h0
  intro u hu
  simp only [List.mem_append] at hu
  rcases hu with ((hu | hu) | hu) | hu
  · exact hb _ (by simp) u hu
  · exact hb _ (by simp) u hu
  · exact hb _ (by simp) u hu
  · exact hb _ (by simp) u hu

/-- The URLs to advertise are too. -/
theorem etcdmain.stateOk.hostAll [GooseExts] [GoGlobalContext] {r0 : embed.CfgRefs} {s : etcdmain.MainSt} {ws : List GoString}
    (hs : etcdmain.stateOk r0 s ws) :
    ∀ u ∈ (embed.urlsSt s.vals.advertisePeer).urls ++ (embed.urlsSt s.vals.advertiseClient).urls, embed.hostURLOk u := by
  have hb : ∀ t ∈ [s.vals.advertisePeer, s.vals.advertiseClient],
      ∀ u ∈ (embed.urlsSt t).urls, embed.hostURLOk u := by
    intro t ht u hu
    unfold embed.urlsSt at hu
    split at hu
    · simp at hu
    · rw [List.mem_singleton.1 hu]; exact hs.host t ht
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact hb _ (by simp) u hu
  · exact hb _ (by simp) u hu

/-- The server's feature gate knows the two features that `Validate` reads. -/
theorem etcdmain.serverGate_checkpoint [GooseExts] : (serverGateKnown !! go!"LeaseCheckpointPersist").isSome ∧
    (serverGateKnown !! go!"LeaseCheckpoint").isSome := by
  constructor <;>
    simp (config := { decide := true }) [serverFeatureSpecs, featuregate.defaultKnown, GMap.lookup_insert_eq_iff, GMap.lookup_union]

end EtcdGrove
end Perennial
