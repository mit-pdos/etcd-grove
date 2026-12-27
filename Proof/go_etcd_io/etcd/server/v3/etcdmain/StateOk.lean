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
  registered : ∀ n ∈ ws, n ∈ etcdmain.mainNames
  bind : ∀ t ∈ [s.vals.listenPeer, s.vals.listenClient, s.vals.listenClientHttp, s.vals.listenMetrics], t ≠ [] →
    embed.bindURLOk (netutil.peerURLOf t)
  host : ∀ t ∈ [s.vals.advertisePeer, s.vals.advertiseClient], embed.hostURLOk (netutil.peerURLOf t)
  advertise : s.vals.advertiseClient ≠ []
  checkpoint : featuregate.gateValue serverGateKnown s.gates go!"LeaseCheckpointPersist" = true →
    featuregate.gateValue serverGateKnown s.gates go!"LeaseCheckpoint" = true
  valid : ∀ r : embed.ParsedRefs, etcdmain.keepsRefs r0 r → r.advertiseClient ≠ slice.nil → r.endpoints.len = W64 0 →
    r.cipherSuites.len = W64 0 → embed.validCfg (etcdmain.parsedCfg s r)

end EtcdGrove
end Perennial
