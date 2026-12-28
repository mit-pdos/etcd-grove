/-
**The deployments' command line** (real start-up, 2026-12-24; Lean-first): `mainArgs c ps`, the settings of `Args(c)`
(`examples/etcd/dist/server/etcdmain.go`) after the program's name, in its order, for the member's configuration `c` and
its initial cluster `ps`.

* `parsedCfg_mainArgs`: the configuration `etcdmain` reads from them is `embedCfg c ps r`.
* `mainArgs_ok`, `mainArgs_stateOk`: the premises of `etcdmain.config.parse.spec`, for a valid deployment's member.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EmbedCfg
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StateOk
public import Proof.go_etcd_io.etcd.server.v3.features.FlagGates

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcdstart etcdmain

/-- What `mainArgs` needs of a member's configuration (a valid deployment's has it): addresses `host:port` with a
canonical IPv4 host, the health address optional; periods and a quota that are not negative; a compactor mode etcd knows. -/
structure cfgArgsOk [GooseExts] (c : server.Config) : Prop where
  peer : netutil.ipv4HostPort c.Peer'
  client : netutil.ipv4HostPort c.Client'
  health : c.Health' = go!"" ∨ netutil.ipv4HostPort c.Health'
  corrupt : 0 ≤ sint.Z c.CorruptCheckTime'
  quota : 0 ≤ sint.Z c.Quota'
  mode : c.Retention' ≠ W64 0 → c.CompactorMode' = go!"revision" ∨ c.CompactorMode' = go!"periodic"

section pure
variable [GooseExts]

/-- The features `Args` sets. -/
def argGates (c : server.Config) : GMap GoString Bool :=
  corruptionGates c.InitialCorruptCheck' (decide (0 < sint.Z c.CompactHashCheckTime')) (!c.BlockingDefrag')

/-- **The settings of `Args(c)`** without a discovery service, in its order. -/
def mainArgs (c : server.Config) (ps : List server.Peer) : List MainArg :=
  [.memberName c.Name', .dataDir (go!"/tmp/etcd-grove-data/" ++ c.Name' ++ go!".etcd"),
    .walDir (go!"/tmp/etcd-grove-wal/" ++ c.Name' ++ go!".etcd/wal"),
    .listenPeer (go!"http://" ++ c.Peer'), .advertisePeer (go!"http://" ++ c.Peer'),
    .listenClient (go!"http://" ++ c.Client'), .advertiseClient (go!"http://" ++ c.Client'),
    .clusterState go!"new", .snapshotCount c.SnapCount',
    .catchUp c.CatchUp', .quota c.Quota', .corruptCheck c.CorruptCheckTime',
    .featureGates (corruptionGatesFlag c.InitialCorruptCheck' (decide (0 < sint.Z c.CompactHashCheckTime'))
      (!c.BlockingDefrag')) (argGates c),
    .maxWals (W64 0), .downgradeCheck (W64 0), .gateway false, .logLevel go!"error",
    .initialCluster (clusterText ps), .token c.Token'] ++
  ((if 0 < sint.Z c.CompactHashCheckTime' then [.compactHashCheck c.CompactHashCheckTime'] else []) ++
   ((if c.Retention' = W64 0 then [] else [.compactionMode c.CompactorMode', .compactionRetention (retentionText c)]) ++
    (if c.Health' = go!"" then [] else [.listenMetrics (go!"http://" ++ c.Health')])))

/-- The settings of `Args(c)` that always come first. -/
def mainArgsFixed (c : server.Config) : List MainArg :=
  [.memberName c.Name', .dataDir (go!"/tmp/etcd-grove-data/" ++ c.Name' ++ go!".etcd"),
    .walDir (go!"/tmp/etcd-grove-wal/" ++ c.Name' ++ go!".etcd/wal"),
    .listenPeer (go!"http://" ++ c.Peer'), .advertisePeer (go!"http://" ++ c.Peer'),
    .listenClient (go!"http://" ++ c.Client'), .advertiseClient (go!"http://" ++ c.Client'),
    .clusterState go!"new", .snapshotCount c.SnapCount',
    .catchUp c.CatchUp', .quota c.Quota', .corruptCheck c.CorruptCheckTime',
    .featureGates (corruptionGatesFlag c.InitialCorruptCheck' (decide (0 < sint.Z c.CompactHashCheckTime'))
      (!c.BlockingDefrag')) (argGates c),
    .maxWals (W64 0), .downgradeCheck (W64 0), .gateway false, .logLevel go!"error"]

/-- The settings of `Args(c)` after the cluster's. -/
def mainArgsRest (c : server.Config) : List MainArg :=
  (if 0 < sint.Z c.CompactHashCheckTime' then [.compactHashCheck c.CompactHashCheckTime'] else []) ++
   ((if c.Retention' = W64 0 then [] else [.compactionMode c.CompactorMode', .compactionRetention (retentionText c)]) ++
    (if c.Health' = go!"" then [] else [.listenMetrics (go!"http://" ++ c.Health')]))

theorem mainArgs_eq (c : server.Config) (ps : List server.Peer) :
    mainArgs c ps = mainArgsFixed c ++ ([.initialCluster (clusterText ps), .token c.Token'] ++ mainArgsRest c) := rfl

/-- The texts of settings, each `--name=value`. -/
def settingTexts (l : List MainArg) : List GoString := l.map fun a => flag.argText a.name a.text

/-- **How the member finds its cluster** in `Args(c)`: the initial cluster and its token; with a discovery service, its
addresses `disc` and the token. -/
def clusterTexts (c : server.Config) (ps : List server.Peer) (disc : List GoString) : List GoString :=
  if disc = [] then settingTexts [.initialCluster (clusterText ps), .token c.Token']
  else [go!"--discovery-endpoints=" ++ (go!",").intercalate disc, go!"--discovery-token=" ++ c.Token']

/-- **The command line `Args(c)`**, with the discovery service's addresses `disc` (empty: none). -/
def argTextsD (c : server.Config) (ps : List server.Peer) (disc : List GoString) : List GoString :=
  go!"etcd" :: settingTexts (mainArgsFixed c) ++ clusterTexts c ps disc ++ settingTexts (mainArgsRest c)

/-- The URL texts `Args(c)` leaves. -/
def argVals (c : server.Config) : embed.FlagVals where
  listenPeer := go!"http://" ++ c.Peer'
  listenClient := go!"http://" ++ c.Client'
  listenMetrics := if c.Health' = go!"" then go!"" else go!"http://" ++ c.Health'
  advertisePeer := go!"http://" ++ c.Peer'
  advertiseClient := go!"http://" ++ c.Client'

theorem applyArgs_append (s : MainSt) (a b : List MainArg) : applyArgs s (a ++ b) = applyArgs (applyArgs s a) b := by
  unfold applyArgs; rw [List.foldl_append]

/-- **The configuration read from `Args(c)` is `embedCfg`.** -/
theorem parsedCfg_mainArgs [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r0 : embed.CfgRefs) (lvl : GoString)
    (r : ParsedRefs) (hr : keepsRefs r0 r) :
    parsedCfg (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)) r = embedCfg c ps r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  unfold mainArgs
  rw [applyArgs_append, applyArgs_append, applyArgs_append]
  unfold embedCfg embed.defaultCfg
  rw [h1, h2, h3, h4, h5]
  unfold retentionText
  by_cases c1 : 0 < sint.Z c.CompactHashCheckTime' <;> by_cases c2 : c.Retention' = W64 0 <;>
    by_cases c3 : c.Health' = go!"" <;>
    · simp only [c1, c2, c3, ↓reduceIte]
      rfl

theorem applyArgs_mainArgs [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r0 : embed.CfgRefs) (lvl : GoString) :
    (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)).vals = argVals c ∧
    (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)).cluster = go!"new" ∧
    (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)).gates = featuregate.setGates serverGateKnown ∅ (argGates c) := by
  unfold mainArgs argVals
  rw [applyArgs_append, applyArgs_append, applyArgs_append]
  by_cases c1 : 0 < sint.Z c.CompactHashCheckTime' <;> by_cases c2 : c.Retention' = W64 0 <;>
    by_cases c3 : c.Health' = go!"" <;>
    · simp only [c1, c2, c3, ↓reduceIte]
      exact ⟨rfl, rfl, rfl⟩

theorem plainPeerURL_http {a : GoString} (h : netutil.ipv4HostPort a) : types.plainPeerURL (go!"http://" ++ a) :=
  ⟨rfl, netutil.ipv4HostPort_urlHostOk h⟩

/-- Every setting of `Args(c)` is accepted. -/
theorem mainArgs_ok {c : server.Config} (ps : List server.Peer) (h : cfgArgsOk c) : ∀ a ∈ mainArgs c ps, a.ok := by
  intro a ha
  unfold mainArgs at ha
  rcases List.mem_append.1 ha with ha | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    all_goals first | trivial | exact plainPeerURL_http ‹cfgArgsOk c›.peer | exact plainPeerURL_http ‹cfgArgsOk c›.client | exact .inl rfl | exact ‹cfgArgsOk c›.corrupt | exact ‹cfgArgsOk c›.quota | (change 0 ≤ sint.Z (W64 0); decide) | exact ⟨corruptionGatesFlag_length _ _ _, parseGates_corruptionGatesFlag _ _ _, setOk_corruptionGates _ _ _, noSpecials_corruptionGates _ _ _⟩
  rcases List.mem_append.1 ha with ha | ha
  · split at ha
    · rename_i h0
      rw [List.mem_singleton] at ha; subst ha
      change 0 ≤ _; omega
    · cases ha
  rcases List.mem_append.1 ha with ha | ha
  · split at ha
    · cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h <;> subst h <;> trivial
  · split at ha
    · cases ha
    · rename_i h0
      rw [List.mem_singleton] at ha; subst ha
      exact plainPeerURL_http (h.health.resolve_left h0)

/-- **`Args(c)` leaves a state that `configFromCmdLine` accepts.** -/
theorem mainArgs_stateOk [GoGlobalContext] {c : server.Config} (ps : List server.Peer) (h : cfgArgsOk c) (r0 : embed.CfgRefs)
    (lvl : GoString) : stateOk r0 (applyArgs (mainSt0 r0 lvl) (mainArgs c ps)) ((mainArgs c ps).map (·.name)) := by
  obtain ⟨hv, -, hg⟩ := applyArgs_mainArgs c ps r0 lvl
  have hc := parsedCfg_mainArgs c ps r0 lvl { r0 with
    listenClientHttp := slice.nil, listenMetrics := slice.nil, endpoints := slice.nil, cipherSuites := slice.nil,
    clientHostnames := slice.nil, peerCNs := slice.nil, peerHostnames := slice.nil } ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine { noDNS := ?_, advertised := ?_, gate := ?_, discovery := ?_, registered := ?_, bind := ?_, host := ?_, advertise := ?_,
           checkpoint := ?_, valid := ?_ }
  · exact ⟨congrArg (·.DNSCluster') hc, congrArg (·.DNSClusterServiceName') hc⟩
  · intro _
    unfold mainArgs
    rw [List.map_append]
    exact List.mem_append_left _ (by simp [MainArg.name])
  · exact ⟨congrArg (·.ServerFeatureGate') hc, congrArg (·.FlagsExplicitlySet') hc, congrArg (·.loggerMu') hc⟩
  · exact ⟨congrArg (·.DiscoveryCfg'.ConfigSpec'.Secure') hc, congrArg (·.DiscoveryCfg'.ConfigSpec'.Auth') hc⟩
  · intro n hn
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
    exact a.name_mem
  · rw [hv]
    intro t ht ht0
    simp only [argVals, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [peerURLOf_http]; exact bindURLOk_httpURL h.peer
    · rw [peerURLOf_http]; exact bindURLOk_httpURL h.client
    · exact absurd rfl ht0
    · by_cases c3 : c.Health' = go!""
      · rw [if_pos c3] at ht0; exact absurd rfl ht0
      · rw [if_neg c3, peerURLOf_http]; exact bindURLOk_httpURL (h.health.resolve_left c3)
  · rw [hv]
    intro t ht
    simp only [argVals, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rw [peerURLOf_http]; exact hostURLOk_httpURL h.peer
    · rw [peerURLOf_http]; exact hostURLOk_httpURL h.client
  · rw [hv]; simp [argVals]
  · rw [hg]
    unfold argGates
    rw [gateValue_corruptionGates, gateValue_corruptionGates]
    intro hx
    exfalso; revert hx
    simp (config := { decide := true }) [featuregate.gateValue, serverFeatureSpecs, GMap.lookup_insert_eq_iff,
      featuregate.spec]
  · intro r hr h1 h2 h3
    rw [parsedCfg_mainArgs c ps r0 lvl r hr]
    exact embedCfg_valid c ps r h.mode h1 h2 h3

end pure

end etcd_dist
end EtcdGrove
end Perennial
