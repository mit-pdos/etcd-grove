/-
**The configuration etcd's own main builds for a member** (real start-up, 2026-12-24): `embedCfg c ps r`, the
`embed.Config` that parsing the command line `Args(c)` leaves (`server/etcdmain`: `NewConfig`, `AddFlags`,
`FlagSet.Parse`, `configFromCmdLine`), as a function of the member's configuration `c` and its initial cluster `ps`
(`examples/etcd/dist/server/etcdmain.go`). It passes `Validate`'s tests (`embedCfg_valid`, `bindURLOk_httpURL`,
`hostURLOk_httpURL`), its retention parses to `c`'s (`embedCfg_retention`), and `embedCfg_agrees` lists the fields
that `StartEtcd` copies to the server's configuration with the value `serverConfig(c)` gives them (`memberCfg`).

**The two configurations differ** in: `PreVote`, `InitialElectionTickAdvance` and `StrictReconfigCheck` (etcd's
default `true`; `serverConfig` leaves them `false`), `MaxConcurrentStreams`, `BcryptCost`, `CORS`, `HostWhitelist`,
`DiscoveryCfg` (its timeouts), `BackendFreelistType`, `WarningApplyDuration`, `WarningUnaryRequestDuration`,
`MaxLearners`, `Metrics` (etcd's defaults; zero there), `AutoCompactionMode` with retention 0 (`periodic`; `""`
there), `CompactHashCheckTime` when it is off (a minute; 0 there), `InitialCorruptCheck` (`StartEtcd` leaves the
field, the feature gate carries it), the logger and the feature gate's own object, and at a restart
`InitialPeerURLsMap` and `InitialClusterToken` (`StartEtcd` leaves them empty when the member has a WAL).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL
public import Proof.time.DurationText
public import Perennial.Proof.internal.strconv.AtoiBasics
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcdstart

/-- The references of a parsed configuration: `NewConfig`'s, and the slices the flags without a value leave (any
references: `embedCfg_valid` asks that they are empty). -/
structure ParsedRefs extends embed.CfgRefs where
  listenClientHttp : GoSlice
  listenMetrics : GoSlice
  endpoints : GoSlice
  cipherSuites : GoSlice
  clientHostnames : GoSlice
  peerCNs : GoSlice
  peerHostnames : GoSlice

section pure
variable [GooseExts]

/-- `Args`' `--auto-compaction-retention`: a number of revisions, or a duration's text; `0` without the flag. -/
def retentionText (c : server.Config) : GoString :=
  if c.Retention' = W64 0 then go!"0"
  else if c.CompactorMode' = go!"periodic" then time.durationText (sint.nat c.Retention')
  else internal.strconv.fmtInt c.Retention' (W64 10)

/-- `Args`' `--initial-cluster`: `name=http://addr`, comma separated. -/
def clusterText (ps : List server.Peer) : GoString :=
  types.clusterStr (ps.map fun p => (p.Name', go!"http://" ++ p.Addr'))

/-- **The configuration that parsing `Args(c)` builds**, before `Validate`: etcd's defaults (`embed.defaultCfg`) with
`Args`' flags. -/
def embedCfg [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r : ParsedRefs) :
    go_etcd_io.etcd.server.v3.embed.Config :=
  { embed.defaultCfg r.toCfgRefs go!"error" with
      Name' := c.Name'
      Dir' := go!"/tmp/etcd-grove-data/" ++ c.Name' ++ go!".etcd"
      WalDir' := go!"/tmp/etcd-grove-wal/" ++ c.Name' ++ go!".etcd/wal"
      InitialCluster' := clusterText ps
      InitialClusterToken' := c.Token'
      SnapshotCount' := c.SnapCount'
      SnapshotCatchUpEntries' := c.CatchUp'
      CorruptCheckTime' := c.CorruptCheckTime'
      CompactHashCheckTime' := if 0 < sint.Z c.CompactHashCheckTime' then c.CompactHashCheckTime' else W64 60000000000
      AutoCompactionMode' := if c.Retention' = W64 0 then go!"periodic" else c.CompactorMode'
      AutoCompactionRetention' := retentionText c
      MaxWalFiles' := W64 0
      DowngradeCheckTime' := W64 0
      EnableGRPCGateway' := false
      ListenClientHttpUrls' := r.listenClientHttp
      ListenMetricsUrls' := r.listenMetrics
      CipherSuites' := r.cipherSuites
      ClientTLSInfo' :=
        { (zeroValDef : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) with AllowedHostnames' := r.clientHostnames }
      PeerTLSInfo' :=
        { (zeroValDef : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) with
            AllowedCNs' := r.peerCNs, AllowedHostnames' := r.peerHostnames }
      DiscoveryCfg' :=
        { (embed.defaultCfg r.toCfgRefs go!"error").DiscoveryCfg' with
            ConfigSpec' :=
              { (embed.defaultCfg r.toCfgRefs go!"error").DiscoveryCfg'.ConfigSpec' with Endpoints' := r.endpoints } } }

/-- **`embedCfg` passes `Validate`'s tests** of the fields but the URLs, the logging and the gate. -/
theorem embedCfg_valid [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r : ParsedRefs)
    (hm : c.Retention' ≠ W64 0 → c.CompactorMode' = go!"revision" ∨ c.CompactorMode' = go!"periodic")
    (hac : r.advertiseClient ≠ slice.nil) (hep : r.endpoints.len = W64 0) (hcs : r.cipherSuites.len = W64 0) :
    embed.validCfg (embedCfg c ps r) where
  clusterState := .inl rfl
  noDNS := rfl
  noEndpoints := hep
  noDiscoveryToken := rfl
  tick := by change 0 < uint.Z (W64 100); decide
  election := by
    change 5 * uint.Z (W64 100) ≤ uint.Z (W64 1000) ∧ uint.Z (W64 1000) ≤ 50000
    decide
  advertiseClient := hac
  compactionMode := by
    change (if c.Retention' = W64 0 then go!"periodic" else c.CompactorMode') = _ ∨
      (if c.Retention' = W64 0 then go!"periodic" else c.CompactorMode') = _
    split
    · exact .inr rfl
    · exact hm (by assumption)
  noTracing := rfl
  compactHashCheck := by
    change 0 < sint.Z (if 0 < sint.Z c.CompactHashCheckTime' then c.CompactHashCheckTime' else W64 60000000000)
    split
    · assumption
    · decide
  tlsVersions := by
    refine ⟨W16 771, W16 0, ?_, ?_, .inl rfl⟩
    · change tlsutil.versionOf go!"TLS1.2" = _; decide
    · change tlsutil.versionOf go!"" = _; decide
  noCiphers := hcs

/-- **`embedCfg`'s retention parses to `c`'s** (the premise of `embed.parseCompactionRetention.spec`). -/
theorem embedCfg_retention [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r : ParsedRefs)
    (h0 : 0 ≤ sint.Z c.Retention')
    (hm : c.Retention' ≠ W64 0 → c.CompactorMode' = go!"revision" ∨ c.CompactorMode' = go!"periodic") :
    (∃ n : Int, internal.strconv.parseInt (embedCfg c ps r).AutoCompactionRetention' 10 0 = .ok n ∧
        0 ≤ sint.Z (W64 n) ∧
        ((embedCfg c ps r).AutoCompactionMode' = go!"revision" ∧ c.Retention' = W64 n ∨
          (embedCfg c ps r).AutoCompactionMode' = go!"periodic" ∧ c.Retention' = W64 n * W64 3600000000000)) ∨
      0 ≤ sint.Z c.Retention' ∧
        (embedCfg c ps r).AutoCompactionRetention' = time.durationText (sint.nat c.Retention') := by
  change (∃ n : Int, internal.strconv.parseInt (retentionText c) 10 0 = .ok n ∧ 0 ≤ sint.Z (W64 n) ∧
    ((if c.Retention' = W64 0 then go!"periodic" else c.CompactorMode') = go!"revision" ∧ c.Retention' = W64 n ∨
      (if c.Retention' = W64 0 then go!"periodic" else c.CompactorMode') = go!"periodic" ∧
        c.Retention' = W64 n * W64 3600000000000)) ∨
    0 ≤ sint.Z c.Retention' ∧ retentionText c = time.durationText (sint.nat c.Retention')
  unfold retentionText
  by_cases hz : c.Retention' = W64 0
  · rw [if_pos hz, if_pos hz, hz]
    exact .inl ⟨0, by decide, by decide, .inr ⟨rfl, by decide⟩⟩
  rw [if_neg hz, if_neg hz]
  by_cases hp : c.CompactorMode' = go!"periodic"
  · rw [if_pos hp]
    exact .inr ⟨h0, rfl⟩
  · rw [if_neg hp]
    have hw : c.Retention' = W64 (sint.Z c.Retention') := by word
    refine .inl ⟨sint.Z c.Retention', internal.strconv.parseInt_fmtInt10_0 _, ?_, .inl ⟨(hm hz).resolve_right hp, hw⟩⟩
    rw [← hw]; exact h0

/-- **Where the two start-ups agree**: the fields `StartEtcd` copies from `embedCfg` have the values of
`serverConfig(c)`'s (`memberCfg`), the compactor's mode and the compaction hash check's period when they are on. -/
theorem embedCfg_agrees [GoGlobalContext] (c : server.Config) (ps : List server.Peer) (r : ParsedRefs) (lg cluster : Loc)
    (fg : GoInterface) :
    let e := embedCfg c ps r
    let m := memberCfg c lg cluster r.advertisePeer r.advertiseClient fg
    (m.Name' = e.Name' ∧ m.DataDir' = e.Dir' ∧ m.DedicatedWALDir' = e.WalDir' ∧ m.PeerURLs' = e.AdvertisePeerUrls' ∧
      m.ClientURLs' = e.AdvertiseClientUrls' ∧ m.InitialClusterToken' = e.InitialClusterToken' ∧
      m.SnapshotCount' = e.SnapshotCount' ∧ m.SnapshotCatchUpEntries' = e.SnapshotCatchUpEntries') ∧
    (m.NewCluster' = decide (e.ClusterState' = go!"new") ∧ m.TickMs' = e.TickMs' ∧
      m.ElectionTicks' = e.ElectionMs' / e.TickMs' ∧ m.MaxTxnOps' = e.MaxTxnOps' ∧
      m.MaxRequestBytes' = e.MaxRequestBytes' ∧ m.MaxWALFiles' = e.MaxWalFiles' ∧
      m.AuthToken' = e.AuthToken' ∧ m.TokenTTL' = e.AuthTokenTTL') ∧
    (m.QuotaBackendBytes' = e.QuotaBackendBytes' ∧ m.BackendBatchLimit' = e.BackendBatchLimit' ∧
      m.BackendBatchInterval' = e.BackendBatchInterval' ∧ m.CorruptCheckTime' = e.CorruptCheckTime' ∧
      m.DowngradeCheckTime' = e.DowngradeCheckTime' ∧ m.EnableGRPCGateway' = e.EnableGRPCGateway' ∧
      m.CompactionBatchLimit' = e.CompactionBatchLimit' ∧ m.CompactionSleepInterval' = e.CompactionSleepInterval' ∧
      m.WatchProgressNotifyInterval' = e.WatchProgressNotifyInterval') ∧
    (m.ForceNewCluster' = e.ForceNewCluster' ∧ m.UnsafeNoFsync' = e.UnsafeNoFsync' ∧ m.MemoryMlock' = e.MemoryMlock' ∧
      m.EnableDistributedTracing' = e.EnableDistributedTracing' ∧ m.SocketOpts' = e.SocketOpts' ∧
      m.BootstrapDefragThresholdMegabytes' = e.BootstrapDefragThresholdMegabytes' ∧
      m.ClientCertAuthEnabled' = e.ClientTLSInfo'.ClientCertAuth') ∧
    (c.Retention' ≠ W64 0 → m.AutoCompactionMode' = e.AutoCompactionMode') ∧
    (0 < sint.Z c.CompactHashCheckTime' → m.CompactHashCheckTime' = e.CompactHashCheckTime') := by
  refine ⟨⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · change go!"/tmp/etcd-grove-wal/" ++ c.Name' ++ go!".etcd" ++ go!"/wal" =
      go!"/tmp/etcd-grove-wal/" ++ c.Name' ++ go!".etcd/wal"
    rw [List.append_assoc _ _ go!"/wal"]; rfl
  · change W64 10 = W64 1000 / W64 100; decide
  · intro h
    change (if c.Retention' = W64 0 then go!"" else c.CompactorMode') =
      (if c.Retention' = W64 0 then go!"periodic" else c.CompactorMode')
    rw [if_neg h, if_neg h]
  · intro h
    change c.CompactHashCheckTime' =
      (if 0 < sint.Z c.CompactHashCheckTime' then c.CompactHashCheckTime' else W64 60000000000)
    rw [if_pos h]

/-- `url.Parse("http://" + a)`'s URL is `serverConfig`'s literal `{Scheme: "http", Host: a}`. -/
theorem peerURLOf_http (a : GoString) : netutil.peerURLOf (go!"http://" ++ a) = httpURL a := rfl

/-- A deployment's address (`netutil.ipv4HostPort`) can be listened on (`checkBindURLs`). -/
theorem bindURLOk_httpURL {a : GoString} (h : netutil.ipv4HostPort a) : embed.bindURLOk (httpURL a) := by
  refine ⟨rfl, ?_⟩
  change ∃ h p : GoString, a = h ++ W8 58 :: p ∧ _
  unfold netutil.ipv4HostPort at h
  split at h
  · rename_i host port hs
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨u, d, ha, hd, hx, -⟩ := netutil.splitBy_two 58 a [] host port hs
    have hd' : d = W8 58 := BitVec.eq_of_toNat_eq hd
    subst hd'
    refine ⟨host, port, by rw [hx]; simpa using ha, h1, ?_⟩
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases netutil.ipv4Host_bytes h1 c hc with h | h
      · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide
      · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide
    · have h := h3 c hc
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide
  · exact h.elim

/-- ... and advertised (`checkHostURLs`). -/
theorem hostURLOk_httpURL {a : GoString} (h : netutil.ipv4HostPort a) : embed.hostURLOk (httpURL a) := by
  obtain ⟨h0, x, p, h1, h2, h3⟩ := bindURLOk_httpURL h
  exact ⟨h0, x, p, h1, netutil.ipv4Host_ne_nil h2, h3⟩

end pure

end etcd_dist
end EtcdGrove
end Perennial
