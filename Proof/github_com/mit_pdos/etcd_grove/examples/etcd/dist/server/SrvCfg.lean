/-
**The server configurations a member may be started with** (`p2-su-mlaw`, 2026-12-24): `memberCfgAt c lg o cluster token pu cu
fg` is `memberCfg` (`serverConfig(c)`'s, our start code's) with the fields that the start laws leave free, `o`, and the
initial cluster's map and token as parameters. It is one description of both start-ups:

* our start code's configuration is `memberCfgAt` at `SrvCfgOpts.ofMember c` (`memberCfg_at`);
* the configuration etcd's own `embed.StartEtcd` gives `NewServer` (`embedSrvCfg`, `SrvCfgEmbed.lean`) is `memberCfgAt` at
  `SrvCfgOpts.ofEmbed` (`embedSrvCfg_at`), with a nil map and an empty token when the member is initialized (`isMemberInitialized`).

Every other field is fixed, to `memberCfg`'s value: `SrvCfgOpts` is the whole difference.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcdstart
open _root_.Perennial.go_etcd_io.etcd.client.pkg.v3 _root_.Perennial.EtcdGrove.go_etcd_io.etcd.client.pkg.v3

section pure
variable [GooseExts]

/-- **The fields of `config.ServerConfig` a start law leaves free.** -/
structure SrvCfgOpts where
  preVote : Bool
  initialElectionTickAdvance : Bool
  strictReconfigCheck : Bool
  /-- The configuration's field, which the server does not read: the feature gate says whether the check runs. -/
  initialCorruptCheck : Bool
  maxConcurrentStreams : w32
  bcryptCost : w64
  maxLearners : w64
  cors : GoMap
  hostWhitelist : GoMap
  discovery : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig
  freelist : go_etcd_io.bbolt.FreelistType
  warningApply : time.Duration
  warningUnary : time.Duration
  compactHashCheckTime : time.Duration
  compactorMode : GoString
  metrics : GoString
  peerTLS : transport.TLSInfo

/-- **What the start laws ask of the free fields**: no discovery, no peer certificate or key (nor CA file, local address
or `EmptyCN`), and the compactor's mode the member's when the compactor is on. -/
structure SrvCfgOpts.Ok (c : server.Config) (o : SrvCfgOpts) : Prop where
  noDiscovery : o.discovery.ConfigSpec'.Endpoints'.len = W64 0
  noTLS : EtcdGrove.transport.tlsEmpty o.peerTLS
  mode : c.Retention' ≠ W64 0 → o.compactorMode = c.CompactorMode'
  /-- (p2-mainlibs, 2026-12-28) no CA file, no local address, `EmptyCN` false either: `NewTimeoutTransport` returns no
  error at it (`transport.tlsNone`). -/
  noTLSN : EtcdGrove.transport.tlsNone o.peerTLS

/-- **A server configuration of the member `c`**: `memberCfg`'s, but for the free fields `o`, the initial cluster's map
`cluster` and the token `token`. -/
def memberCfgAt (c : server.Config) (lg : Loc) (o : SrvCfgOpts) (cluster : Loc) (token : GoString) (pu cu : GoSlice)
    (fg : GoInterface) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  { memberCfg c lg cluster pu cu fg with
      InitialClusterToken' := token
      PreVote' := o.preVote
      InitialElectionTickAdvance' := o.initialElectionTickAdvance
      StrictReconfigCheck' := o.strictReconfigCheck
      InitialCorruptCheck' := o.initialCorruptCheck
      MaxConcurrentStreams' := o.maxConcurrentStreams
      BcryptCost' := o.bcryptCost
      MaxLearners' := o.maxLearners
      CORS' := o.cors
      HostWhitelist' := o.hostWhitelist
      DiscoveryCfg' := o.discovery
      BackendFreelistType' := o.freelist
      WarningApplyDuration' := o.warningApply
      WarningUnaryRequestDuration' := o.warningUnary
      CompactHashCheckTime' := o.compactHashCheckTime
      AutoCompactionMode' := o.compactorMode
      Metrics' := o.metrics
      PeerTLSInfo' := o.peerTLS }

/-- The free fields as our start code sets them (`serverConfig(c)`). -/
def SrvCfgOpts.ofMember (c : server.Config) : SrvCfgOpts :=
  let m := memberCfg c null null slice.nil slice.nil GoInterface.nil
  { preVote := m.PreVote', initialElectionTickAdvance := m.InitialElectionTickAdvance'
    strictReconfigCheck := m.StrictReconfigCheck', initialCorruptCheck := m.InitialCorruptCheck'
    maxConcurrentStreams := m.MaxConcurrentStreams', bcryptCost := m.BcryptCost', maxLearners := m.MaxLearners'
    cors := m.CORS', hostWhitelist := m.HostWhitelist', discovery := m.DiscoveryCfg', freelist := m.BackendFreelistType'
    warningApply := m.WarningApplyDuration', warningUnary := m.WarningUnaryRequestDuration'
    compactHashCheckTime := m.CompactHashCheckTime', compactorMode := m.AutoCompactionMode', metrics := m.Metrics'
    peerTLS := m.PeerTLSInfo' }

/-- **Our start code's configuration is one of them.** -/
theorem memberCfg_at (c : server.Config) (lg cluster : Loc) (pu cu : GoSlice) (fg : GoInterface) :
    memberCfg c lg cluster pu cu fg = memberCfgAt c lg (.ofMember c) cluster c.Token' pu cu fg := rfl

theorem SrvCfgOpts.ofMember_ok (c : server.Config) : (SrvCfgOpts.ofMember c).Ok c where
  noDiscovery := discoveryZero_len
  noTLS := ⟨rfl, rfl⟩
  mode := fun h => ite_eq_right h
  noTLSN := ⟨rfl, rfl, rfl, rfl, rfl⟩

end pure

end etcd_dist
end EtcdGrove
end Perennial
