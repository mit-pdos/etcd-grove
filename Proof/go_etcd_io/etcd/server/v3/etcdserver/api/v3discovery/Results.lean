/-
**The discovery package's results**: every proof of `v3discovery` instantiated with its callees' results (the client's from
`client/v3/Link.lean`), up to `JoinCluster`. Written by hand, not by `etc/gen-link.py`: a callee that no Link this module
imports has is its `wp_proof`. Lean-first (discovery, 2026-12-28).

`wp_JoinCluster` takes, in its precondition, `discServes`: that a client `New` makes of the service's endpoints is one of its
KV (`isKvW` and `kvWatcherW`, the contracts of a client across machines). A theorem about a deployment with a discovery
cluster discharges it from that cluster's.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.newDiscovery
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getClusterKeyPrefix
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getClusterSizeKey
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getClusterSize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getMemberKeyPrefix
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Len
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Less
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Swap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__exist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__add
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getClusterMembers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__logAndBackoffForRetry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getMemberKey
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__checkCluster
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__waitPeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__getPeerURLs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__getInitClusterStr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__getCluster
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__close
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.GetCluster
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__registerSelf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__joinCluster
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.JoinCluster
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__checkClusterRetry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__registerSelfRetry
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.WithPrefix
public import Proof.go_etcd_io.etcd.client.v3.WithRev
public import Proof.go_etcd_io.etcd.client.v3.getPrefix
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.parse
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.NewURLsLinked
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Proof.strconv.FormatUint
public import Proof.context.Link
public import Proof.context.WithTimeoutBackgroundMd
public import Proof.go_uber_org.zap.Logger__With
public import Proof.path.Join
public import Proof.path.Clean
public import Proof.path.lazybuf__index
public import Proof.path.lazybuf__append
public import Proof.path.lazybuf__string
public import Proof.strings.ContainsRune
public import Proof.sort.Sort
public import Proof.github_com.jonboulle.clockwork.NewRealClock
public import Proof.github_com.jonboulle.clockwork.realClock__Now
public import Proof.github_com.jonboulle.clockwork.realClock__After
public import Proof.github_com.jonboulle.clockwork.realClock__Sleep
public import Perennial.Proof.time.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.errors.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]
variable [cl_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `newDiscovery` -/
theorem wp_newDiscovery : newDiscovery.spec (GF := GF) (hG := hG) :=
  newDiscovery.wp_proof
    client.zap.wp_NewNop
    client.zap.wp_String
    _root_.Perennial.strings.wp_Join
    EtcdGrove.zap.Logger.With.wp_proof
    client.v3.clientv3.wp_NewClientConfig
    client.v3.clientv3.wp_NewN
    (EtcdGrove.clockwork.NewRealClock.wp_proof (EtcdGrove.clockwork.realClock.Now.wp_proof _root_.Perennial.time.wp_Now) (EtcdGrove.clockwork.realClock.After.wp_proof _root_.Perennial.time.wp_After) (EtcdGrove.clockwork.realClock.Sleep.wp_proof _root_.Perennial.time.wp_Sleep))

/-- `getClusterKeyPrefix` -/
theorem wp_getClusterKeyPrefix : getClusterKeyPrefix.spec (GF := GF) (hG := hG) :=
  getClusterKeyPrefix.wp_proof
    (EtcdGrove.path.Join.wp_proof (EtcdGrove.path.Clean.wp_proof EtcdGrove.path.lazybuf.index.wp_proof EtcdGrove.path.lazybuf.append.wp_proof EtcdGrove.path.lazybuf.string.wp_proof))

/-- `getClusterSizeKey` -/
theorem wp_getClusterSizeKey : getClusterSizeKey.spec (GF := GF) (hG := hG) :=
  getClusterSizeKey.wp_proof
    (EtcdGrove.path.Join.wp_proof (EtcdGrove.path.Clean.wp_proof EtcdGrove.path.lazybuf.index.wp_proof EtcdGrove.path.lazybuf.append.wp_proof EtcdGrove.path.lazybuf.string.wp_proof))
    wp_getClusterKeyPrefix

/-- `discovery__getClusterSize` -/
theorem discovery.wp_getClusterSize : discovery.getClusterSize.spec (GF := GF) (hG := hG) :=
  discovery.getClusterSize.wp_proof
    context.WithTimeoutBackgroundMd.wp_proof
    context.wp_ErrAny
    rpctypesEtcdError_asTarget
    client.v3.kv.wp_Get
    _root_.Perennial.strconv.wp_ParseInt
    client.zap.Logger.wp_Warn
    client.zap.wp_String
    client.zap.wp_Error
    wp_getClusterSizeKey

/-- `getMemberKeyPrefix` -/
theorem wp_getMemberKeyPrefix : getMemberKeyPrefix.spec (GF := GF) (hG := hG) :=
  getMemberKeyPrefix.wp_proof
    (EtcdGrove.path.Join.wp_proof (EtcdGrove.path.Clean.wp_proof EtcdGrove.path.lazybuf.index.wp_proof EtcdGrove.path.lazybuf.append.wp_proof EtcdGrove.path.lazybuf.string.wp_proof))
    wp_getClusterKeyPrefix

/-- `clusterInfo__Len` -/
theorem clusterInfo.wp_Len : clusterInfo.Len.spec (GF := GF) (hG := hG) :=
  clusterInfo.Len.wp_proof

/-- `clusterInfo__Less` -/
theorem clusterInfo.wp_Less : clusterInfo.Less.spec (GF := GF) (hG := hG) :=
  clusterInfo.Less.wp_proof

/-- `clusterInfo__Swap` -/
theorem clusterInfo.wp_Swap : clusterInfo.Swap.spec (GF := GF) (hG := hG) :=
  clusterInfo.Swap.wp_proof

/-- `clusterInfo__exist` -/
theorem clusterInfo.wp_exist : clusterInfo.exist.spec (GF := GF) (hG := hG) :=
  clusterInfo.exist.wp_proof

/-- `clusterInfo__add` -/
theorem clusterInfo.wp_add : clusterInfo.add.spec (GF := GF) (hG := hG) :=
  clusterInfo.add.wp_proof
    EtcdGrove.sort.«Sort».wp_proof
    (EtcdGrove.strings.ContainsRune.wp_proof _root_.Perennial.strings.wp_IndexRune)
    _root_.Perennial.strings.wp_HasPrefix
    _root_.Perennial.errors.wp_New
    wp_getMemberKeyPrefix
    clusterInfo.wp_Len
    clusterInfo.wp_Less
    clusterInfo.wp_Swap
    clusterInfo.wp_exist

/-- `discovery__getClusterMembers` -/
theorem discovery.wp_getClusterMembers : discovery.getClusterMembers.spec (GF := GF) (hG := hG) :=
  discovery.getClusterMembers.wp_proof
    context.WithTimeoutBackgroundMd.wp_proof
    context.wp_ErrAny
    rpctypesEtcdError_asTarget
    client.v3.kv.wp_Get
    (EtcdGrove.WithPrefix.wp_proof EtcdGrove.getPrefix.wp_proof)
    client.zap.wp_Error
    wp_getMemberKeyPrefix
    _root_.Perennial.strings.wp_TrimSpace
    clusterInfo.wp_add
    client.zap.Logger.wp_Warn
    client.zap.Logger.wp_Info
    client.zap.wp_String

/-- `discovery__logAndBackoffForRetry` -/
theorem discovery.wp_logAndBackoffForRetry : discovery.logAndBackoffForRetry.spec (GF := GF) (hG := hG) :=
  discovery.logAndBackoffForRetry.wp_proof
    client.zap.Logger.wp_Warn
    client.zap.wp_String
    client.zap.wp_Duration

/-- `getMemberKey` -/
theorem wp_getMemberKey : getMemberKey.spec (GF := GF) (hG := hG) :=
  getMemberKey.wp_proof
    (EtcdGrove.path.Join.wp_proof (EtcdGrove.path.Clean.wp_proof EtcdGrove.path.lazybuf.index.wp_proof EtcdGrove.path.lazybuf.append.wp_proof EtcdGrove.path.lazybuf.string.wp_proof))
    wp_getMemberKeyPrefix

/-- `discovery__checkCluster` -/
theorem discovery.wp_checkCluster : discovery.checkCluster.spec (GF := GF) (hG := hG) :=
  discovery.checkCluster.wp_proof
    discovery.wp_getClusterSize
    discovery.wp_getClusterMembers
    discovery.wp_logAndBackoffForRetry
    wp_getMemberKey
    (EtcdGrove.types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    client.errors.wp_IsStatusErr

/-- `discovery__waitPeers` -/
theorem discovery.wp_waitPeers : discovery.waitPeers.spec (GF := GF) (hG := hG) :=
  discovery.waitPeers.wp_proof
    (EtcdGrove.WithPrefix.wp_proof EtcdGrove.getPrefix.wp_proof)
    EtcdGrove.WithRev.wp_proof
    wp_getMemberKeyPrefix
    clusterInfo.wp_Len
    client.zap.wp_Int'
    _root_.Perennial.strings.wp_TrimSpace
    clusterInfo.wp_add
    client.zap.Logger.wp_Warn
    client.zap.Logger.wp_Info
    client.zap.wp_String

/-- `clusterInfo__getPeerURLs` -/
theorem clusterInfo.wp_getPeerURLs : clusterInfo.getPeerURLs.spec (GF := GF) (hG := hG) :=
  clusterInfo.getPeerURLs.wp_proof

/-- `clusterInfo__getInitClusterStr` -/
theorem clusterInfo.wp_getInitClusterStr : clusterInfo.getInitClusterStr.spec (GF := GF) (hG := hG) :=
  clusterInfo.getInitClusterStr.wp_proof
    _root_.Perennial.strings.wp_Join
    (EtcdGrove.types.NewURLsMap.wp_proof (EtcdGrove.types.parse.wp_proof _root_.Perennial.strings.wp_IndexAny _root_.Perennial.strings.wp_Index) EtcdGrove.types.NewURLs.wp_linked)
    clusterInfo.wp_getPeerURLs

/-- `discovery__getCluster` -/
theorem discovery.wp_getCluster : discovery.getCluster.spec (GF := GF) (hG := hG) :=
  discovery.getCluster.wp_proof
    discovery.wp_checkCluster
    discovery.wp_waitPeers
    clusterInfo.wp_Len
    clusterInfo.wp_getInitClusterStr
    client.errors.wp_IsStatusErr

/-- `discovery__close` -/
theorem discovery.wp_close : discovery.close.spec (GF := GF) (hG := hG) :=
  discovery.close.wp_proof
    client.v3.Client.wp_Close

/-- `GetCluster` -/
theorem wp_GetCluster : GetCluster.spec (GF := GF) (hG := hG) :=
  GetCluster.wp_proof
    wp_newDiscovery
    discovery.wp_getCluster
    discovery.wp_close
    client.zap.wp_String
    client.zap.wp_Error
    client.zap.Logger.wp_Info
    client.zap.Logger.wp_Error

/-- `discovery__registerSelf` -/
theorem discovery.wp_registerSelf : discovery.registerSelf.spec (GF := GF) (hG := hG) :=
  discovery.registerSelf.wp_proof
    context.WithTimeoutBackgroundMd.wp_proof
    context.wp_ErrAny
    rpctypesEtcdError_asTarget
    client.v3.kv.wp_Put
    client.zap.wp_Error
    client.zap.wp_String
    client.zap.Logger.wp_Warn
    client.zap.Logger.wp_Info
    discovery.wp_logAndBackoffForRetry
    wp_getMemberKey
    (EtcdGrove.types.ID.String.wp_proof strconv.FormatUint.wp_proof)

/-- `discovery__joinCluster` -/
theorem discovery.wp_joinCluster : discovery.joinCluster.spec (GF := GF) (hG := hG) :=
  discovery.joinCluster.wp_proof
    discovery.wp_checkCluster
    discovery.wp_registerSelf
    discovery.wp_waitPeers
    clusterInfo.wp_Len
    clusterInfo.wp_getInitClusterStr

/-- `JoinCluster` -/
theorem wp_JoinCluster : JoinCluster.spec (GF := GF) (hG := hG) :=
  JoinCluster.wp_proof
    wp_newDiscovery
    discovery.wp_joinCluster
    discovery.wp_close
    client.zap.wp_String
    client.zap.wp_Error
    client.zap.Logger.wp_Info
    client.zap.Logger.wp_Error

/-- `discovery__checkClusterRetry` -/
theorem discovery.wp_checkClusterRetry : discovery.checkClusterRetry.spec (GF := GF) (hG := hG) :=
  discovery.checkClusterRetry.wp_proof
    discovery.wp_checkCluster
    discovery.wp_logAndBackoffForRetry

/-- `discovery__registerSelfRetry` -/
theorem discovery.wp_registerSelfRetry : discovery.registerSelfRetry.spec (GF := GF) (hG := hG) :=
  discovery.registerSelfRetry.wp_proof
    discovery.wp_registerSelf
    discovery.wp_logAndBackoffForRetry

end results

#print axioms wp_JoinCluster
#print axioms wp_GetCluster

end v3discovery
end EtcdGrove
end Perennial
