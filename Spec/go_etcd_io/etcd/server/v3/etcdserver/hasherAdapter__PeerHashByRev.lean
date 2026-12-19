/-
`hasherAdapter.PeerHashByRev(rev)` (`corrupt.go:79-81`): `h.EtcdServer.getPeerHashKVs(rev)`.
Lean-first (#99).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getPeerHashKVs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `h.PeerHashByRev(rev)`: `EtcdServer.getPeerHashKVs.spec` of the adapter's server `h.EtcdServer`. -/
abbrev hasherAdapter.PeerHashByRev.spec : Prop :=
  ∀ (h : hasherAdapter) (cl lg : Loc) (U : w64 → Option (List GoString)) (cid me et tm : w64)
    (rt : GoInterface) (Hk : w64 → HkvAns GF) (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvClusterAddr h.EtcdServer' ↦□ cl ∗ membership.isRaftClusterU cl U ∗ membership.clusterCid cl cid ∗
      srvMemberIDAddr h.EtcdServer' ↦□ me ∗
      srvLgAddr h.EtcdServer' ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader h.EtcdServer' ∗
      structFieldRef EtcdServer go!"peerRt" h.EtcdServer' ↦□ rt ∗ transport.peerRtOk rt ∗
      srvCfgFieldAddr h.EtcdServer' go!"ElectionTicks" ↦□ et ∗
      srvCfgFieldAddr h.EtcdServer' go!"TickMs" ↦□ tm ∗
      hkvPeersOk U me Hk }}
    (App (Val (h @!! hasherAdapter.ty @!! go!"PeerHashByRev")) (Val #rev))
  {{ (sl : GoSlice), RET #sl; srvLgReader h.EtcdServer' ∗
      ∃ ls : List Loc, sl ↦* ls ∗ [∗list] l ∈ ls, hkvPeerEntry U me Hk rev l }}

end spec

end EtcdGrove
end Perennial
