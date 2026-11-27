/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Transport__setPeerVersion.lean`
(added by etcd-io/etcd#22261, pr-nocrash 2026-11-27): `peerVersions.Store(id, v)` of a peer version,
over `sync.Map.Store`'s spec (the trust boundary).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__setPeerVersion
public import Spec.sync.Map__Store

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.Transport.setPeerVersion.wp_proof
    (hStore : sync.Map.Store.spec (GF := GF) (hG := hG)) :
    rafthttp.Transport.setPeerVersion.spec (GF := GF) (hG := hG) := by
  intro t id v
  wp_start as ⟨#Hpv, #Hv⟩
  wp_auto
  iunfold trPeerVers at Hpv
  wp_apply hStore _ _ _ _ ⟨_, id, inferInstance, rfl⟩ $$ []
  · iframe Hpv
    imodintro
    iunfold peerVerVal
    iexists v
    iframe Hv
    ipureintro; rfl
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
