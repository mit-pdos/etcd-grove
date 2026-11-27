/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Transport__getPeerVersion.lean`
(added by etcd-io/etcd#22261, pr-nocrash 2026-11-27): `peerVersions.Load(id)` and, when found, its
type assertion to `*semver.Version` (the stored values are: `trPeerVers`), over `sync.Map.Load`'s
spec (the trust boundary).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__getPeerVersion
public import Spec.sync.Map__Load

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

theorem rafthttp.Transport.getPeerVersion.wp_proof
    (hLoad : sync.Map.Load.spec (GF := GF) (hG := hG)) :
    rafthttp.Transport.getPeerVersion.spec (GF := GF) (hG := hG) := by
  intro t id
  wp_start as #Hpv
  wp_auto
  iunfold trPeerVers at Hpv
  wp_apply hLoad _ _ _ ⟨_, id, inferInstance, rfl⟩ $$ [] as %v %ok Hv
  · iexact Hpv
  cases ok
  · wp_auto
    iapply HΦ
    iunfold peerVerOk
    ileft; ipureintro; rfl
  · simp only [↓reduceIte]
    icases Hv with #Hv
    iunfold peerVerVal at Hv
    icases Hv with ⟨%p, %Hp, #Hp⟩
    subst Hp
    wp_auto
    iapply HΦ
    iexact Hp

end proof

end EtcdGrove
end Perennial
