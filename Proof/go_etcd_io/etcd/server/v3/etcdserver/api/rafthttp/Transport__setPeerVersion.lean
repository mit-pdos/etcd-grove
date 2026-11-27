/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Transport__setPeerVersion.lean`,
over `sync.Map.Store`'s spec. Lean-first.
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
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  iunfold peerVersionsOk at Hpv
  wp_apply hStore _ _ go_etcd_io.etcd.client.pkg.v3.types.ID.ty id _
      (by exact go.IsUnderlying.is_underlying) $$ []
  · iframe #
    imodintro
    iunfold peerVerP
    iexists v
    iframe #
    ipureintro; rfl
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
