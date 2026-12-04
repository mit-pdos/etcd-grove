/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__DowngradeInfo.lean`, over the
cluster's `DowngradeInfo` (#85, 2026-12-04). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__DowngradeInfo
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__DowngradeInfo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.DowngradeInfo.wp_proof
    (hDI : membership.RaftCluster.DowngradeInfo.spec (GF := GF) (hG := hG)) :
    EtcdServer.DowngradeInfo.spec (GF := GF) (hG := hG) := by
  intro s cl
  wp_start as ⟨#Hcl, #Hrc⟩
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_auto
  wp_apply hDI cl as %d Hd
  · iframe #
  (try wp_auto)
  iapply HΦ
  iexact Hd

end proof

end EtcdGrove
end Perennial
