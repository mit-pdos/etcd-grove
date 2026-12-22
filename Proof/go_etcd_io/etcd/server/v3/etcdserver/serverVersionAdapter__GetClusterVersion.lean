/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/serverVersionAdapter__GetClusterVersion.lean`, over the cluster's `Version`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Version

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

theorem serverVersionAdapter.GetClusterVersion.wp_proof
    (hVer : membership.RaftCluster.Version.spec (GF := GF) (hG := hG)) :
    serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG) := by
  intro va s cl
  wp_start as ⟨#Hva, #Hcl, #Hrc⟩
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_auto
  wp_apply (hVer cl none) $$ [] as %v ⟨Hv, -, -, -⟩
  · iframe #; iunfold membership.rcVerTok; itrivial
  (try wp_auto)
  iapply HΦ
  icases Hv with (%h | ⟨-, %x, #Hx, %hx⟩)
  · ileft; ipureintro; exact h
  · iright; iexists x; iframe Hx; ipureintro; exact hx


end proof

end EtcdGrove
end Perennial
