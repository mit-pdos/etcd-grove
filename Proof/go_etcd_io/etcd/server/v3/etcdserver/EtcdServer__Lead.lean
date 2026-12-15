/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Lead.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Lead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCall
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getLead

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

theorem EtcdServer.Lead.wp_proofAt (hG' : EtcdServer.getLead.specAt (GF := GF) (hG := hG)) :
    EtcdServer.Lead.specAt (GF := GF) (hG := hG) := by
  intro cl s id
  wp_start as #Hl
  (try wp_auto)
  wp_apply hG' cl s id as %v #Hseen
  · iexact Hl
  (try wp_auto)
  iapply HΦ
  iexact Hseen

theorem EtcdServer.Lead.wp_proof (hG' : EtcdServer.getLead.spec (GF := GF) (hG := hG)) :
    EtcdServer.Lead.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hl
  (try wp_auto)
  wp_apply hG' s as %v -
  · iexact Hl
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
