/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/buildConfStateFromV3store.lean` (bootstrap restart S1,
2026-11-29). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.confStateFromMembers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MembersReadPersist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem buildConfStateFromV3store.wp_proof
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hMR : schema.membershipBackend.MustReadMembersFromBackend.spec (GF := GF) (hG := hG)) :
    buildConfStateFromV3store.spec (GF := GF) (hG := hG) := by
  intro lg d W Pk Pr bk hdec hm hmr
  wp_start as ⟨%hlg, #HB, Hpl, Htk, #Hnc, Hrb⟩
  ihave #Psch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hNMB as %mbl ⟨#Hmblg, #Hmblb⟩
  (try wp_auto)
  wp_apply (hMR mbl lg d W Pk Pr bk hdec hm hmr) $$ [Hpl Htk Hrb] as %mp %rp ⟨Hpl, Htk, Hrb, Hmr, -⟩
  · iframe #; iframe; ipureintro; exact hlg
  ihave Hmr := membership.membersReadT_read mp bk $$ Hmr
  imod membersRead_persist mp bk $$ Hmr with ⟨%ml, Hmp, %hdom, #Hmembers⟩
  (try wp_auto)
  wp_apply confStateFromMembers.wp_proof mp ml (DFrac.own 1) id (membership.learnerOfBk bk)
    $$ [$Hmp $Hmembers] as %cs ⟨-, %keys, %hk, Hv, Hl⟩
  obtain ⟨hkeys, hnodup, hshape⟩ := hk
  (try wp_auto)
  iapply HΦ
  iframe Hpl Htk Hrb
  iexists keys
  simp only [List.map_id]
  iframe Hv Hl
  ipureintro
  refine ⟨fun k => (hkeys k).trans (by rw [hdom k]), hnodup, hshape⟩

end proof

end EtcdGrove
end Perennial
