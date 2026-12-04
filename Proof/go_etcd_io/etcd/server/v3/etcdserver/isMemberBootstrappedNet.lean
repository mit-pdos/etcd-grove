/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/isMemberBootstrappedNet.lean` (#85 imb leg P4, 2026-12-04):
over `getRemotePeerURLs` (each URL a remote member's peer URL, `remotePeerURLsOf_mem`), `getClusterFromRemotePeers`
(PENDING: its decode and read specs), the owned cluster's `MemberByName` and the remote cluster's owned `Member`.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.isMemberBootstrappedNet
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getRemotePeerURLs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberByName
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberOwned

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

set_option maxHeartbeats 1000000 in
theorem isMemberBootstrapped.wp_proofNet
    (hRemote : getRemotePeerURLs.spec (GF := GF) (hG := hG))
    (hGCRP : getClusterFromRemotePeers.spec (GF := GF) (hG := hG))
    (hMBN : membership.RaftCluster.MemberByName.spec (GF := GF) (hG := hG))
    (hMember : membership.RaftCluster.Member.specOwned (GF := GF) (hG := hG)) :
    isMemberBootstrapped.specNet (GF := GF) (hG := hG) := by
  intro lg cl name H prt ti tmo q ms mem huniq hname Hprt Hti Hsz Hbound Hurl
  obtain ⟨k, mm, hk, hkn⟩ := hname
  wp_start as ⟨#Hlg, #HRT, #Hprotos, Hmu, Hmem⟩
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_auto
  wp_apply (hRemote cl name q ms mem Hsz Hbound) $$ [Hmu Hmem] as %sl ⟨Hmu, Hmem, %vs, %us, Hus, %Hvs⟩
  · iframe #; iframe
  obtain ⟨Hvals, Hperm, -⟩ := Hvs
  imod ownSlice_persist $$ Hus with #Hus
  have Hus' : ∀ u ∈ us, ∃ k mm, mem !! k = some mm ∧ mm.name ≠ name ∧ u ∈ mm.peerURLs :=
    fun u hu => remotePeerURLsOf_mem Hvals (Hperm.mem_iff.1 hu)
  wp_apply (hGCRP H lg sl us tmo prt ti Hprt Hti (fun u hu => by
      obtain ⟨k', mm', h1, h2, h3⟩ := Hus' u hu
      exact Hurl k' mm' u h1 h2 h3)) $$ [] as %rcl %err Hres
  · iframe #
    imodintro
    iintro %a %Ha
    iapply Hprotos
    ipureintro
    exact Hus' _ Ha
  icases Hres with (%Herr | ⟨⟨%Herr, %Hrcl⟩, %cid, %rms, %rmem, Hrc⟩)
  · -- no remote cluster: `false`
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe
  subst Herr
  wp_auto
  wp_apply (hMBN cl q ms mem name k mm huniq hk hkn) $$ [Hmu Hmem] as %mc ⟨Hmu, Hmem, Hmc⟩
  · iframe #; iframe
  iunfold membership.memberIs at Hmc
  icases Hmc with ⟨%Hmcnn, %pu, %cu, %il, %nm, %pus, %cus, Hmid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  wp_auto
  iunfold membership.clusterOwned at Hrc
  icases Hrc with ⟨%lgc, %rp, %dp, Hclg, #Hlgc, Hlid, Hcid, Hbe, Hrmu, Hver, Hrmem, Hrf, Hrm, Hdg,
    Hdgv, Hml, Hvc⟩
  wp_apply (hMember rcl 1 rms rmem mm.id) $$ [Hrmu Hrmem] as %m ⟨Hrmu, Hrmem, Hm⟩
  · iframe #; iframe
  icases Hm with (⟨%Hmn, -⟩ | ⟨%mm', -, Hm⟩)
  · subst Hmn
    wp_auto
    iapply HΦ
    iframe
  iunfold membership.memberIs at Hm
  icases Hm with ⟨%Hmnn, %pu', %cu', %il', %nm', %pus', %cus', Hmid', Hpu', Hil', Hnm', Hcu', Hpus', Hcus'⟩
  (try wp_auto)
  rw [decide_eq_false Hmnn]
  wp_auto
  by_cases hc : sint.Z (W64 0) < sint.Z cu'.len
  · rw [decide_eq_true hc]
    wp_auto
    iapply HΦ
    iframe
  · rw [decide_eq_false hc]
    wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
