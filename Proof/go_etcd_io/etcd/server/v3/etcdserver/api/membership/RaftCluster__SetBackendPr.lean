module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustCreateBackendBuckets

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Agreement on the selected buckets and preservation of all other buckets
give the same raw map, so any installed writer predicate is preserved. -/
theorem backend.rbUpdS_refl (Pr : GMap GoString backend.BktData → IProp GF)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) :
    ⊢ backend.rbUpdS Pr S r r := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %hoff HPr
  have heq : v1 = v0 := by
    apply GMap.ext
    intro n
    by_cases hs : S n
    · exact (h1 n hs).trans (h0 n hs).symm
    · exact hoff n hs
  subst v1
  imodintro
  iexact HPr

/-- Snapshot installation preserves the cluster's URL map and the backend's
writer predicate. The image already contains all three membership buckets. -/
abbrev membership.RaftCluster.SetBackend.specPr : Prop :=
  ∀ (c oldbe mbl lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData)
    (U : w64 → Option (List GoString)) (Pr : GMap GoString backend.BktData → IProp GF),
  (∀ n, membership.clusterBkts n → S n) →
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      clusterBeOnU c oldbe U ∗ ⌜lg ≠ null⌝ ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"be" mbl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"lg" mbl ↦□ lg ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB qo ∗ backend.wbTok d.γB ∗
      backend.rbPart d.γB S r ∗
      ⌜(r.lookup go!"members").isSome ∧ (r.lookup go!"members_removed").isSome ∧
        (r.lookup go!"cluster").isSome⌝ }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"SetBackend"))
      (Val #(clusterBkIface mbl)))
  {{ RET #(); clusterBeOnU c d.be U ∗ backend.bOpen d.γB qo ∗ backend.rbOwnIn d.γB S r }}

theorem membership.RaftCluster.SetBackend.wp_proofPr
    (hMC : schema.membershipBackend.MustCreateBackendBuckets.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.SetBackend.specPr (GF := GF) (hG := hG) := by
  intro c oldbe mbl lg d W Pk qo S r U Pr hS hm hmr hc
  wp_start as ⟨Hcb, %Hlg, #Hbe, #Hlgf, #HB, Ho, Hwb, Hrb, %Hr⟩
  obtain ⟨hrm, hrmr, hrc⟩ := Hr
  iunfold clusterBeOnU at Hcb
  icases Hcb with ⟨Hcb, Hva⟩
  iunfold clusterBeField at Hcb
  icases Hcb with ⟨%mbl0, %lg0, %Hlg0, Hfld, -, -⟩
  wp_auto
  wp_apply (hMC mbl d W Pk qo S r Pr hS hm hmr hc hrm hrmr hrc) $$ [$Hpkg2 $Hbe $HB $Ho $Hwb $Hrb]
    as ⟨Ho, Hrb⟩
  · iapply backend.rbUpdS_refl
  (try wp_auto)
  iapply HΦ
  iframe Ho Hrb
  iunfold clusterBeOnU
  iframe Hva
  iunfold clusterBeField
  iexists mbl, lg
  iframe Hfld Hbe Hlgf
  ipureintro; exact Hlg

end proof

end EtcdGrove
end Perennial
