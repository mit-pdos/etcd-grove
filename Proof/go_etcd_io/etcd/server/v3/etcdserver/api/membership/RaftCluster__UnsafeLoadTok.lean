/-
Lean-first (no Rocq counterpart). Proof of
`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__UnsafeLoadTok.lean` (d4 M1 recF,
2026-12-11): `RaftCluster__UnsafeLoad.lean`'s proof on the caller's reader slot and open share (`rdTok`,
`bOpen`): no borrow from the pool; the members read by `MustReadMembersFromBackend.specTok`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UnsafeLoadTok
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__ClusterVersionFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__DowngradeInfoFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustReadMembersFromBackendTok
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RecoverLoad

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

set_option maxHeartbeats 1000000 in
theorem membership.RaftCluster.UnsafeLoad.wp_proofTok
    (hCV : schema.membershipBackend.ClusterVersionFromBackend.spec (GF := GF) (hG := hG))
    (hMR : schema.membershipBackend.MustReadMembersFromBackend.specTok (GF := GF) (hG := hG))
    (hDI : schema.membershipBackend.DowngradeInfoFromBackend.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.UnsafeLoad.specTok (GF := GF) (hG := hG) := by
  intro c d W Pk Pr r mem' mp0 rp0 vp0 dp0 qo Himg Hcl Hm1 Hm2
  have Himg0 := Himg
  obtain ⟨-, -, hI3, hI4, hI5⟩ := Himg0
  have hRB : d.P.RB go!"cluster" = true := by
    show decide (go!"cluster" ∈ mvcc.restBuckets) = true; decide
  have hparse : ∀ s, (backend.bktOf r go!"cluster").lookup go!"clusterVersion" = some s →
      (semver.parse s).isSome = true := fun s hs => (apply.clusterVersion_load (hI4 s hs)).1
  have hrm : membership.removedMap ((r.lookup go!"members_removed").getD ∅) = ∅ := by
    apply GMap.map_eq
    intro id
    show (if (((r.lookup go!"members_removed").getD ∅).lookup (apply.memberKey id)).isSome then some true
      else none) = (∅ : GMap w64 Bool) !! id
    rw [hI3 (apply.memberKey id)]; rfl
  have hdg : (backend.bktOf r go!"cluster").lookup go!"downgrade" = none := hI5
  have hd : ∀ n, membership.memberBkts n → n = go!"cluster" → False := by
    intro n h1 h2
    subst h2
    unfold membership.memberBkts at h1
    rcases h1 with h | h <;> exact absurd h (by decide)
  have hcb : (membership.clusterBkts : GoString → Prop) =
      fun n => membership.memberBkts n ∨ n = go!"cluster" := rfl
  rw [hcb]
  wp_start as ⟨HclBe, #HB, Hrd, Ho, HRB, HTokc, #Hnc, Hmf, Hrf, Hvf, Hdf⟩
  iunfold clusterBeField at HclBe
  icases HclBe with ⟨%mbl, %lg, %Hlgnn, Hbef, #Hmbe, #Hmlg⟩
  icases (backend.rbOwnIn_split (GF := GF) d.γB membership.memberBkts (· = go!"cluster") r hd).1 $$ HRB
    with ⟨HRBm, HRBc⟩
  (try wp_auto)
  -- `c.be.ClusterVersionFromBackend()`: the caller's reader slot and open share
  wp_apply (hCV mbl d.γB d.P W Pk Pr d.be qo r hRB Hcl hparse) $$ [Ho Hrd HRBc HTokc]
    as %v ⟨Ho, Hrd, HRBc, HTokc, Hv⟩
  · iframe #; iframe
  (try wp_auto)
  -- `c.members, c.removed = c.be.MustReadMembersFromBackend()`
  wp_apply (hMR mbl lg d W Pk Pr r qo (membership.clusterImageOk_membersDecode r mem' Himg) Hm1 Hm2)
    $$ [Hrd Ho HRBm] as %mp %rp ⟨Hrd, Ho, HRBm, Hmr, Hrm⟩
  · iframe #; iframe
    ipureintro; exact Hlgnn
  ihave Hrm : rp ↦$ (∅ : GMap w64 Bool) $$ [Hrm]
  · rw [← hrm]; iexact Hrm
  imod membership.membersReadT_memAt mp r mem' Himg $$ Hmr with ⟨%ml, Hml, %Hdom, Hmems⟩
  (try wp_auto)
  -- `c.downgradeInfo = c.be.DowngradeInfoFromBackend()`
  wp_apply (hDI mbl d.γB d.P W Pk Pr d.be qo r hRB Hcl hdg) $$ [Ho Hrd HRBc HTokc]
    as ⟨Ho, Hrd, HRBc, HTokc⟩
  · iframe #; iframe
  (try wp_auto)
  iapply HΦ
  isplitl [Hbef]
  · iunfold clusterBeField
    iexists mbl, lg
    iframe Hbef
    iframe #
    ipureintro; exact Hlgnn
  iframe Hrd Ho
  isplitl [HRBm HRBc]
  · iapply (backend.rbOwnIn_split (GF := GF) d.γB membership.memberBkts (· = go!"cluster") r hd).2
    iframe
  isplitl [HTokc]
  · iexact HTokc
  isplitl [Hmf Hml Hmems]
  · iexists ml
    iunfold membership.memAt
    iexists mp
    iframe Hmf Hml Hmems
    ipureintro; exact Hdom
  isplitl [Hrf Hrm]
  · iexists rp
    iframe
  isplitl [Hvf Hv]
  · iexists v
    iframe
  iframe

end proof

end EtcdGrove
end Perennial
