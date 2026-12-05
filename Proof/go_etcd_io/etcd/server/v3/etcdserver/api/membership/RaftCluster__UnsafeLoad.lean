/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__UnsafeLoad.lean`.
Lean-first (no Rocq counterpart); recover-proof, 2026-12-04: the cluster buckets' idle part split into the
members' and `cluster`'s (with their claim tokens), a reader slot borrowed from the pool with the thread token
for each `cluster` read (a later credit for the borrow's later), the members read over the pool, the records
whole members of the image (`membersReadT_memAt`), its removed map empty (`clusterImageOk_removed`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UnsafeLoad
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__ClusterVersionFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__DowngradeInfoFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustReadMembersFromBackend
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
theorem membership.RaftCluster.UnsafeLoad.wp_proof
    (hCV : schema.membershipBackend.ClusterVersionFromBackend.spec (GF := GF) (hG := hG))
    (hMR : schema.membershipBackend.MustReadMembersFromBackend.spec (GF := GF) (hG := hG))
    (hDI : schema.membershipBackend.DowngradeInfoFromBackend.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.UnsafeLoad.spec (GF := GF) (hG := hG) := by
  intro c d W Pk r mem' mp0 rp0 vp0 dp0 Himg Hcl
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
  have h1 : 1 ≤ backend.rdPoolN + backend.authRdN - 1 - 1 := by
    unfold backend.authRdN backend.rdPoolN; omega
  have hcb : (membership.clusterBkts : GoString → Prop) =
      fun n => membership.memberBkts n ∨ n = go!"cluster" := rfl
  rw [hcb]
  wp_start as ⟨HclBe, #HB, Hpool, Htt, HRB, HTok, Hmf, Hrf, Hvf, Hdf⟩
  iunfold clusterBeField at HclBe
  icases HclBe with ⟨%mbl, %lg, %Hlgnn, Hbef, #Hmbe, #Hmlg⟩
  icases (backend.rbOwnIn_split (GF := GF) d.γB membership.memberBkts (· = go!"cluster") r hd).1 $$ HRB
    with ⟨HRBm, HRBc⟩
  icases (backend.rbClaimToks_split (GF := GF) d.γB d.P membership.memberBkts (· = go!"cluster") hd).1
    $$ HTok with ⟨HTokm, HTokc⟩
  wp_auto_lc 2
  -- `c.be.ClusterVersionFromBackend()`: a reader slot and an open share from the pool
  iunfold backend.bkRPool at Hpool
  icases Hpool with ⟨#Hrp, Hsh⟩
  icases (backend.bigSepL_replicate_pred _ _ h1).1 $$ Hsh with ⟨Hsh, Hb1⟩
  imod backend.rdTok_borrow d.γB d.P d.be ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hrp $Htt] with ⟨Hrd, Hloan⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hrd with Hrd
  wp_apply (hCV mbl d.γB d.P W Pk d.be backend.rdOpen r hRB Hcl hparse) $$ [Hb1 Hrd HRBc HTokc]
    as %v ⟨Hb1, Hrd, HRBc, HTokc, Hv⟩
  · iframe #; iframe
  imod backend.rdTok_giveBack d.γB d.P d.be ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hloan $Hrd] with Htt
  ihave Hpool : backend.bkRPool (GF := GF) d.γB d.P d.be $$ [Hsh Hb1]
  · iunfold backend.bkRPool
    iframe Hrp
    iapply (backend.bigSepL_replicate_pred _ _ h1).2
    iframe
  (try wp_auto)
  -- `c.members, c.removed = c.be.MustReadMembersFromBackend()`
  wp_apply (hMR mbl lg d W Pk r (membership.clusterImageOk_membersDecode r mem' Himg))
    $$ [Hpool Htt HRBm] as %mp %rp ⟨Hpool, Htt, HRBm, Hmr, Hrm⟩
  · iframe #; iframe
    ipureintro; exact Hlgnn
  ihave Hrm : rp ↦$ (∅ : GMap w64 Bool) $$ [Hrm]
  · rw [← hrm]; iexact Hrm
  imod membership.membersReadT_memAt mp r mem' Himg $$ Hmr with ⟨%ml, Hml, %Hdom, Hmems⟩
  (try wp_auto)
  -- `c.downgradeInfo = c.be.DowngradeInfoFromBackend()`
  iapply wp_fupd
  iunfold backend.bkRPool at Hpool
  icases Hpool with ⟨#Hrp, Hsh⟩
  icases (backend.bigSepL_replicate_pred _ _ h1).1 $$ Hsh with ⟨Hsh, Hb1⟩
  imod backend.rdTok_borrow d.γB d.P d.be ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hrp $Htt] with ⟨Hrd, Hloan⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 Hrd with Hrd
  wp_apply (hDI mbl d.γB d.P W Pk d.be backend.rdOpen r hRB Hcl hdg) $$ [Hb1 Hrd HRBc HTokc]
    as ⟨Hb1, Hrd, HRBc, HTokc⟩
  · iframe #; iframe
  imod backend.rdTok_giveBack d.γB d.P d.be ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hloan $Hrd] with Htt
  ihave Hpool : backend.bkRPool (GF := GF) d.γB d.P d.be $$ [Hsh Hb1]
  · iunfold backend.bkRPool
    iframe Hrp
    iapply (backend.bigSepL_replicate_pred _ _ h1).2
    iframe
  (try wp_auto)
  try imodintro
  iapply HΦ
  isplitl [Hbef]
  · iunfold clusterBeField
    iexists mbl, lg
    iframe Hbef
    iframe #
    ipureintro; exact Hlgnn
  iframe Hpool Htt
  isplitl [HRBm HRBc]
  · iapply (backend.rbOwnIn_split (GF := GF) d.γB membership.memberBkts (· = go!"cluster") r hd).2
    iframe
  isplitl [HTokm HTokc]
  · iapply (backend.rbClaimToks_split (GF := GF) d.γB d.P membership.memberBkts (· = go!"cluster") hd).2
    iframe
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
