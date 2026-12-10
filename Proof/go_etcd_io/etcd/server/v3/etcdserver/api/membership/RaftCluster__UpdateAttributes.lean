/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__UpdateAttributes.lean`
(cluster-writers, 2026-12-08). Under the cluster's mutex: the members map whole (the lock's half and the
apply thread's, `memAt_join`), the member `id` found (it is in `mem`, so the unknown-member panic and the
removed-member warning are not reached), its `Attributes` field replaced (its two fields joined into the
struct's points-to, stored, split again), with `shouldApplyV3` the backend's save of the member by the
caller's triple, and the map given back in two halves at the updated value.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UpdateAttributes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The member at `id` of the members map, borrowed, given back at any value (the map's values updated). -/
theorem membership.memMembers_acc (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM)
    (id : w64) (m : Loc) (h : ms !! id = some m) :
    ([∗map] k ↦ x ∈ ms, membership.memberAt (GF := GF) x q ((mem !! k).getD default)) ⊢
      membership.memberAt m q ((mem !! id).getD default) ∗
      ∀ mm' : apply.MemberM, membership.memberAt m q mm' -∗
        [∗map] k ↦ x ∈ ms, membership.memberAt x q (((GMap.insert id mm' mem) !! k).getD default) := by
  iintro H
  icases (BigSepM.bigSepM_delete (Φ := fun k x => membership.memberAt (GF := GF) x q
    ((mem !! k).getD default)) h).1 $$ H with ⟨Hm, H⟩
  iframe Hm
  iintro %mm' Hm'
  iapply (BigSepM.bigSepM_delete (Φ := fun k x => membership.memberAt (GF := GF) x q
    (((GMap.insert id mm' mem) !! k).getD default)) h).2
  isplitl [Hm']
  · rw [GMap.lookup_insert]
    simp only [Option.getD_some]
    iexact Hm'
  iapply BigSepM.bigSepM_mono (fun {k _} hk => by
    have hne : id ≠ k := fun he => by
      rw [Iris.Std.LawfulPartialMap.get?_delete_eq he] at hk; cases hk
    rw [GMap.lookup_insert_ne _ _ hne]) $$ H

/-- The keys of the two maps, a present key's value replaced. -/
theorem membership.memDom_set (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (id : w64)
    (m : Loc) (mm' : apply.MemberM) (h : membership.memDom ms mem) (hm : ms !! id = some m) :
    membership.memDom ms (GMap.insert id mm' mem) := by
  have h' := membership.memDom_insert ms mem id m mm' h
  rwa [GMap.insert_id _ _ _ hm] at h'

set_option maxHeartbeats 1000000 in
theorem membership.RaftCluster.UpdateAttributes.wp_proof :
    membership.RaftCluster.UpdateAttributes.spec (GF := GF) (hG := hG) := by
  intro c RM mem id mm attr cus v3 dqb bi Ps Qs hid HRM
  wp_start as ⟨#Hrc, Hcm, Hbe, #Hcus, Hd⟩
  iunfold membership.isRaftClusterG at Hrc
  iunfold membership.isRaftClusterGU at Hrc
  icases Hrc with ⟨%U, %γcv, #Hrc⟩
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInvG at Hinv
  icases Hinv with ⟨%ms', %mem', Hmem, %Hsz, %lid, %rp, %rm, #Hlid, Hrf, Hrm, HRMi, Hver, Hdg, %Hex⟩
  -- the members map whole: the lock's half and the apply thread's
  iunfold membership.clusterMem at Hcm
  icases Hcm with ⟨%ms, Hcm⟩
  icases membership.memAt_join c ms ms' mem mem' $$ [Hcm Hmem] with ⟨%Hag, Hmem⟩
  · iframe
  obtain ⟨h1, h2⟩ := Hag
  subst ms' mem'
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  -- `id`'s member's location
  obtain ⟨m, Hlk⟩ : ∃ m, ms !! id = some m := by
    have hs : (ms !! id).isSome := by rw [Hdom.1 id, hid]; rfl
    exact Option.isSome_iff_exists.1 hs
  (try wp_auto)
  wp_apply wp_map_lookup2 _ _ mp ms id (DFrac.own 1) $$ [$Hmap] as Hmap
  rw [Hlk]
  simp only [Option.getD_some, Option.isSome_some, decide_true]
  (try wp_auto)
  icases membership.memMembers_acc 1 ms mem id m Hlk $$ Hmems with ⟨Hm, Hclose⟩
  rw [hid]
  simp only [Option.getD_some]
  iunfold membership.memberAt at Hm
  icases Hm with ⟨%Hmnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, #Hcus0, %Hpn⟩
  obtain ⟨hpn, hra, hat⟩ := Hpn
  -- `m.Attributes = attr`: the struct's two fields joined, stored, split
  ihave Hat : (membership.mAttrAddr m ↦
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.Attributes.mk mm.name cu : IProp GF)
    $$ [Hnm Hcu]
  · iapply typedPointsto_combine _ _ _ hat
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  (try wp_auto)
  iStructNamed Hat
  let mm' := mm.withAttrs ⟨id, attr.Name', cus⟩
  ihave Hm : membership.memberAt m 1 mm' $$ [Hid Hpu Hil Name ClientURLs Hpus]
  · iunfold membership.memberAt
    isplitr; (ipureintro; exact Hmnn)
    iexists pu, attr.ClientURLs'
    iframe
    isplitr
    · iExactEq Hcus; rfl
    ipureintro; exact ⟨hpn, hra, hat⟩
  (try wp_auto)
  cases v3
  · -- without `shouldApplyV3`: nothing more
    simp only [Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    -- the members back, in two halves at the updated value
    ihave Hmems := Hclose $$ %mm' Hm
    have Hdom' := membership.memDom_set ms mem id m mm' Hdom Hlk
    ihave Hmem : membership.memAt c 1 ms (GMap.insert id mm' mem) $$ [Hfl Hmap Hmems]
    · iunfold membership.memAt
      iexists mp
      iframe Hfl Hmap Hmems
      ipureintro; exact Hdom'
    icases membership.memAt_halve c _ _ $$ Hmem with ⟨Hmem, Hcm⟩
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm HRMi Hver Hdg]
    · inext
      iunfold membership.rcLockInvG
      iexists ms, GMap.insert id mm' mem
      iframe Hmem
      isplitr
      · ipureintro
        refine ⟨Hsz.1, fun k x hk => ?_⟩
        by_cases he : id = k
        · subst he
          rw [GMap.lookup_insert] at hk
          cases hk
          exact Hsz.2 id mm hid
        · rw [GMap.lookup_insert_ne _ _ he] at hk
          exact Hsz.2 k x hk
      iexists _, rp, rm
      iframe Hrf Hrm Hver Hdg
      iframe #
      isplitl [HRMi]
      · iapply HRM $$ HRMi
      ipureintro; exact membership.memExactStatic_set id mm mm' hid rfl Hex
    (try wp_auto)
    iapply HΦ
    iframe Hbe
    iframe
    iunfold membership.clusterMem
    iexists ms
    iexact Hcm
  · -- with `shouldApplyV3`: the backend's save by the caller's triple
    simp only [↓reduceIte]
    icases Hd with ⟨#Hsave, HPs⟩
    ihave #Hs := Hsave $$ %m
    iunfold membership.beSaveOk at Hs
    (try wp_auto)
    wp_bind (App (Val #(methods bi.ty go!"MustSaveMemberToBackend" bi.v)) (Val #m))
    iapply Hs $$ [HPs Hm]
    · iframe
    inext
    iintro ⟨HQs, Hm⟩
    (try wp_auto)
    -- the members back, in two halves at the updated value
    ihave Hmems := Hclose $$ %mm' Hm
    have Hdom' := membership.memDom_set ms mem id m mm' Hdom Hlk
    ihave Hmem : membership.memAt c 1 ms (GMap.insert id mm' mem) $$ [Hfl Hmap Hmems]
    · iunfold membership.memAt
      iexists mp
      iframe Hfl Hmap Hmems
      ipureintro; exact Hdom'
    icases membership.memAt_halve c _ _ $$ Hmem with ⟨Hmem, Hcm⟩
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm HRMi Hver Hdg]
    · inext
      iunfold membership.rcLockInvG
      iexists ms, GMap.insert id mm' mem
      iframe Hmem
      isplitr
      · ipureintro
        refine ⟨Hsz.1, fun k x hk => ?_⟩
        by_cases he : id = k
        · subst he
          rw [GMap.lookup_insert] at hk
          cases hk
          exact Hsz.2 id mm hid
        · rw [GMap.lookup_insert_ne _ _ he] at hk
          exact Hsz.2 k x hk
      iexists _, rp, rm
      iframe Hrf Hrm Hver Hdg
      iframe #
      isplitl [HRMi]
      · iapply HRM $$ HRMi
      ipureintro; exact membership.memExactStatic_set id mm mm' hid rfl Hex
    (try wp_auto)
    iapply HΦ
    iframe Hbe
    iframe
    iunfold membership.clusterMem
    iexists ms
    iexact Hcm

end proof

end EtcdGrove
end Perennial
