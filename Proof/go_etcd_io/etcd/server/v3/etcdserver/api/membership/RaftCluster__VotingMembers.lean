/- Keep the sorted clones in bijection with the non-learners in the locked membership map.
The local ID that logging needs is also available under this lock. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__VotingMembers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersSortVals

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

theorem membership.RaftCluster.VotingMembers.wp_proofAtFor
    (lock : membership.VoterLock GF)
    (hlock : ∀ c RM, lock c RM ⊢ ∃ allow, membership.isRaftClusterAllowed c RM allow)
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.VotingMembers.specAt (GF := GF) (hG := hG) lock := by
  intro c RM Q
  wp_start as ⟨Hrc, Hcm⟩
  icases hlock c RM $$ Hrc with ⟨%allow, #Hrc⟩
  iunfold membership.isRaftClusterAllowed at Hrc
  icases Hrc with ⟨%γcv, #Hrc⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  icases Hrc with ⟨%γHrc, #Hrc⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInvAllowed at Hinv
  icases Hinv with ⟨%ms, %mem, Hmem, %Hsz, %lid, %rp, %rm, #Hlid, Hrp, Hrm, HRM, Hrest⟩
  iunfold membership.observeMembers at Hcm
  imod Hcm $$ %lid %ms %mem %rm Hmem HRM with ⟨Hmem, HRM, HQ⟩
  have Hszb := Hsz.1
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (sl' : GoSlice) (cl : List (Loc × apply.MemberM)) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ cl.length ≤ i.toNat ∧
        cl.map Prod.snd = ((keys.take i.toNat).map (fun k => (mem !! k).getD default)).filter
          (fun m => !m.isLearner)⌝ ∗
      "ms" ∷ ms_ptr ↦ sl' ∗
      "Hsl" ∷ sl' ↦* cl.map Prod.fst ∗
      "Hcap" ∷ ownSliceCap Loc sl' (DFrac.own 1) ∗
      "Hcl" ∷ ([∗list] p ∈ cl, membership.memberOwnV p.1 p.2) ∗
      "Hmems" ∷ ([∗map] k ↦ m ∈ ms,
        membership.memberAt m (1 : Qp).half ((mem !! k).getD default)) ∗
      "m" ∷ m_ptr ↦ x)) $$ Hmap
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [ms m Hmems]
  · iexists slice.nil, [], zero_val Loc
    simp only [named, List.map_nil]
    iframe ms m Hmems
    isplitl []
    · ipureintro; simp
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    iapply BigSepL.bigSepL_nil.2
    iempintro
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    (try wp_auto)
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m (1 : Qp).half
        ((mem !! k).getD default)) Hvv).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
    generalize hmv : (mem !! key).getD default = mv
    iunfold membership.memberAt at Hown
    icases Hown with ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus, %Hpn⟩
    (try wp_auto)
    ihave Hown : membership.memberAt (GF := GF) vv (1 : Qp).half mv $$ [Hid Hpu Hil Hnm Hcu Hpus Hcus]
    · iunfold membership.memberAt
      isplitr; (ipureintro; exact Hnn)
      iexists pu, cu
      iframe
      try (ipureintro; exact Hpn)
    have htk : (i + 1).toNat = i.toNat + 1 := by have := Hi.1; omega
    cases hL : mv.isLearner
    rotate_left
    · try wp_auto
      ihave Hmems := Hmclose $$ Hown
      unfold forMapPostcondition
      iright; ileft
      isplitr; (ipureintro; rfl)
      iexists sl', cl, vv
      simp only [named]
      iframe ms Hsl Hcap Hmems m Hcl
      ipureintro
      obtain ⟨Hi0, Hil, Hiv⟩ := Hi
      refine ⟨by omega, by omega, ?_⟩
      rw [htk, List.take_add_one, Hkey, Hiv]
      simp [hmv, hL]
    try wp_auto
    wp_apply hClone vv _ _ $$ [Hown] as %mc ⟨Hown, %Hmcnn, Hmc, -⟩
    · iframe #; iframe Hown
    ihave Hmems := Hmclose $$ [Hown]
    · iexact Hown
    (try wp_auto)
    wp_apply wp_slice_literal (V := Loc) [mc]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    (try wp_auto)
    wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists sl3, cl ++ [(mc, mv)], vv
    simp only [named, List.map_append, List.map_cons, List.map_nil]
    iframe ms Hsl Hcap Hmems m
    isplitl []
    · ipureintro
      obtain ⟨Hi0, Hil, Hiv⟩ := Hi
      refine ⟨by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rw [htk, List.take_add_one, Hkey, Hiv]
        simp [hmv, hL]
    iapply BigSepL.bigSepL_snoc.2
    iframe Hcl
    iunfold membership.memberOwnV
    isplitr
    · ipureintro; exact Hmcnn
    iexact Hmc
  iintro HP Hmap
  iNamed HP
  (try wp_auto)
  ihave #Hpsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Hsorter := membership.sorter_byIDVals hLen hLess hSwap sl' $$ Hpkg
  wp_apply (hSort (Loc × apply.MemberM) _ (membership.sorterRV sl')
      (fun a b => decide (uint.Z a.2.id < uint.Z b.2.id))
      cl membership.idLtV_swo) $$ [Hsl Hcl] as %l' ⟨HR, %Hperm⟩
  · iframe #
    unfold membership.sorterRV
    iframe
    ipureintro
    have := Hi.2.1
    have := Hdom.2
    omega
  (try wp_auto)
  ihave Hmem : membership.memAt (GF := GF) c (1 : Qp).half ms mem $$ [Hfl Hmap Hmems]
  · iunfold membership.memAt
    iexists mp
    iframe
    ipureintro; exact Hdom
  wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrp Hrm HRM Hrest]
  · inext
    iunfold membership.rcLockInvAllowed
    iexists ms, mem
    iframe Hmem
    isplitr
    · ipureintro; exact Hsz
    iexists lid, rp, rm
    iframe Hlid Hrp Hrm HRM Hrest
  (try wp_auto)
  iapply HΦ
  unfold membership.sorterRV
  icases HR with ⟨Hsl, Hcl⟩
  iexists mem, l'
  iframe Hsl Hcl
  isplitr
  · ipureintro
    obtain ⟨Hi0, Hil, Hiv⟩ := Hi
    have hkeys : keys.take (GMap.size ms : Int).toNat = keys := by
      rw [List.take_of_length_le]; omega
    refine ⟨?_, ?_, ?_⟩
    · have hk : keys.Perm mem.domList :=
        (List.perm_ext_iff_of_nodup Hknodup (GMap.nodup_dom_list mem)).2 (fun k => by
          rw [Hkset k, Hdom.1 k, GMap.mem_dom_list])
      refine (Hperm.1.map Prod.snd).symm.trans ?_
      rw [Hiv, hkeys]
      exact (hk.map (fun k => (mem !! k).getD default)).filter (fun m => !m.isLearner)
    · rw [← Hperm.1.length_eq]
      omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map] at hi hj
      have h := Hperm.2 i j l'[i] l'[j] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
      simp only [decide_eq_false_iff_not] at h
      simp only [List.getElem_map]
      omega
  iframe HQ
  iexists lid
  iexact Hlid

theorem membership.RaftCluster.VotingMembers.wp_proofAt
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.VotingMembers.specAt (GF := GF) (hG := hG) :=
  membership.RaftCluster.VotingMembers.wp_proofAtFor membership.isRaftClusterG
    membership.isRaftClusterG_allowed hClone hSort hLen hLess hSwap

end proof

end EtcdGrove
end Perennial
