/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Members.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14);
(#85 A9, 2026-12-10) with the values and, no member removed, the exact list.

Under the cluster's mutex, the members map's range clones each member into the result's slice
(the loop's invariant: the clones so far, owned with their values, the keys' prefix's values); `sort.Sort`
over `MembersByID` (a `sorterSpec` of the (pointer, value) list, ordered by id) permutes them. With no member
removed, the lock invariant's `memExactStatic` (I5) and `memUrlsOk` make them exactly `U`'s
(`membersExact_pure`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersSortVals
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.IdsSort

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- The pure part: a sorted permutation of the values of members exactly `U`'s. -/
theorem membership.membersExact_pure (U : w64 → Option (List GoString)) (mem : GMap w64 apply.MemberM)
    (keys : List w64) (l : List (Loc × apply.MemberM))
    (hk : ∀ k, k ∈ keys ↔ (mem !! k).isSome) (hnd : keys.Nodup)
    (hp : (keys.map (fun k => (mem !! k).getD default)).Perm (l.map Prod.snd))
    (hs : ∀ (i j : Nat) (a b : Loc × apply.MemberM), l[i]? = some a → l[j]? = some b → i < j →
      decide (uint.Z b.2.id < uint.Z a.2.id) = false)
    (hurl : membership.memUrlsOk U mem) (hex : membership.memExact U mem ∅) :
    membership.membersExactOk U l := by
  -- every value's id is its key
  have hval : ∀ k ∈ keys, ((mem !! k).getD default).id = k ∧
      U k = some ((mem !! k).getD default).peerURLs := by
    intro k hk'
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 ((hk k).1 hk')
    rw [hmm]
    exact ⟨hex.1 k mm hmm, by rw [hurl k mm hmm]; rfl⟩
  have hids : (keys.map (fun k => (mem !! k).getD default)).map (·.id) = keys := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id keys]
    exact List.map_congr_left (fun k hk' => (hval k hk').1)
  have hpi : keys.Perm (l.map (·.2.id)) := by
    have := hp.map (·.id)
    rw [hids, List.map_map] at this
    exact this
  have hsorted : membership.idsSorted mem (l.map (·.2.id)) := by
    refine membership.idsSorted_of_sort mem keys _ hk hnd hpi ?_
    intro i j a b ha hb hij
    simp only [List.getElem?_map] at ha hb
    obtain ⟨pa, hpa, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact hs i j pa pb hpa hpb hij
  obtain ⟨hnd', hmem, hlt⟩ := hsorted
  refine ⟨hnd', hlt, ?_, fun k hk => (hmem k).2 ?_⟩
  · intro p hpl
    have hm : p.2 ∈ l.map Prod.snd := List.mem_map_of_mem hpl
    obtain ⟨k, hk', hkp⟩ := List.mem_map.1 (hp.mem_iff.2 hm)
    obtain ⟨hid, hu⟩ := hval k hk'
    rw [← hkp, hid]; exact hu
  · rcases hex.2 k hk with h | h
    · exact h
    · simp at h

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.RaftCluster.Members.wp_proof
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Members.spec (GF := GF) (hG := hG) := by
  intro c RM U Pr hPr
  wp_start as #Hrc
  iunfold membership.isRaftClusterGU at Hrc
  icases Hrc with ⟨%γcv, #Hrc⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInvG at Hinv
  icases Hinv with ⟨%mm, %mem, Hmem, %Hsz, %lid, %rp, %rm, #Hlid, Hrf, Hrm, HRMi, Hver, Hdg, %Hex⟩
  icases (hPr lid mm mem rm) $$ HRMi with ⟨%Hpr, HRMi⟩
  have Hsz1 := Hsz.1
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (sl' : GoSlice) (cl : List (Loc × apply.MemberM)) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ cl.length = i.toNat ∧
        cl.map Prod.snd = (keys.take i.toNat).map (fun k => (mem !! k).getD default)⌝ ∗
      "%Hcn" ∷ ⌜∀ p ∈ cl, membership.mRaftAttrAddr p.1 ≠ null ∧ membership.mAttrAddr p.1 ≠ null⌝ ∗
      "ms" ∷ ms_ptr ↦ sl' ∗
      "Hsl" ∷ sl' ↦* cl.map Prod.fst ∗
      "Hcap" ∷ ownSliceCap Loc sl' (DFrac.own 1) ∗
      "Hcl" ∷ ([∗list] p ∈ cl, membership.memberOwnV p.1 p.2) ∗
      "Hmems" ∷ ([∗map] k ↦ m ∈ mm,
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
    wp_apply hClone vv _ _ $$ [Hown] as %mc ⟨Hown, %Hmcnn, Hmc, %Hmcattr⟩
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
    iexists sl3, cl ++ [(mc, (mem !! key).getD default)], vv
    simp only [named, List.map_append, List.map_cons, List.map_nil]
    iframe ms Hsl Hcap Hmems m
    isplitl []
    · ipureintro
      obtain ⟨Hi0, Hil, Hiv⟩ := Hi
      have htk : (i + 1).toNat = i.toNat + 1 := by omega
      refine ⟨by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rw [htk, List.take_add_one, Hkey, Hiv]
        simp
    isplitl []
    · ipureintro
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact Hcn p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact Hmcattr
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
    omega
  (try wp_auto)
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hfl Hmap Hmems Hrf Hrm HRMi Hver Hdg]
  · inext
    iunfold membership.rcLockInvG
    iexists mm, mem
    isplitl [Hfl Hmap Hmems]
    · iunfold membership.memAt
      iexists mp
      iframe
      ipureintro; exact Hdom
    isplitr
    · ipureintro; exact Hsz
    iexists lid, rp, rm
    iframe Hlid Hrf Hrm HRMi Hver Hdg
    ipureintro; exact Hex
  (try wp_auto)
  iapply HΦ
  unfold membership.sorterRV
  icases HR with ⟨Hsl, Hcl⟩
  iexists l'
  iframe Hsl Hcl
  ipureintro
  obtain ⟨Hi0, Hil, Hiv⟩ := Hi
  have hkeys : keys.take (GMap.size mm : Int).toNat = keys := by
    rw [List.take_of_length_le]; omega
  refine ⟨fun p hp => Hcn p (Hperm.1.mem_iff.2 hp), rm, Hpr, fun h0 => ?_⟩
  subst h0
  refine membership.membersExact_pure U mem keys l' (fun k => by rw [Hkset k, Hdom.1 k]) Hknodup ?_
    Hperm.2 Hsz.2 (Hex rfl)
  rw [← hkeys, ← Hiv]
  exact Hperm.1.map Prod.snd

end proof

end EtcdGrove
end Perennial
