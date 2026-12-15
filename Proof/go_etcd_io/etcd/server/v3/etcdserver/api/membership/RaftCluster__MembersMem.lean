/- Lean-first (no Rocq counterpart).
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MembersMem.lean` (2026-12-11):
`RaftCluster__MembersOwnedVals.lean`'s loop and sort under the cluster's lock, whose half of the members map joins
`clusterMem`'s (`memAt_join`, as `RaftCluster__MemberIDsMem.lean`), and is split back at the unlock.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersMem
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

theorem membership.RaftCluster.Members.wp_proofMem
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Members.specMem (GF := GF) (hG := hG) := by
  intro c mem
  wp_start as ⟨#Hrc, Hcm⟩
  iunfold membership.isRaftCluster at Hrc
  iunfold membership.isRaftClusterU at Hrc
  icases Hrc with ⟨%U, %γcv, #Hrc⟩
  iunfold membership.isRaftClusterV at Hrc
  iunfold membership.clusterMem at Hcm
  icases Hcm with ⟨%ms, Hcm⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  icases Hrc with ⟨%γHrc, #Hrc⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInv at Hinv
  icases Hinv with ⟨%ms', %mem', Hmem, %Hsz, Hrest⟩
  icases membership.memAt_join c ms' ms mem' mem $$ [Hmem Hcm] with ⟨%Hag, Hmem⟩
  · iframe
  obtain ⟨h1, h2⟩ := Hag
  subst ms' mem'
  have Hszb := Hsz.1
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (sl' : GoSlice) (cl : List (Loc × apply.MemberM)) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ cl.length = i.toNat ∧
        cl.map Prod.snd = (keys.take i.toNat).map (fun k => (mem !! k).getD default)⌝ ∗
      "ms" ∷ ms_ptr ↦ sl' ∗
      "Hsl" ∷ sl' ↦* cl.map Prod.fst ∗
      "Hcap" ∷ ownSliceCap Loc sl' (DFrac.own 1) ∗
      "Hcl" ∷ ([∗list] p ∈ cl, membership.memberOwnV p.1 p.2) ∗
      "Hmems" ∷ ([∗map] k ↦ m ∈ ms,
        membership.memberAt m 1 ((mem !! k).getD default)) ∗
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
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
        ((mem !! k).getD default)) Hvv).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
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
  ihave Hmem : membership.memAt (GF := GF) c 1 ms mem $$ [Hfl Hmap Hmems]
  · iunfold membership.memAt
    iexists mp
    iframe
    ipureintro; exact Hdom
  icases membership.memAt_halve c ms mem $$ Hmem with ⟨Hmem, Hcm⟩
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrest]
  · inext
    iunfold membership.rcLockInv
    iexists ms, mem
    iframe Hmem Hrest
    ipureintro; exact Hsz
  (try wp_auto)
  iapply HΦ
  unfold membership.sorterRV
  icases HR with ⟨Hsl, Hcl⟩
  iexists l'
  iframe Hsl Hcl
  isplitr
  · ipureintro
    obtain ⟨Hi0, Hil, Hiv⟩ := Hi
    have hkeys : keys.take (GMap.size ms : Int).toNat = keys := by
      rw [List.take_of_length_le]; omega
    refine ⟨⟨keys, Hknodup, fun k => ?_, ?_⟩, ?_⟩
    · rw [Hkset k, Hdom.1 k]
    · rw [← hkeys, ← Hiv]
      exact (Hperm.1.map Prod.snd).symm
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map] at hi hj
      have h := Hperm.2 i j l'[i] l'[j] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
      simp only [decide_eq_false_iff_not] at h
      simp only [List.getElem_map]
      omega
  iunfold membership.clusterMem
  iexists ms
  iexact Hcm

end proof

end EtcdGrove
end Perennial
