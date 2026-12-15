/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Members.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14).

Under the cluster's mutex, the members map's range clones each member into the result's slice
(the loop's invariant: the clones so far, owned, with their ids); `sort.Sort` over `MembersByID`
(a `sorterSpec` of the (pointer, id) list, ordered by id) permutes them.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersSort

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

theorem membership.RaftCluster.Members.wp_proof
    (hClone : membership.Member.Clone.spec (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.spec (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Members.spec (GF := GF) (hG := hG) := by
  intro c RM
  wp_start as #Hrc
  iunfold membership.isRaftClusterG at Hrc
  iunfold membership.isRaftClusterGU at Hrc
  icases Hrc with ⟨%U, %γcv, #Hrc⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  icases Hrc with ⟨%γHrc, #Hrc⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInvG at Hinv
  icases Hinv with ⟨%mm, %mem, Hmem, %Hsz, Hrem⟩
  have Hsz1 := Hsz.1
  icases membership.memAt_open c _ mm mem $$ Hmem with ⟨%mp, Hfl, Hmap, Hmems, Hmf⟩
  wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (sl' : GoSlice) (cl : List (Loc × w64)) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ cl.length = i.toNat⌝ ∗
      "%Hcn" ∷ ⌜∀ p ∈ cl, membership.mRaftAttrAddr p.1 ≠ null ∧ membership.mAttrAddr p.1 ≠ null⌝ ∗
      "ms" ∷ ms_ptr ↦ sl' ∗
      "Hsl" ∷ sl' ↦* cl.map Prod.fst ∗
      "Hcap" ∷ ownSliceCap Loc sl' (DFrac.own 1) ∗
      "Hcl" ∷ ([∗list] p ∈ cl, membership.memberIs p.1 p.2) ∗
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
    wp_apply hClone vv _ _ $$ [Hown] as %mc ⟨Hown, Hmc, %Hmcn⟩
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
    iexists sl3, cl ++ [(mc, ((mem !! key).getD default).id)], vv
    simp only [named, List.map_append, List.map_cons, List.map_nil]
    iframe ms Hsl Hcap Hmems m
    isplitl []
    · ipureintro; refine ⟨by omega, ?_⟩; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    isplitl []
    · ipureintro
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact Hcn p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact Hmcn
    iapply BigSepL.bigSepL_snoc.2
    iframe Hcl Hmc
  iintro HP Hmap
  iNamed HP
  (try wp_auto)
  ihave #Hpsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Hsorter := membership.sorter_byID hLen hLess hSwap sl' $$ Hpkg
  wp_apply (hSort (Loc × w64) _ (membership.sorterR sl') (fun a b => decide (uint.Z a.2 < uint.Z b.2))
      cl membership.idLt_swo) $$ [Hsl Hcl] as %l' ⟨HR, %Hperm⟩
  · iframe #
    unfold membership.sorterR
    iframe
    ipureintro
    have := Hi.2
    omega
  (try wp_auto)
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmf Hfl Hmap Hmems Hrem]
  · inext
    iunfold membership.rcLockInvG
    iexists mm, mem
    isplitl [Hmf Hfl Hmap Hmems]
    · iapply Hmf $$ Hfl Hmap Hmems
    iframe Hrem
    ipureintro; exact Hsz
  (try wp_auto)
  iapply HΦ
  unfold membership.sorterR
  icases HR with ⟨Hsl, Hcl⟩
  iexists l'.map Prod.fst
  iunfold membership.membersAt
  iframe Hsl
  iapply (membership.membersL_own l' (fun p hp => Hcn p (Hperm.1.mem_iff.2 hp))) $$ Hcl

end proof

end EtcdGrove
end Perennial
