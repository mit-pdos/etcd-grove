/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MembersU.lean` (#99, helper "http",
2026-12-19; after `RaftCluster__Members.lean` and `RaftCluster__MembersMem.lean`). Lean-first. Under the cluster's
mutex, the members map's range clones each member at the lock invariant's half (`Clone.specVals`: each clone's
value is the member's), the loop's invariant the clones so far, each the value of a key of `mem`; `sort.Sort`
permutes them; the lock invariant's `memUrlsOk U mem` gives each value's peer URLs in `U`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersU
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersSortVals
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals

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

theorem membership.RaftCluster.Members.wp_proofU
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Members.specU (GF := GF) (hG := hG) := by
  intro c RM U
  wp_start as #Hrc
  iunfold membership.isRaftClusterGU at Hrc
  icases Hrc with ⟨%γcv, #Hrc⟩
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
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (sl' : GoSlice) (cl : List (Loc × apply.MemberM)) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ cl.length = i.toNat ∧ ∀ p ∈ cl, ∃ k, mem !! k = some p.2⌝ ∗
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
      refine ⟨by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact Hiv p hp
        · simp only [List.mem_singleton] at hp
          subst hp
          have hs : (mem !! key).isSome := by rw [← Hdom.1 key, Hvv]; rfl
          refine ⟨key, ?_⟩
          cases hk : mem !! key with
          | none => rw [hk] at hs; cases hs
          | some v => rfl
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
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hfl Hmap Hmems Hrem]
  · inext
    iunfold membership.rcLockInvG
    iexists mm, mem
    isplitl [Hfl Hmap Hmems]
    · iunfold membership.memAt
      iexists mp
      iframe
      ipureintro; exact Hdom
    iframe Hrem
    ipureintro; exact Hsz
  (try wp_auto)
  iapply HΦ
  unfold membership.sorterRV
  icases HR with ⟨Hsl, Hcl⟩
  iexists l'
  iframe Hsl Hcl
  ipureintro
  intro p hp
  obtain ⟨k, hk⟩ := Hi.2.2 p (Hperm.1.mem_iff.2 hp)
  exact ⟨k, Hsz.2 k p.2 hk⟩

end proof

end EtcdGrove
end Perennial
