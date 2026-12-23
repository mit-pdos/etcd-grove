/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MembersOwnedVals.lean`
(#85 imb leg, 2026-12-04): `RaftCluster__MembersOwned.lean`'s proof over `Clone.specVals` and
`Less.specVals`, keeping the clones' values. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersOwnedVals
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersSortVals
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.OwnedMutex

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

/-- Retain the non-null embedded addresses of every clone for writing the member back. -/
theorem membership.RaftCluster.Members.wp_proofOwnedValsWithAddr
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG))
    (c : Loc) (q : Qp) (mm : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (Hsz : GMap.size mm ≤ 2 ^ 62) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt c q mm mem }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt c q mm mem ∗
      ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
        ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗ ⌜membership.memVals mem (l.map Prod.snd)⌝ ∗
        ⌜∀ p ∈ l, membership.mRaftAttrAddr p.1 ≠ null ∧ membership.mAttrAddr p.1 ≠ null⌝ }} := by
  wp_start as ⟨Hmu, Hmem⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Lock_owned $$ [$Hmu] as Hmu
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
        membership.memberAt m q ((mem !! k).getD default)) ∗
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
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m q
        ((mem !! k).getD default)) Hvv).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
    wp_apply hClone vv _ _ $$ [Hown] as %mc ⟨Hown, %Hmcnn, Hmc, %Hmcn⟩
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
      · simp only [List.mem_singleton] at hp; subst hp; exact Hmcn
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
  wp_apply sync.Mutex.wp_Unlock_owned $$ [$Hmu] as Hmu
  (try wp_auto)
  iapply HΦ
  iframe Hmu
  isplitl [Hfl Hmap Hmems]
  · iunfold membership.memAt
    iexists mp
    iframe
    ipureintro; exact Hdom
  unfold membership.sorterRV
  icases HR with ⟨Hsl, Hcl⟩
  iexists l'
  iframe Hsl Hcl
  ipureintro
  refine ⟨?_, fun p hp => Hcn p (Hperm.1.mem_iff.2 hp)⟩
  obtain ⟨Hi0, Hil, Hiv⟩ := Hi
  have hkeys : keys.take (GMap.size mm : Int).toNat = keys := by
    rw [List.take_of_length_le]; omega
  refine ⟨keys, Hknodup, fun k => ?_, ?_⟩
  · rw [Hkset k, Hdom.1 k]
  · rw [← hkeys, ← Hiv]
    exact (Hperm.1.map Prod.snd).symm

theorem membership.RaftCluster.Members.wp_proofOwnedVals
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG))
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Members.specOwnedVals (GF := GF) (hG := hG) := by
  intro c q mm mem Hsz
  iintro %Φ ⟨#Hpkg, Hmu, Hmem⟩ HΦ
  wp_apply membership.RaftCluster.Members.wp_proofOwnedValsWithAddr hClone hSort hLen hLess hSwap c q mm mem Hsz
    $$ [$Hpkg $Hmu $Hmem] as %sl ⟨Hmu, Hmem, %l, Hsl, Hcl, %Hvals, -⟩
  iapply HΦ
  iframe Hmu Hmem
  iexists l
  iframe Hsl Hcl
  ipureintro; exact Hvals

end proof

end EtcdGrove
end Perennial
