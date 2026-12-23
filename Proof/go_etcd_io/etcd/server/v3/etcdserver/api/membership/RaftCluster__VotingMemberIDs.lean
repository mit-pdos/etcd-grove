/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__VotingMemberIDs.lean`
(#102 item 6, 2026-12-22). Lean-first.

Under the cluster's mutex, the members map's range appends each voter's id (the loop's invariant: some
ids, at most one per key so far); `sort.Sort` over `types.IDSlice` permutes them.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__VotingMemberIDs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.IdsSort

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

theorem membership.RaftCluster.VotingMemberIDs.wp_proof
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : types.IDSlice.Len.spec (GF := GF) (hG := hG))
    (hLess : types.IDSlice.Less.spec (GF := GF) (hG := hG))
    (hSwap : types.IDSlice.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.VotingMemberIDs.spec (GF := GF) (hG := hG) := by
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
      ∃ (sl' : GoSlice) (l : List w64) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ l.length ≤ i.toNat⌝ ∗
      "ids" ∷ ids_ptr ↦ sl' ∗
      "Hsl" ∷ sl' ↦* l ∗
      "Hcap" ∷ ownSliceCap w64 sl' (DFrac.own 1) ∗
      "Hmems" ∷ ([∗map] k ↦ m ∈ mm,
        membership.memberAt m (1 : Qp).half ((mem !! k).getD default)) ∗
      "m" ∷ m_ptr ↦ x)) $$ Hmap
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [ids m Hmems]
  · iexists slice.nil, [], zero_val Loc
    simp only [named]
    iframe ids m Hmems
    isplitl []
    · ipureintro; simp
    isplitl []
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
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
    cases hL : mv.isLearner
    · -- a voter: its id appended
      (try wp_auto)
      wp_apply wp_slice_literal (V := w64) [mv.id]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      (try wp_auto)
      wp_apply wp_slice_append (V := w64) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
      (try wp_auto)
      ihave Hmems := Hmclose $$ [Hid Hpu Hil Hnm Hcu Hpus Hcus]
      · iunfold membership.memberAt
        isplitr
        · ipureintro; exact Hnn
        iexists pu, cu
        rw [hL]
        iframe
        try (ipureintro; exact Hpn)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists sl3, l ++ [mv.id], vv
      simp only [named]
      iframe ids Hsl Hcap Hmems m
      ipureintro
      refine ⟨by omega, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · -- a learner: skipped
      (try wp_auto)
      ihave Hmems := Hmclose $$ [Hid Hpu Hil Hnm Hcu Hpus Hcus]
      · iunfold membership.memberAt
        isplitr
        · ipureintro; exact Hnn
        iexists pu, cu
        rw [hL]
        iframe
        try (ipureintro; exact Hpn)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists sl', l, vv
      simp only [named]
      iframe ids Hsl Hcap Hmems m
      ipureintro
      exact ⟨by omega, by omega⟩
  iintro HP Hmap
  iNamed HP
  (try wp_auto)
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hpsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Hsorter := membership.sorter_ids hLen hLess hSwap sl' $$ Htypes
  wp_apply (hSort w64 _ (fun l : List w64 => (sl' ↦* l : IProp GF))
      (fun a b => decide (uint.Z a < uint.Z b)) l membership.w64Lt_swo) $$ [Hsl]
      as %l' ⟨Hsl, -⟩
  · iframe #
    iframe Hsl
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
  iexists l'
  iexact Hsl

end proof

end EtcdGrove
end Perennial
