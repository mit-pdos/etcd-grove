/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MemberIDsMem.lean`
(#85, 2026-12-05). Lean-first.

As `RaftCluster__MemberIDs.lean` (the range appends each member's id, its key by `memIdsOk`; `sort.Sort`
over `types.IDSlice` orders them), under the shared cluster's lock as `RaftCluster__MemberByNameMem.lean`:
the lock invariant's half of the members map and the caller's (`clusterMem`) make the whole map
(`memAt_join`), halved again after the range, one half back to the lock, one to the caller.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberIDsMem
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

theorem membership.RaftCluster.MemberIDs.wp_proofMem
    (hSort : sort.«Sort».spec (GF := GF) (hG := hG))
    (hLen : types.IDSlice.Len.spec (GF := GF) (hG := hG))
    (hLess : types.IDSlice.Less.spec (GF := GF) (hG := hG))
    (hSwap : types.IDSlice.Swap.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.MemberIDs.specMem (GF := GF) (hG := hG) := by
  intro c mem hids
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
  have hsz := Hsz.1
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (sl' : GoSlice) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗
      "ids" ∷ ids_ptr ↦ sl' ∗
      "Hsl" ∷ sl' ↦* keys.take i.toNat ∗
      "Hcap" ∷ ownSliceCap w64 sl' (DFrac.own 1) ∗
      "Hmems" ∷ ([∗map] k ↦ m ∈ ms, membership.memberAt m 1 ((mem !! k).getD default)) ∗
      "m" ∷ m_ptr ↦ x)) $$ Hmap
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [ids m Hmems]
  · iexists slice.nil, zero_val Loc
    simp only [named, Int.toNat_zero, List.take_zero]
    iframe ids m Hmems
    isplitl []
    · ipureintro; omega
    isplitl []
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    (try wp_auto)
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
        ((mem !! k).getD default)) Hvv).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
    -- the member's id is its key
    have hkid : ((mem !! key).getD default).id = key := by
      have hs : (mem !! key).isSome := by rw [← Hdom.1 key, Hvv]; rfl
      obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 hs
      rw [hmm]
      exact hids key mm hmm
    iunfold membership.memberAt at Hown
    icases Hown with ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus, %Hpn⟩
    rw [hkid]
    (try wp_auto)
    wp_apply wp_slice_literal (V := w64) [key]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    (try wp_auto)
    wp_apply wp_slice_append (V := w64) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    ihave Hmems := Hmclose $$ [Hid Hpu Hil Hnm Hcu Hpus Hcus]
    · iunfold membership.memberAt
      rw [hkid]
      isplitr
      · ipureintro; exact Hnn
      iexists pu, cu
      iframe
      try (ipureintro; exact Hpn)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists sl3, vv
    simp only [named]
    have htake : keys.take i.toNat ++ [key] = keys.take (i + 1).toNat := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]
      rfl
    rw [htake]
    iframe ids Hsl Hcap Hmems m
    ipureintro; omega
  iintro HP Hmap
  iNamed HP
  (try wp_auto)
  have hkeys : keys.take (GMap.size ms : Int).toNat = keys := by
    simp [← Hklen]
  rw [hkeys]
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hpsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Hsorter := membership.sorter_ids hLen hLess hSwap sl' $$ Htypes
  wp_apply (hSort w64 _ (fun l : List w64 => (sl' ↦* l : IProp GF))
      (fun a b => decide (uint.Z a < uint.Z b)) keys membership.w64Lt_swo) $$ [Hsl]
      as %l' ⟨Hsl, %Hl'⟩
  · iframe #
    iframe Hsl
    ipureintro
    rw [Hklen]; exact hsz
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
  iexists l'
  iframe Hsl
  isplitr
  · ipureintro
    have hs := membership.idsSorted_of_sort mem keys l' (fun k => by rw [Hkset k, Hdom.1 k])
      Hknodup Hl'.1 Hl'.2
    refine ⟨hs.2.2.imp (fun h => by simp only [uint.Z]; omega), hs.2.1⟩
  iunfold membership.clusterMem
  iexists ms
  iexact Hcm

end proof

end EtcdGrove
end Perennial
