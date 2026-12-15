/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MemberByNameMem.lean`
(#85, 2026-12-04). Lean-first.

As `RaftCluster__MemberByName.lean`, under the shared cluster's lock (`isRaftCluster`): the lock
invariant's half of the members map and the caller's (`clusterMem`) agree and make the whole map
(`memAt_join`); the range keeps in `memb` the member under `id` once its key has been ranged over (no
other member has the name, so `lg.Panic` is not reached); `memb.Clone()` keeps its id; the map is
halved again, one half back to the lock, one to the caller.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberByNameMem
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone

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

/-- A member's name, borrowed (as `RaftCluster__MemberByName.lean`'s, a proof module's). -/
private theorem membership.memberAt_name_acc_mem (m : Loc) (q : Qp) (mm : apply.MemberM) :
    membership.memberAt (GF := GF) m q mm ⊢
      membership.mNameAddr m ↦{DFrac.own q} mm.name ∗
      (membership.mNameAddr m ↦{DFrac.own q} mm.name -∗ membership.memberAt m q mm) := by
  unfold membership.memberAt
  iintro ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus, %Hpn⟩
  iframe Hnm
  iintro Hnm
  isplitr; (ipureintro; exact Hnn)
  iexists pu, cu; iframe; try (ipureintro; exact Hpn)

theorem membership.RaftCluster.MemberByName.wp_proofMem
    (hClone : membership.Member.Clone.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.MemberByName.specMem (GF := GF) (hG := hG) := by
  intro c mem name k mm hk hname huniq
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
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  -- `k`'s member's location
  obtain ⟨vk, hvk⟩ : ∃ vk, ms !! k = some vk := by
    have hs : (ms !! k).isSome := by rw [Hdom.1 k, hk]; rfl
    exact Option.isSome_iff_exists.1 hs
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (mb x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ mb = if k ∈ keys.take i.toNat then vk else null⌝ ∗
      "memb" ∷ memb_ptr ↦ mb ∗
      "Hmems" ∷ ([∗map] k ↦ m ∈ ms, membership.memberAt m 1 ((mem !! k).getD default)) ∗
      "m" ∷ m_ptr ↦ x ∗ "name" ∷ name_ptr ↦ name ∗ "c" ∷ c_ptr ↦ c)) $$ Hmap
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [memb m Hmems name c]
  · iexists null, zero_val Loc
    simp only [named, Int.toNat_zero, List.take_zero, List.not_mem_nil, ↓reduceIte]
    iframe memb m Hmems name c
    ipureintro; exact ⟨by omega, by first | rfl | trivial⟩
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    obtain ⟨Hi0, Hmb⟩ := Hi
    (try wp_auto)
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
        ((mem !! k).getD default)) Hvv).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
    icases membership.memberAt_name_acc_mem vv 1 _ $$ Hown with ⟨Hnm, Hnback⟩
    (try wp_auto)
    ihave Hown := Hnback $$ Hnm
    ihave Hmems := Hmclose $$ Hown
    -- the key's member's value
    obtain ⟨mk, hmk⟩ : ∃ mk, mem !! key = some mk := by
      have hs : (mem !! key).isSome := by rw [← Hdom.1 key, Hvv]; rfl
      exact Option.isSome_iff_exists.1 hs
    have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
    have hkey_notin : key ∉ keys.take i.toNat := by
      intro hin
      obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hin
      rw [List.getElem_take] at hjk
      have hj' : j < i.toNat := by rw [List.length_take] at hj; omega
      have hilt : i.toNat < keys.length := (List.getElem?_eq_some_iff.1 Hkey).1
      have := (Hknodup.getElem_inj (hi := by omega) (hj := hilt)).1
        (hjk.trans (List.getElem?_eq_some_iff.1 Hkey).2.symm)
      omega
    rw [hmk]
    simp only [Option.getD_some]
    wp_if_destruct
    · -- the names agree: `key` is `k`
      have hkk : key = k := huniq key mk hmk (by simp_all)
      subst hkk
      have hvv : vv = vk := by rw [hvk] at Hvv; exact (Option.some.inj Hvv).symm
      subst hvv
      have hmb : mb = null := by rw [Hmb]; simp [hkey_notin]
      subst hmb
      (try wp_auto)
      first | (wp_if_destruct <;> try (exfalso; simp_all; done)) | skip
      (try wp_auto)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists vv, vv
      simp only [named]
      iframe memb Hmems m name c
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [htake]; simp
    · -- another name: `key` is not `k`
      have hkk : key ≠ k := by
        intro he; subst he; rw [hk] at hmk; cases hmk; exact Hif (by simp_all)
      (try wp_auto)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists mb, vv
      simp only [named]
      iframe memb Hmems m name c
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [Hmb, htake]
      simp [Ne.symm hkk]
  iintro HP Hmap
  iNamed HP
  obtain ⟨-, Hmb⟩ := Hi
  have hkin : k ∈ keys.take (GMap.size ms : Int).toNat := by
    rw [show (GMap.size ms : Int).toNat = keys.length by omega, List.take_of_length_le (Nat.le_refl _)]
    rw [Hkset k, hvk]; rfl
  rw [if_pos hkin] at Hmb
  subst mb
  (try wp_auto)
  icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
    (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
      ((mem !! k).getD default)) hvk).1 $$ Hmems
    with ⟨Hown, Hmclose⟩
  rw [hk]
  simp only [Option.getD_some]
  wp_apply hClone vk 1 mm $$ [Hown] as %mc ⟨Hown, Hmc, %Hnn⟩
  · iframe #; iframe
  ihave Hmems := Hmclose $$ Hown
  ihave Hmem : membership.memAt (GF := GF) c 1 ms mem $$ [Hfl Hmap Hmems]
  · iunfold membership.memAt
    iexists mp
    iframe
    ipureintro; exact Hdom
  icases membership.memAt_halve c ms mem $$ Hmem with ⟨Hmem, Hcm⟩
  (try wp_auto)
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
  iunfold membership.memberIs at Hmc
  icases Hmc with ⟨%Hmcnn, %pu, %cu, %il, %nm, %pus, %cus, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  iexists (go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.mk
    mm.id
    (go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftAttributes.mk pu il)
    (go_etcd_io.etcd.server.v3.etcdserver.api.membership.Attributes.mk nm cu))
  isplitl [Hid Hpu Hil Hnm Hcu]
  · iapply typedPointsto_combine _ _ _ Hmcnn
    simp only [TypedPointsto.typedPointstoDef]
    isplitl [Hid]
    · iexact Hid
    isplitl [Hpu Hil]
    · iapply typedPointsto_combine _ _ _ Hnn.1
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl [Hnm Hcu]
    · iapply typedPointsto_combine _ _ _ Hnn.2
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    itrivial
  isplitr
  · ipureintro; rfl
  iunfold membership.clusterMem
  iexists ms
  iexact Hcm

end proof

end EtcdGrove
end Perennial
