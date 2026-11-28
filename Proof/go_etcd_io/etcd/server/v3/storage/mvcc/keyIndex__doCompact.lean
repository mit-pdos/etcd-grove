/-
Proof of the spec of the same name (the mvcc store's compaction, unit 5b).
The hypotheses are the callees' specs, in the order of `etc/link-lean-first-mvcc.txt`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.keyIndex__doCompact
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.generation__isRecreatedAt
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.generation__walk
public import Proof.go_etcd_io.raft.v3.FrameH

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

set_option hygiene false in
/-- The generation `gi` found, its `HcgI` given (the scan stopped at it, or it is the last): its
`walk` from the end, collecting the revisions at or below `atRev`, and the result. -/
local macro "dc_walk" : tactic => `(tactic| (
    obtain ⟨gm, Hgm⟩ : ∃ gm, ki.gens[(sint.Z gi).toNat]? = some gm :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    icases mvcc.ownGens_acc_z gs ki.gens dq (sint.Z gi) gm Hgi.1 Hgm $$ Hgens
      with ⟨%gv, Hel, Hg, Hback⟩
    wp_apply (h0 LP (sliceIndexRef generation (sint.Z gi) gs) gv gm dq _ (mvcc.pAbove atRev)
      iprop(available_ptr ↦ m ∗ ownMap m (DFrac.own 1) A ∗ atRev_ptr ↦ atRev)
      (fun r => iprop(available_ptr ↦ m ∗ ownMap m (DFrac.own 1) (GMap.insert (mvcc.revVal r) () A) ∗
        atRev_ptr ↦ atRev))) $$ [Hel Hg Hm available atRev] as ⟨Hel, Hg, Hpost⟩
    · iframe Hel Hg Hm available atRev
      iunfold mvcc.walkFnSpecR
      imodintro
      iintro %r
      wp_start as ⟨Hav, Hm, Hat⟩
      wp_auto
      wp_if_destruct
      · -- at or below `atRev`: kept
        wp_apply (wp_mapInsert Revision.ty m A r (zero_val Unit)) $$ [$(frameH `Hm)] as Hm
        have hp : mvcc.pAbove atRev (mvcc.revOf r) = false := by
          unfold mvcc.pAbove; rw [mvcc.revOf_main]; exact decide_eq_false (by omega)
        simp only [hp, Bool.false_eq_true, ↓reduceIte, mvcc.revVal_revOf]
        iapply HΦ
        iframe
      · -- above `atRev`: on
        have hp : mvcc.pAbove atRev (mvcc.revOf r) = true := by
          unfold mvcc.pAbove; rw [mvcc.revOf_main]; exact decide_eq_true (by omega)
        simp only [hp, ↓reduceIte]
        iapply HΦ
        iframe
    have Hgd : ki.gens.getD (sint.Z gi).toNat mvcc.Gen.empty = gm := by
      simp [List.getD_eq_getElem?_getD, Hgm]
    ispecialize Hback $$ %gv %gm Hel Hg
    rw [mvcc.set_same Hgm]
    have Hcr : mvcc.compactRevIdx atRev ki = mvcc.genWalk gm.revs (mvcc.pAbove atRev) := by
      unfold mvcc.compactRevIdx; rw [HcgI, Hgd]
    have Hav : mvcc.kiAvail atRev ki = if mvcc.genWalk gm.revs (mvcc.pAbove atRev) = -1 then none
        else some (gm.revs.getD (mvcc.genWalk gm.revs (mvcc.pAbove atRev)).toNat mvcc.Rev.zero) := by
      unfold mvcc.kiAvail; rw [HcgI, Hgd]
    rw [HcgI, Hcr, Hav, show W64 (((sint.Z gi).toNat : Nat) : Int) = gi by word]
    unfold mvcc.walkPost
    split
    all_goals
      icases Hpost with ⟨Hav, Hm, Hat⟩
      iapply HΦ
      simp only [mvcc.availAdd]
      iframe Hm
      iunfold mvcc.ownKi
      iframe
  ))

theorem mvcc.keyIndex.doCompact.wp_proof
    (h0 : mvcc.generation.walk.spec (GF := GF) (hG := hG))
    (hRe : mvcc.generation.isRecreatedAt.spec (GF := GF) (hG := hG)) :
    mvcc.keyIndex.doCompact.spec (GF := GF) (hG := hG) := by
  intro LP p gs ki dq atRev m A Hok
  wp_start as ⟨Hki, Hm⟩
  obtain ⟨Hne, Hnonlast⟩ := Hok
  iunfold mvcc.ownKi at Hki
  icases Hki with ⟨Hmod, Hgs, Hgens⟩
  ihave %Hlen := mvcc.ownGens_len _ _ _ $$ Hgens
  have Hpos := List.length_pos_iff.2 Hne
  have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z gs.len := by word
  wp_auto
  simp only [Hb0, _root_.and_self, ↓reduceIte]
  wp_auto
  -- the scan of the generations: those before `gi` are ones `doCompact` steps past (`genAdv`)
  ihave IH : iprop(∃ gi : w64,
      "genIdx" ∷ genIdx_ptr ↦ gi ∗
      "g" ∷ g_ptr ↦ sliceIndexRef generation (sint.Z gi) gs ∗
      "%Hgi" ∷ ⌜0 ≤ sint.Z gi ∧ sint.Z gi < ki.gens.length ∧
        ∀ j, j < (sint.Z gi).toNat →
          mvcc.genAdv atRev (ki.gens.getD j mvcc.Gen.empty) (ki.gens.getD (j + 1) mvcc.Gen.empty) = true⌝)
      $$ [genIdx g]
  · iexists W64 0
    iframe genIdx g
    ipureintro
    refine ⟨by word, by word, ?_⟩
    intro j hj
    rw [show (sint.Z (W64 0)).toNat = 0 by rfl] at hj
    omega
  wp_for IH
  wp_if_destruct
  · -- not the last generation: its tombstone
    have Hgl : sint.Z gi + 1 < ki.gens.length := by word
    obtain ⟨gm0, Hgm0⟩ : ∃ gm, ki.gens[(sint.Z gi).toNat]? = some gm :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hgd0 : ki.gens.getD (sint.Z gi).toNat mvcc.Gen.empty = gm0 := by
      simp [List.getD_eq_getElem?_getD, Hgm0]
    have Hrne : gm0.revs ≠ [] := by
      rw [← Hgd0]; exact Hnonlast _ (by omega)
    icases mvcc.ownGens_acc_z gs ki.gens dq (sint.Z gi) gm0 Hgi.1 Hgm0 $$ Hgens
      with ⟨%gv0, Hel, Hg, Hback⟩
    iunfold mvcc.ownGen at Hg
    icases Hg with ⟨%Hfields, %rls, %Hrls, %HrlP, Hrevs, Hcap⟩
    ihave %Hrlen := ownSlice_len _ _ _ $$ Hrevs
    rw [mvcc.rls_length Hrls] at Hrlen
    icases mvcc.gen_split _ _ _ $$ Hel with ⟨Hver, Hcreated, Hrevsf, %Hnn⟩
    have Hlast := mvcc.revs_last gm0.revs gv0.revs'.len Hrne Hrlen.1
    have HbL : 0 ≤ sint.Z (gv0.revs'.len - W64 1) ∧
        sint.Z (gv0.revs'.len - W64 1) < sint.Z gv0.revs'.len := by
      have := List.length_pos_iff.2 Hrne; word
    wp_auto
    simp only [HbL, _root_.and_self, ↓reduceIte]
    obtain ⟨⟨rvHlast, rlHlast⟩, HrlHlast, HrlvHlast⟩ := mvcc.rls_get Hrls Hlast
    simp only at HrlvHlast; subst HrlvHlast
    icases ownSlice_elem_acc (sint.Z (gv0.revs'.len - W64 1)) _ gv0.revs' dq _ HbL.1 HrlHlast $$ Hrevs
      with ⟨Hlel, Hlback⟩
    icases mvcc.rl_split _ _ _ _ $$ Hlel with ⟨HlMain, HlSub, HrlLHlast, %Hlnn, %Hlnn'⟩
    wp_auto
    ihave Hlel := mvcc.rl_combine _ _ _ dq Hlnn Hlnn' $$ [HlMain HlSub HrlLHlast]
    · iframe HlMain HlSub HrlLHlast
    ispecialize Hlback $$ %_ Hlel
    rw [mvcc.set_same HrlHlast]
    ihave Hel := mvcc.gen_combine (sliceIndexRef generation (sint.Z gi) gs) gv0 dq Hnn
      $$ [Hver Hcreated Hrevsf]
    · iframe Hver Hcreated Hrevsf
    ihave Hg : iprop(mvcc.ownGen LP gv0 gm0 dq) $$ [Hlback Hcap]
    · iunfold mvcc.ownGen; iframe Hlback Hcap; ipureintro; exact ⟨Hfields, Hrls, HrlP⟩
    ispecialize Hback $$ %gv0 %gm0 Hel Hg
    rw [mvcc.set_same Hgm0]
    irename Hback => Hgens
    have Htomb : mvcc.tombZ (ki.gens.getD (sint.Z gi).toNat mvcc.Gen.empty) =
        sint.Z (gm0.revs.getLastD mvcc.Rev.zero).main := by unfold mvcc.tombZ; rw [Hgd0]
    wp_if_destruct
    · -- its tombstone is above `atRev`: this generation
      wp_for_post
      have HcgI : mvcc.compactGenIdx atRev ki.gens = (sint.Z gi).toNat :=
        mvcc.compactGenIdx_eq atRev ki.gens _ (by omega) Hgi.2.2
          (Or.inr (mvcc.genAdv_ge _ (by rw [Htomb]; omega)))
      dc_walk
    · -- at or below `atRev`: at it, unless the next generation was re-created in `atRev`
      -- (the fork's fix of etcd-io/etcd#22377), this generation
      have Hle := Hif
      obtain ⟨gm1, Hgm1⟩ : ∃ gm, ki.gens[(sint.Z gi).toNat + 1]? = some gm :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have Hgd1 : ki.gens.getD ((sint.Z gi).toNat + 1) mvcc.Gen.empty = gm1 := by
        simp [List.getD_eq_getElem?_getD, Hgm1]
      wp_if_destruct
      · -- the tombstone at `atRev`: is the next generation re-created there?
        have Hb1 : 0 ≤ sint.Z (gi + W64 1) ∧ sint.Z (gi + W64 1) < sint.Z gs.len := by word
        simp only [Hb1, _root_.and_self, ↓reduceIte]
        have Hgm1' : ki.gens[(sint.Z (gi + W64 1)).toNat]? = some gm1 := by
          rw [show (sint.Z (gi + W64 1)).toNat = (sint.Z gi).toNat + 1 by word]; exact Hgm1
        icases mvcc.ownGens_acc_z gs ki.gens dq (sint.Z (gi + W64 1)) gm1 Hb1.1 Hgm1' $$ Hgens
          with ⟨%gv1, Hel1, Hg1, Hback1⟩
        ihave ⟨Hel1, %Hnn1⟩ := typedPointsto_not_null_dup _ _ _ $$ Hel1
        wp_auto
        wp_apply hRe LP _ gv1 gm1 dq _ $$ [$Hel1 $Hg1] as ⟨Hel1, Hg1⟩
        · ipureintro; exact Hnn1
        ispecialize Hback1 $$ %gv1 %gm1 Hel1 Hg1
        rw [mvcc.set_same Hgm1']
        irename Hback1 => Hgens
        -- (`wp_if_destruct` substituted `atRev` by the tombstone's main: the name back)
        generalize hat : (gm0.revs.getLastD mvcc.Rev.zero).main = atRev at Htomb Hgi ⊢
        generalize hrb : mvcc.genRecreatedAt _ gm1 = rb
        cases rb
        · -- not re-created: this generation
          simp only [Bool.not_false]
          wp_auto
          wp_for_post
          have HcgI : mvcc.compactGenIdx atRev ki.gens = (sint.Z gi).toNat := by
            apply mvcc.compactGenIdx_eq atRev ki.gens _ (by omega) Hgi.2.2
            right
            unfold mvcc.genAdv; rw [Htomb, Hgd1, hrb]; simp
          dc_walk
        · -- re-created in `atRev`: the next generation
          simp only [Bool.not_true]
          wp_auto
          have HadvT : mvcc.genAdv atRev (ki.gens.getD (sint.Z gi).toNat mvcc.Gen.empty)
              (ki.gens.getD ((sint.Z gi).toNat + 1) mvcc.Gen.empty) = true := by
            unfold mvcc.genAdv; rw [Htomb, Hgd1, hrb]; simp
          have Hb1 : 0 ≤ sint.Z (gi + W64 1) ∧ sint.Z (gi + W64 1) < sint.Z gs.len := by word
          simp only [Hb1, _root_.and_self, ↓reduceIte]
          wp_auto
          wp_for_post
          iframe
          iexists gi + W64 1
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          intro j hj
          rw [show (sint.Z (gi + W64 1)).toNat = (sint.Z gi).toNat + 1 by word] at hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
          · exact Hgi.2.2 j hj
          · exact HadvT
      · -- below `atRev`: the next generation
        have HadvT : mvcc.genAdv atRev (ki.gens.getD (sint.Z gi).toNat mvcc.Gen.empty)
            (ki.gens.getD ((sint.Z gi).toNat + 1) mvcc.Gen.empty) = true :=
          mvcc.genAdv_of_lt _ (by rw [Htomb]; word)
        have Hb1 : 0 ≤ sint.Z (gi + W64 1) ∧ sint.Z (gi + W64 1) < sint.Z gs.len := by word
        simp only [Hb1, _root_.and_self, ↓reduceIte]
        wp_auto
        wp_for_post
        iframe
        iexists gi + W64 1
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        intro j hj
        rw [show (sint.Z (gi + W64 1)).toNat = (sint.Z gi).toNat + 1 by word] at hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
        · exact Hgi.2.2 j hj
        · exact HadvT
  · -- the last generation
    have Hgi' : sint.Z gi = (ki.gens.length : Int) - 1 := by word
    have HcgI : mvcc.compactGenIdx atRev ki.gens = (sint.Z gi).toNat :=
      mvcc.compactGenIdx_eq atRev ki.gens _ (by omega) Hgi.2.2 (Or.inl (by omega))
    dc_walk

end proof

end EtcdGrove
end Perennial
