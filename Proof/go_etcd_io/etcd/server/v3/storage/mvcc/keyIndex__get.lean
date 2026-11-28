/-
Proof of `Spec/.../mvcc/keyIndex__get.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.keyIndex__get
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.keyIndex__isEmpty
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.keyIndex__findGeneration
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.generation__isEmpty
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.generation__walk
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Panic

@[expose] public section

set_option linter.unusedSectionVars false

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

theorem mvcc.keyIndex.get.wp_proof
    (hIE : mvcc.keyIndex.isEmpty.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hFG : mvcc.keyIndex.findGeneration.spec (GF := GF) (hG := hG))
    (hGE : mvcc.generation.isEmpty.spec (GF := GF) (hG := hG))
    (hW : mvcc.generation.walk.spec (GF := GF) (hG := hG)) :
    mvcc.keyIndex.get.spec (GF := GF) (hG := hG) := by
  intro LP p gs ki k dq lg atRev e
  wp_start as ⟨#Hlg, #Hkey, Hki, #Herr⟩
  wp_auto
  wp_apply (hIE LP p gs ki dq) $$ [Hki] as Hki
  · iframe Hki
  cases Hne : mvcc.kiIsEmpty ki
  rotate_left
  · -- an empty key index: `lg.Panic(...)`
    wp_auto
    iunfold mvcc.kiKey at Hkey
    icases Hkey with ⟨%ks, #Hks, #Hk⟩
    wp_load
    wp_apply wp_bytes_to_string ks k DFrac.discard $$ [$Hk] as -
    wp_apply hZS _ _ as %f1 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hPanic lg _ _ $$ [] as %r %Hr
    · iexact Hlg
    subst Hr
    wp_auto
    iapply HΦ
    simp only [↓reduceIte]
    isplitr
    · ipureintro; trivial
    iexact Hki
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_apply (hFG LP p gs ki dq atRev) $$ [Hki] as Hki
  · iframe Hki
  cases hfg : mvcc.kiFindGen ki atRev with
  | none =>
    -- no generation: the key is absent
    simp only [mvcc.genPtr]
    wp_apply (hGE.1 null rfl)
    have hV : ∀ cs ld, mvcc.kiGetValL ki atRev (GoInterface.ok e) cs ld =
      PairV (PairV (PairV (PairV #(zero_val Revision) #(zero_val Revision)) #(W64 0)) #(W64 0))
        #(GoInterface.ok e) :=
      fun cs ld => by simp [mvcc.kiGetValL, mvcc.kiGet, hfg]
    have hG0 : mvcc.kiGet ki atRev = none := by simp [mvcc.kiGet, hfg]
    simp only [hV, hG0, reduceCtorEq, false_implies, implies_true, and_true, exists_const]
    wp_end
  | some gi =>
    simp only [mvcc.genPtr]
    have Hgi := mvcc.kiFindGen_lt hfg
    obtain ⟨gm, Hgm⟩ : ∃ gm, ki.gens[gi]? = some gm := ⟨_, List.getElem?_eq_getElem Hgi⟩
    have Hgd : ki.gens.getD gi mvcc.Gen.empty = gm := by simp [List.getD_eq_getElem?_getD, Hgm]
    iunfold mvcc.ownKi at Hki
    icases Hki with ⟨Hmod, Hgs, Hgens⟩
    icases mvcc.ownGens_acc gs ki.gens dq gi gm Hgm $$ Hgens with ⟨%gv, Hel, Hg, Hback⟩
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hel
    wp_apply (hGE.2 LP _ gv gm dq) $$ [Hel Hg] as ⟨Hel, Hg⟩
    · iframe; ipureintro; exact Hnn
    wp_if_destruct
    · -- an empty generation: the key is absent
      ispecialize Hback $$ %gv %gm Hel Hg
      rw [mvcc.set_same Hgm]
      have hV : ∀ cs ld, mvcc.kiGetValL ki atRev (GoInterface.ok e) cs ld =
        PairV (PairV (PairV (PairV #(zero_val Revision) #(zero_val Revision)) #(W64 0)) #(W64 0))
          #(GoInterface.ok e) :=
        fun cs ld => by simp only [mvcc.kiGetValL, mvcc.kiGet, hfg, Hgd, Hif, ↓reduceIte]
      have hG0 : mvcc.kiGet ki atRev = none := by simp only [mvcc.kiGet, hfg, Hgd, Hif, ↓reduceIte]
      simp only [hV, hG0, reduceCtorEq, false_implies, implies_true, and_true, exists_const]
      iapply HΦ
      iunfold mvcc.ownKi
      iframe Hmod Hgs Hback
      ipureintro; rfl
    · -- walk the generation for the last revision at or before `atRev`
      ipersist atRev
      have hne : gm.revs ≠ [] := Hif
      wp_apply (hW LP (sliceIndexRef generation (gi : Int) gs) gv gm dq _
        (mvcc.pAbove atRev) iprop(True) (fun _ => iprop(True))) $$ [Hel Hg] as ⟨Hel, Hg, -⟩
      · iframe Hel Hg
        isplitl []
        · iapply mvcc.walkFnSpecR_of_pure
          iunfold mvcc.walkFnSpec
          imodintro
          iintro %r
          wp_start
          wp_auto
          simp only [mvcc.pAbove, mvcc.revOf_main]
          by_cases h : sint.Z atRev < sint.Z r.Main'
          · simp only [h, _root_.decide_true]; wp_end
          · simp only [h, _root_.decide_false]; wp_end
        itrivial
      obtain ⟨n, hn⟩ : ∃ n, n = mvcc.genWalk gm.revs (mvcc.pAbove atRev) :=
        ⟨_, rfl⟩
      have Hrange := mvcc.genWalk_range gm.revs (mvcc.pAbove atRev)
      rw [← hn] at Hrange
      rw [← hn]
      iunfold mvcc.ownGen at Hg
      icases Hg with ⟨%Hfields, %rls, %Hrls, %HrlP, Hrevs, Hcap⟩
      ihave %Hrlen := ownSlice_len _ _ _ $$ Hrevs
      rw [mvcc.rls_length Hrls] at Hrlen
      wp_if_destruct
      · -- every revision is above `atRev`: the key is absent
        have Hw : mvcc.genWalk gm.revs (mvcc.pAbove atRev) = -1 := by
          rw [← hn]; have := Hif; word
        ihave Hg : iprop(mvcc.ownGen LP gv gm dq) $$ [Hrevs Hcap]
        · iunfold mvcc.ownGen; iframe Hrevs Hcap; ipureintro; exact ⟨Hfields, Hrls, HrlP⟩
        ispecialize Hback $$ %gv %gm Hel Hg
        rw [mvcc.set_same Hgm]
        have hV : ∀ cs ld, mvcc.kiGetValL ki atRev (GoInterface.ok e) cs ld =
          PairV (PairV (PairV (PairV #(zero_val Revision) #(zero_val Revision)) #(W64 0)) #(W64 0))
            #(GoInterface.ok e) :=
          fun cs ld => by simp only [mvcc.kiGetValL, mvcc.kiGet, hfg, Hgd, hne, Hw, ↓reduceIte]
        have hG0 : mvcc.kiGet ki atRev = none := by simp only [mvcc.kiGet, hfg, Hgd, hne, Hw, ↓reduceIte]
        simp only [hV, hG0, reduceCtorEq, false_implies, implies_true, and_true, exists_const]
        iapply HΦ
        iunfold mvcc.ownKi
        iframe Hmod Hgs Hback
        ipureintro; rfl
      · -- the revision at `n`
        have Hw0 : 0 ≤ n := by
          have hne1 : n ≠ -1 := fun h => Hif (by rw [h])
          omega
        have Hnlt : n.toNat < gm.revs.length := by omega
        have Hbn : 0 ≤ sint.Z (W64 n) ∧ sint.Z (W64 n) < sint.Z gv.revs'.len := by word
        icases mvcc.gen_split _ _ _ $$ Hel with ⟨Hver, Hcreated, Hrevsf, -⟩
        wp_auto
        simp only [Hbn, _root_.and_self, ↓reduceIte]
        have Hel' : (List.map mvcc.revVal gm.revs)[(sint.Z (W64 n)).toNat]? =
            some (mvcc.revVal (gm.revs.getD n.toNat mvcc.Rev.zero)) := by
          rw [List.getElem?_map, show (sint.Z (W64 n)).toNat = n.toNat by word,
            List.getD_eq_getElem?_getD]
          obtain ⟨r, hr⟩ : ∃ r, gm.revs[n.toNat]? = some r := ⟨_, List.getElem?_eq_getElem Hnlt⟩
          rw [hr]; rfl
        obtain ⟨rl, Hrl, Hrlv⟩ := mvcc.rls_get Hrls Hel'
        icases ownSlice_elem_acc (sint.Z (W64 n)) _ gv.revs' dq _ Hbn.1 Hrl $$ Hrevs
          with ⟨Hrel, Hrback⟩
        icases mvcc.rl_split1 _ _ _ $$ Hrel with ⟨HR1, HL1, %Hlnn⟩
        wp_auto
        simp only [Hbn, _root_.and_self, ↓reduceIte]
        wp_auto
        ihave Hrel := mvcc.rl_combine1 _ _ dq Hlnn $$ [HR1 HL1]
        · iframe HR1 HL1
        ispecialize Hrback $$ %_ Hrel
        rw [mvcc.set_same Hrl, Hrlv]
        irename Hrback => Hrevs
        ihave Hel := mvcc.gen_combine (sliceIndexRef generation (gi : Int) gs) gv dq Hnn
          $$ [Hver Hcreated Hrevsf]
        · iframe Hver Hcreated Hrevsf
        ihave Hg : iprop(mvcc.ownGen LP gv gm dq) $$ [Hrevs Hcap]
        · iunfold mvcc.ownGen; iframe Hrevs Hcap; ipureintro; exact ⟨Hfields, Hrls, HrlP⟩
        ispecialize Hback $$ %gv %gm Hel Hg
        rw [mvcc.set_same Hgm]
        have hne1 : n ≠ -1 := fun h => Hif (by rw [h])
        have hV : mvcc.kiGetValL ki atRev (GoInterface.ok e) gv.created'.Sub' rl.leaseID' =
          PairV (PairV (PairV (PairV #(mvcc.revVal (gm.revs.getD n.toNat mvcc.Rev.zero)) #gv.created')
            #(gv.ver' - (gv.revs'.len - W64 n - W64 1))) #rl.leaseID') #(GoInterface.nil) := by
          simp only [mvcc.kiGetValL, mvcc.kiGet, hfg, Hgd, hne, ↓reduceIte, ← hn, hne1]
          rw [← Hfields.2, mvcc.revVal_eta,
            show gm.ver - W64 ((gm.revs.length : Int) - (n.toNat : Int) - 1) =
              gv.ver' - (gv.revs'.len - W64 n - W64 1) by rw [Hfields.1]; word]
        iapply HΦ
        iunfold mvcc.ownKi
        iframe Hmod Hgs Hback
        ipureintro
        refine ⟨_, _, hV.symm, fun x hx => ?_⟩
        have hP := HrlP rl (List.mem_of_getElem? Hrl)
        rw [Hrlv] at hP
        simp only [mvcc.kiGet, hfg, Hgd, hne, ↓reduceIte, ← hn, hne1, Option.some.injEq] at hx
        rw [← hx]; exact hP

end proof

end EtcdGrove
end Perennial
