/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Message__PbModelMergeFrom.lean`, by induction over the source's
responses (a response is a smaller content: `MsgC.sizeOf_resp`), each merged by the method itself. A nil
receiver panics (excluded: the decoding state owns it); a nil `src` changes nothing. Otherwise the
destination's struct is split into its fields (`typedPointsto_split`) and each field step is joined
(`wp_join`) into the field's merged state (`msgFMerge`): a set scalar copied into a fresh cell, each entry
merged into a fresh `Entry{}` (`entDecSt_zero`, `Entry.PbModelMergeFrom`) and appended, a set snapshot
merged into the destination's (a fresh `Snapshot{}` if nil: `snapDecSt_zero`, `Snapshot.PbModelMergeFrom`),
a set `Context` copied into a fresh non-nil slice (as `ConfChangeV2`'s), each response merged into a fresh
`Message{}` (`msgDecSt_zero`, the induction hypothesis) and appended, the unknown fields appended; the
fields are put back together (`typedPointsto_combine`) into the merged message's decoding state.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelMergeFrom
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelMergeFrom
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelMergeFrom

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

-- The field blocks are generated text: each `try` covers the cases where a step is or is not needed.
set_option linter.unreachableTactic false in
set_option maxHeartbeats 16000000 in
theorem raftpb.Message.PbModelMergeFrom.wp_proof
    (wp_MergeE : raftpb.Entry.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_MergeS : raftpb.Snapshot.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raftpb.Message.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  have key : ∀ (N : Nat) (cs : MsgC), sizeOf cs < N → ∀ (l : Loc) (c : MsgT) (src : Loc) (dq dqe : DFrac)
      (cap : Bool),
      {{ msgDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ msgOwnCC src dq dqe cap cs) }}
        (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelMergeFrom")) (Val #src))
      {{ RET #(); msgDecSt l (if src = null then c else msgMergeC c cs) ∗
          (⌜src = null⌝ ∨ msgOwnCC src dq dqe cap cs) }} := by
    intro N
    induction N with
    | zero => intro cs h; omega
    | succ N IH =>
    intro cs hcs l c src dq dqe cap
    rcases c with ⟨fd, rd⟩
    wp_start as ⟨Hst, Hsrc⟩
    simp only [msgDecSt]
    icases Hst with ⟨%v, %dels, %dls, Hl, DTy, DTo, DFr, DTe, DLt, DIx, De, Decap, Dents, DCo, Dsn, DRj, DRh,
      DCx, DVo, Dr, Drcap, Drs, Du, Ducap⟩
    ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
    wp_auto
    wp_if_destruct
    · exfalso; exact Hlnn rfl
    icases Hsrc with (%Hsn | Hm)
    · subst Hsn
      wp_auto
      iapply HΦ
      simp only [ite_true]
      isplitl
      · simp only [msgDecSt]
        iexists v, dels, dls
        iframe
      · ileft; ipureintro; trivial
    ihave ⟨Hm, Hrs⟩ := (msgOwnCC_unfold src dq dqe cap cs).1 $$ Hm
    iunfold msgPtsCC at Hm
    icases Hm with ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %csl, %rsl,
      %Hsnn, HTy, #CTy, HTo, #CTo, HFr, #CFr, HTe, #CTe, HLt, #CLt, HIx, #CIx, HCo, #CCo, HVo, #CVo,
      HRj, #CRj, HRh, #CRh, HE, He, #Hents, Hcap, HS, Hs, HC, #Cc, HR, Hr, #Hpb⟩
    ihave #Hpb0 := Hpb
    iunfold pbMsg at Hpb0
    icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
    ihave %Hll := BigSepL2.bigSepL2_length $$ Hents
    ihave %Hel := ownSlice_len _ _ _ $$ He
    ihave %Hrl := ownSlice_len _ _ _ $$ Hr
    -- the destination's fields, apart
    icases typedPointsto_split _ _ _ $$ Hl with Hl
    simp only [TypedPointsto.typedPointstoDef]
    icases Hl with ⟨FSt, FTy, FTo, FFr, FTe, FLt, FIx, FEn, FCo, FVo, FSn, FRj, FRh, FCx, FRs, FUf, FSc, -⟩
    simp only [decide_eq_false Hsnn]
    wp_auto
    -- `Type`
    wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HTy" ∷ src.[raftpb.Message, go!"Type"] ↦{dq} pty ∗ "FTy" ∷ l.[raftpb.Message, go!"Type"] ↦ p ∗
        "DTy" ∷ PbDec.cellOwn p (cs.f.type.or fd.type))
      at next with [m src HTy FTy DTy] as ⟨%qTy, m, src, HTy, FTy, DTy⟩
    · rcases ho : cs.f.type with _ | x
      · ihave #Hc := CTy
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.none_or]
        iframe
      · ihave #Hc := CTy
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.some_or, PbDec.cellOwn]
        iframe
    -- `To`
    wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HTo" ∷ src.[raftpb.Message, go!"To"] ↦{dq} pto ∗ "FTo" ∷ l.[raftpb.Message, go!"To"] ↦ p ∗
        "DTo" ∷ PbDec.cellOwn p (cs.f.to.or fd.to))
      at next with [m src HTo FTo DTo] as ⟨%qTo, m, src, HTo, FTo, DTo⟩
    · rcases ho : cs.f.to with _ | x
      · ihave #Hc := CTo
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.none_or]
        iframe
      · ihave #Hc := CTo
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.some_or, PbDec.cellOwn]
        iframe
    -- `From`
    wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HFr" ∷ src.[raftpb.Message, go!"From"] ↦{dq} pfr ∗ "FFr" ∷ l.[raftpb.Message, go!"From"] ↦ p ∗
        "DFr" ∷ PbDec.cellOwn p (cs.f.frm.or fd.frm))
      at next with [m src HFr FFr DFr] as ⟨%qFr, m, src, HFr, FFr, DFr⟩
    · rcases ho : cs.f.frm with _ | x
      · ihave #Hc := CFr
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.none_or]
        iframe
      · ihave #Hc := CFr
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.some_or, PbDec.cellOwn]
        iframe
    -- `Term`
    wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HTe" ∷ src.[raftpb.Message, go!"Term"] ↦{dq} pte ∗ "FTe" ∷ l.[raftpb.Message, go!"Term"] ↦ p ∗
        "DTe" ∷ PbDec.cellOwn p (cs.f.term.or fd.term))
      at next with [m src HTe FTe DTe] as ⟨%qTe, m, src, HTe, FTe, DTe⟩
    · rcases ho : cs.f.term with _ | x
      · ihave #Hc := CTe
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.none_or]
        iframe
      · ihave #Hc := CTe
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.some_or, PbDec.cellOwn]
        iframe
    -- `LogTerm`
    wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HLt" ∷ src.[raftpb.Message, go!"LogTerm"] ↦{dq} plt ∗ "FLt" ∷ l.[raftpb.Message, go!"LogTerm"] ↦ p ∗
        "DLt" ∷ PbDec.cellOwn p (cs.f.logTerm.or fd.logTerm))
      at next with [m src HLt FLt DLt] as ⟨%qLt, m, src, HLt, FLt, DLt⟩
    · rcases ho : cs.f.logTerm with _ | x
      · ihave #Hc := CLt
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.none_or]
        iframe
      · ihave #Hc := CLt
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.some_or, PbDec.cellOwn]
        iframe
    -- `Index`
    wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HIx" ∷ src.[raftpb.Message, go!"Index"] ↦{dq} pix ∗ "FIx" ∷ l.[raftpb.Message, go!"Index"] ↦ p ∗
        "DIx" ∷ PbDec.cellOwn p (cs.f.index.or fd.index))
      at next with [m src HIx FIx DIx] as ⟨%qIx, m, src, HIx, FIx, DIx⟩
    · rcases ho : cs.f.index with _ | x
      · ihave #Hc := CIx
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.none_or]
        iframe
      · ihave #Hc := CIx
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_join_done
        iexists _
        simp only [Option.some_or, PbDec.cellOwn]
        iframe
    -- the entries, each merged into a fresh entry and appended
    ihave HI : (∃ (j : Nat) (ev : Loc) (sle : GoSlice) (qle : List Loc), "i" ∷ i_ptr ↦ W64 j ∗
        "e" ∷ e_ptr ↦ ev ∗ "He" ∷ es ↦*{dqe} els ∗ "%Hj" ∷ ⌜j ≤ cs.f.entries.length⌝ ∗
        "FEn" ∷ l.[raftpb.Message, go!"Entries"] ↦ sle ∗ "De" ∷ sle ↦* qle ∗
        "Decap" ∷ ownSliceCap Loc sle (DFrac.own 1) ∗
        "Dents" ∷ ([∗list] q;e ∈ qle;fd.entries ++ (cs.f.entries.take j).map (entMergeC entEmpty),
          entDecSt q e) : IProp GF)
        $$ [i e He FEn De Decap Dents]
    · iexists 0, _, _, _
      simp only [List.take_zero, List.map_nil, List.append_nil]
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < cs.f.entries.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j es.len Hel.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, els[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, cs.f.entries[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => entRoC (GF := GF) a b) hx hen $$ Hents
      wp_apply (wp_load_slice_index (V := Loc) es (sint.Z (W64 (j : Int))) els dqe x h0) $$ [He] as He
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      ihave %Hxnn := entRoC_nn _ _ $$ Hx
      ihave Hce : entDecSt «$r0_ptr» entEmpty $$ [«$r0»]
      · iapply entDecSt_zero; iexact «$r0»
      wp_apply (wp_MergeE «$r0_ptr» entEmpty x en) $$ [Hce] as Hce
      · iframe; try (iright; iexact Hx)
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hxnn)]
      try wp_auto
      wp_apply (wp_slice_literal (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$De $Decap $Hsl2] as %s' ⟨De, Decap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), x, s', (qle ++ [«$r0_ptr»])
      rw [hw]
      iframe
      isplitr
      · ipureintro; exact hj
      have hm : fd.entries ++ (cs.f.entries.take (j + 1)).map (entMergeC entEmpty) =
          (fd.entries ++ (cs.f.entries.take j).map (entMergeC entEmpty)) ++ [entMergeC entEmpty en] := by
        rw [List.take_add_one, hen]; simp
      rw [hm]
      iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ q e => entDecSt (GF := GF) q e)).2
      iframe
    · have hc := rangeIdx_end j es.len Hel.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      rw [List.take_of_length_le (show cs.f.entries.length ≤ j by omega)]
      clear hj hc
      try wp_auto
      -- `Commit`
      wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
          "HCo" ∷ src.[raftpb.Message, go!"Commit"] ↦{dq} pco ∗ "FCo" ∷ l.[raftpb.Message, go!"Commit"] ↦ p ∗
          "DCo" ∷ PbDec.cellOwn p (cs.f.commit.or fd.commit))
        at next with [m src HCo FCo DCo] as ⟨%qCo, m, src, HCo, FCo, DCo⟩
      · rcases ho : cs.f.commit with _ | x
        · ihave #Hc := CCo
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.none_or]
          iframe
        · ihave #Hc := CCo
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.some_or, PbDec.cellOwn]
          iframe
      -- the snapshot: merged into the destination's (a fresh one if nil)
      wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
          "HS" ∷ src.[raftpb.Message, go!"Snapshot"] ↦{dq} ps ∗ "Hs" ∷ snapOptCC ps dq cs.f.snapshot ∗
          "FSn" ∷ l.[raftpb.Message, go!"Snapshot"] ↦ p ∗
          "Dsn" ∷ snapDecOpt p (snapMergeOpt fd.snapshot cs.f.snapshot))
        at next with [m src HS Hs FSn Dsn] as ⟨%qSn, m, src, HS, Hs, FSn, Dsn⟩
      · rcases ho : cs.f.snapshot with _ | s
        · iunfold snapOptCC at Hs
          icases Hs with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          simp only [snapMergeOpt, snapOptCC]
          iframe
          try (ipureintro; rfl)
        · iunfold snapOptCC at Hs
          ihave %Hp := ownSnapCC_nn _ _ _ $$ Hs
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          rcases hd : fd.snapshot with _ | d
          · iunfold snapDecOpt at Dsn
            icases Dsn with %Hdn
            rw [Hdn]
            wp_auto
            ihave Hcs := snapDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
            wp_apply +noauto (wp_MergeS «$r0_ptr» snapEmpty ps dq s) $$ [Hcs Hs] as ⟨Hcs, Hs⟩
            · iframe; try (iright; iexact Hs)
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hp)]
            icases Hs with (%Hn | Hs)
            · exfalso; exact Hp Hn
            wp_auto
            wp_join_done
            iexists _
            simp only [snapMergeOpt, snapOptCC, snapDecOpt, Option.getD]
            iframe
          · iunfold snapDecOpt at Dsn
            ihave ⟨%Hdnn, Dsn⟩ := snapDecSt_ne _ _ $$ Dsn
            simp only [decide_eq_false Hdnn]
            wp_auto
            wp_apply +noauto (wp_MergeS _ d ps dq s) $$ [Dsn Hs] as ⟨Hcs, Hs⟩
            · iframe; try (iright; iexact Hs)
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hp)]
            icases Hs with (%Hn | Hs)
            · exfalso; exact Hp Hn
            wp_auto
            wp_join_done
            iexists _
            simp only [snapMergeOpt, snapOptCC, snapDecOpt, Option.getD]
            iframe
      -- `Reject`
      wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
          "HRj" ∷ src.[raftpb.Message, go!"Reject"] ↦{dq} prj ∗ "FRj" ∷ l.[raftpb.Message, go!"Reject"] ↦ p ∗
          "DRj" ∷ PbDec.cellOwn p (cs.f.reject.or fd.reject))
        at next with [m src HRj FRj DRj] as ⟨%qRj, m, src, HRj, FRj, DRj⟩
      · rcases ho : cs.f.reject with _ | x
        · ihave #Hc := CRj
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.none_or]
          iframe
        · ihave #Hc := CRj
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.some_or, PbDec.cellOwn]
          iframe
      -- `RejectHint`
      wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
          "HRh" ∷ src.[raftpb.Message, go!"RejectHint"] ↦{dq} prh ∗ "FRh" ∷ l.[raftpb.Message, go!"RejectHint"] ↦ p ∗
          "DRh" ∷ PbDec.cellOwn p (cs.f.rejectHint.or fd.rejectHint))
        at next with [m src HRh FRh DRh] as ⟨%qRh, m, src, HRh, FRh, DRh⟩
      · rcases ho : cs.f.rejectHint with _ | x
        · ihave #Hc := CRh
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.none_or]
          iframe
        · ihave #Hc := CRh
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.some_or, PbDec.cellOwn]
          iframe
      -- `Context`: copied into a fresh non-nil slice (as `ConfChangeV2`'s)
      wp_join iprop(∃ p : GoSlice, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
          "HC" ∷ src.[raftpb.Message, go!"Context"] ↦{dq} csl ∗ "FCx" ∷ l.[raftpb.Message, go!"Context"] ↦ p ∗
          "DCx" ∷ PbDec.bytesOwn p (cs.f.context.or fd.context))
        at next with [m src HC FCx DCx] as ⟨%qCx, m, src, HC, FCx, DCx⟩
      · rcases ho : cs.f.context with _ | d
        · ihave #HCc' := Cc
          iunfold bytesC at HCc'
          try simp only
          icases HCc' with %Hcs; subst Hcs
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.none_or]
          iframe
        · ihave #HCc' := Cc
          iunfold bytesC at HCc'
          try simp only
          icases HCc' with ⟨%Hcs, #Hcsb⟩
          try wp_auto
          simp only [decide_eq_false Hcs, Bool.not_false]
          wp_auto
          wp_apply (wp_slice_literal_nonnull (V := w8) [])
          isplitr
          · ipureintro; rfl
          iintro %p %Hpn ⟨Hsl, Hslc⟩
          wp_auto
          ihave %Hdl := ownSlice_len _ _ _ $$ Hcsb
          by_cases hb : d = []
          · subst hb
            have hdl0 : csl.len = W64 0 := by simp at Hdl; word
            have hsz : (W64 (go.arrayLiteralSize ([] : List keyed_element)) : w64) = W64 0 := rfl
            rw [hsz] at *
            wp_bind
            iapply (wp_slice_append_fits (V := w8) (slice.mk p (W64 0) (W64 0)) csl _
              ⟨show 0 ≤ sint.Z (W64 0) by decide, by rw [hdl0]; decide⟩
              (by rw [hdl0]; show sint.Z (W64 0) + sint.Z (W64 0) ≤ sint.Z (W64 0); decide))
            wp_apply (wp_slice_copy_of_len_zero (V := w8) _ csl hdl0)
            isplitr
            · ipureintro; exact isPanic_intoVal _
            imodintro
            wp_auto
            rw [hdl0]
            have hptr : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).ptr = p := by
              simp only [slice.slice, sliceIndexRef]
              rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
            have hSl : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).len = W64 0 := by
              simp only [slice.slice]; decide
            have hSc : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).cap = W64 0 := by
              simp only [slice.slice]; decide
            have hdnn : slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ≠ slice.nil := by
              intro e; apply Hpn; rw [← hptr, e]; rfl
            ihave Hd' : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ↦* ([] : List w8))
              $$ []
            · iapply ownSlice_empty (V := w8) (DFrac.own 1) _ (by rw [hSl]; rfl) (by rw [hSc]; decide)
              rw [hptr]
              iapply array_empty _ _ Hpn
            wp_join_done
            iexists _
            simp only [Option.some_or, PbDec.bytesOwn]
            iframe
            isplitr
            · ipureintro; exact hdnn
            iexact Hd'
          · wp_apply wp_slice_append $$ [$Hsl $Hslc $Hcsb] as %d' ⟨Hd', Hdcap, -⟩
            ihave %Hdl' := ownSlice_len _ _ _ $$ Hd'
            have hdnn : d' ≠ slice.nil := by
              intro e; apply hb
              apply List.eq_nil_of_length_eq_zero
              have h1 := Hdl'.1
              rw [e, List.nil_append] at h1
              rw [h1]; rfl
            try wp_auto
            wp_join_done
            iexists _
            simp only [Option.some_or, PbDec.bytesOwn, List.nil_append]
            iframe
            isplitr
            · ipureintro; exact hdnn
            iexact Hd'
      -- `Vote`
      wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
          "HVo" ∷ src.[raftpb.Message, go!"Vote"] ↦{dq} pvo ∗ "FVo" ∷ l.[raftpb.Message, go!"Vote"] ↦ p ∗
          "DVo" ∷ PbDec.cellOwn p (cs.f.vote.or fd.vote))
        at next with [m src HVo FVo DVo] as ⟨%qVo, m, src, HVo, FVo, DVo⟩
      · rcases ho : cs.f.vote with _ | x
        · ihave #Hc := CVo
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.none_or]
          iframe
        · ihave #Hc := CVo
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_join_done
          iexists _
          simp only [Option.some_or, PbDec.cellOwn]
          iframe
      -- the responses, each merged into a fresh message (the induction hypothesis) and appended
      ihave HI : (∃ (j : Nat) (ev : Loc) (slr : GoSlice) (qlr : List Loc), "i" ∷ i_ptr ↦ W64 j ∗
          "e" ∷ e_ptr ↦ ev ∗ "Hr" ∷ rsl ↦*{dq} cs.resps.map Prod.fst ∗ "Hrs" ∷ respsOwnCC dq cs.resps ∗
          "%Hj" ∷ ⌜j ≤ cs.resps.length⌝ ∗
          "FRs" ∷ l.[raftpb.Message, go!"Responses"] ↦ slr ∗ "Dr" ∷ slr ↦* qlr ∗
          "Drcap" ∷ ownSliceCap Loc slr (DFrac.own 1) ∗
          "Drs" ∷ respsDecSt qlr (rd ++ (cs.resps.take j).map fun r => msgMergeC msgEmpty r.2) : IProp GF)
          $$ [i e Hr Hrs FRs Dr Drcap Drs]
      · iexists 0, _, _, _
        simp only [List.take_zero, List.map_nil, List.append_nil]
        iframe
        ipureintro; omega
      wp_for HI
      by_cases hj : j < cs.resps.length
      · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j rsl.len Hrl.2 (by simp at Hrl; omega)
        simp only [decide_eq_true hc, ↓reduceIte]
        try simp only [_root_.decide_true, ↓reduceIte]
        wp_auto
        simp only [h0, hc, _root_.and_self, ↓reduceIte]
        obtain ⟨⟨p, r⟩, hpr⟩ : ∃ pr, cs.resps[j]? = some pr := ⟨_, List.getElem?_eq_getElem hj⟩
        have hx : (cs.resps.map Prod.fst)[j]? = some p := by simp [hpr]
        ihave ⟨Hx, Hback⟩ := respsOwnCC_acc dq cs.resps j p r hpr $$ Hrs
        ihave ⟨%Hxnn, Hx⟩ := msgOwnCC_nn _ _ _ _ _ $$ Hx
        wp_apply (wp_load_slice_index (V := Loc) rsl (sint.Z (W64 (j : Int))) _ dq p h0) $$ [Hr] as Hr
        · iframe; ipureintro; rw [hsj]; exact hx
        try wp_auto
        ihave Hcz := msgDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
        wp_apply +noauto (IH r (by have := MsgC.sizeOf_resp' hpr; omega) «$r0_ptr» msgEmpty p dq dq false)
          $$ [Hcz Hx] as ⟨Hcz, Hx⟩
        · iframe; try (iright; iexact Hx)
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hxnn)]
        icases Hx with (%Hn | Hx)
        · exfalso; exact Hxnn Hn
        ihave Hrs := Hback $$ Hx
        try wp_auto
        wp_apply (wp_slice_literal (V := Loc) [«$r0_ptr»])
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Dr $Drcap $Hsl2] as %s' ⟨Dr, Drcap, -⟩
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), p, s', (qlr ++ [«$r0_ptr»])
        rw [hw]
        iframe
        isplitr
        · ipureintro; exact hj
        have hm : rd ++ (cs.resps.take (j + 1)).map (fun r => msgMergeC msgEmpty r.2) =
            (rd ++ (cs.resps.take j).map (fun r => msgMergeC msgEmpty r.2)) ++ [msgMergeC msgEmpty r] := by
          rw [List.take_add_one, hpr]; simp
        rw [hm]
        iapply respsDecSt_snoc
        iframe
      · have hc := rangeIdx_end j rsl.len Hrl.2 (by simp at Hrl; omega) (by simp at Hrl; omega)
        simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
        have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
        try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
        rw [List.take_of_length_le (show cs.resps.length ≤ j by simp at Hrl; omega)]
        clear hj hc
        try wp_auto

        -- the unknown fields
        ihave %Hul := ownSlice_len _ _ _ $$ HUs
        try wp_auto
        wp_if_destruct
        all_goals first
          | (wp_apply wp_slice_append $$ [$Du $Ducap $HUs] as %u' ⟨Du, Ducap, -⟩
             try wp_auto)
          | (have hu0 : cs.f.uf = [] := by
               apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
             ihave Du : v.unknownFields' ↦* (fd.uf ++ cs.f.uf) $$ [Du]
             · rw [hu0, List.append_nil]; iexact Du)
        -- the merged message, the source given back
        all_goals
          iapply HΦ
          rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
          isplitr [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
          · rw [msgMergeC_eq]
            simp only [msgDecSt, msgFMerge, MsgT.f_mk, MsgT.resps_mk]
            iexists (raftpb.Message.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _), _, _
            isplitl [FSt FTy FTo FFr FTe FLt FIx FEn FCo FVo FSn FRj FRh FCx FRs FUf FSc]
            · iapply typedPointsto_combine _ _ _ Hlnn
              simp only [TypedPointsto.typedPointstoDef]
              iframe
            simp only
            iframe
          · iright
            iapply (msgOwnCC_unfold src dq dqe cap cs).2
            iframe Hrs
            iapply (msgPtsCC_fold src dq dqe cap cs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsnn)
              $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                HS Hs HC Cc HR Hr Hpb

  intro l c src dq dqe cap cs
  exact key _ cs (Nat.lt_succ_self _) l c src dq dqe cap

end proof

end EtcdGrove
end Perennial
