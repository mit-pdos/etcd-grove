/- The generic io.Copy loop with a reader that reveals its bytes as they
arrive. The destination's current size bounds the next read even though
the total size of the input stream is unknown. -/
module

public import Proof.io.CopyPart
public import Proof.io.ReaderStream

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [os.Assumptions]

/-- On success, the reader's final state and EOF evidence refer to the bytes
actually written to the destination. On failure retain the whole file
and enough information to format the error returned by Read or Write. -/
def io.streamCopied (bf : Loc) (i : Ino) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n : w64) (err : GoInterface) : IProp GF :=
  iprop((∃ bs : List w8, ⌜err = interface.nil ∧ sint.Z n = bs.length⌝ ∗
      os.ownOff bf (W64 bs.length) ∗ io.copyDst i (· = bs) ∗ S bs ∗
      ∃ eof : GoInterface, globalAddr _root_.Perennial.io.EOF ↦□ eof ∗ io.errAt E bs eof) ∨
    (⌜err ≠ interface.nil⌝ ∗ fmtErrorOkOrNil err ∗ ∃ o, os.ownOff bf o ∗ trFile i False))

omit [os.Assumptions] in
theorem io.streamCopied_failed (bf : Loc) (i : Ino) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n o : w64) (err : GoInterface) (bs : List w8)
    (hE : ∀ r e, E r e ⊢ fmtErrorOkOrNil e) (he : err ≠ interface.nil) :
    io.errAt E bs err ∗ os.ownOff bf o ∗ io.copyDst i (· = bs) ⊢ io.streamCopied bf i S E n err := by
  iintro ⟨#Her, Ho, Hd⟩
  unfold io.streamCopied
  iright; iframe %he
  isplitr
  · iunfold io.errAt at Her
    icases Her with ⟨(%hnil | #He), -⟩
    · exact absurd hnil he
    iapply hE bs err $$ He
  iexists o; iframe Ho
  iapply io.copyDst_trFile $$ Hd

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem io.wp_copyGenericStream (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd)
    (ri : GoInterfaceOk) (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF)
    (hE : ∀ bs e, E bs e ⊢ fmtErrorOkOrNil e)
    (hfdd : 0 ≤ fdd.toInt) (hwr : dd.writable = true)
    (hwt : go.typeSetContains ri.ty _root_.Perennial.io.WriterTo.ty = false)
    (hlr : ri.ty ≠ go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty) :
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      os.ownOff bf (W64 0) ∗ io.copyDst dd.ino (· = []) ∗ io.readerStream ri S E ∗ S [] }}
    (App (App (Val (@! _root_.Perennial.io.Copy))
      (Val #(interface.mkOk os.fileWithoutReadFrom.ty #(os.fileWithoutReadFrom.mk os.noReadFrom.mk bf))))
      (Val #(GoInterface.ok ri)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      io.streamCopied bf dd.ino S E n err }} := by
  wp_start as ⟨#Hinv, #Hio, Hbf, Hfdd, Hod, Hdst, #Hrd, HS⟩
  iunfold io.readerStream at Hrd
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, #HSW, #HIW, -, #HEOF, -⟩
  iunfold errors.newVar at HSW HIW HEOF
  icases HSW with ⟨%xsw, #HSW, -⟩
  icases HIW with ⟨%xiw, #HIW, -⟩
  icases HEOF with ⟨%xeof, #HEOF, -⟩
  have hrf : go.typeSetContains os.fileWithoutReadFrom.ty _root_.Perennial.io.ReaderFrom.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  simp only [hwt]
  wp_auto
  simp only [hrf]
  wp_auto
  simp only [hlr, ↓reduceIte, _root_.decide_false]
  wp_auto
  wp_apply (wp_slice_make2 (V := w8) (W64 32768)) as %sl ⟨Hsl, -⟩
  · ipureintro; decide
  ihave HI : (∃ (bs bv : List w8),
      "written" ∷ written_ptr ↦ W64 bs.length ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗
      "buf" ∷ buf_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* bv ∗ "HS" ∷ S bs ∗
      "Hbf" ∷ os.ownFile bf fdd nd (DFrac.own 1) ∗ "Hfdd" ∷ osFd fdd (DFrac.own 1) dd ∗
      "Hod" ∷ os.ownOff bf (W64 bs.length) ∗ "Hdst" ∷ io.copyDst dd.ino (· = bs) ∗
      "%Hbv" ∷ ⌜bv.length = 32768⌝ : IProp GF)
      $$ [written err buf Hsl HS Hbf Hfdd Hod Hdst]
  · iexists [], _
    simp only [List.length_nil, Int.natCast_zero]
    iframe
    ipureintro; rw [List.length_replicate]
  wp_for HI
  try simp only [_root_.decide_true, ↓reduceIte]
  try wp_auto
  iapply io.wp_copyDst_size _ _ rfl dd.ino bs $$ Hdst
  iintro %hsize Hdst
  unfold maxBytes at hsize
  wp_apply Hrd $$ %bs %sl %bv [HS Hsl] as %nr %er ⟨%ys, %hy, #Her, Hsl, HS⟩
  · iframe HS Hsl
    ipureintro; omega
  obtain ⟨hn, hle⟩ := hy
  have hnr : nr = W64 ys.length := by word
  subst nr
  have hkZ : sint.Z (W64 (ys.length : Int)) = ys.length := hn
  have hsk : sint.nat (W64 (ys.length : Int)) = ys.length := by
    have : sint.nat (W64 (ys.length : Int)) = (sint.Z (W64 (ys.length : Int))).toNat := rfl
    rw [this, hkZ]; simp
  have hz0 : sint.Z (W64 0) = 0 := rfl
  ihave #Hty := Her
  iunfold io.errAt at Hty
  icases Hty with ⟨-, %hpt⟩
  wp_if_destruct
  · rw [hz0, hkZ] at Hif
    ihave %Hwf := ownSlice_wf $$ Hsl
    ihave %Hlen := ownSlice_len $$ Hsl
    have hrl : (ys ++ bv.drop ys.length).length = 32768 := by
      simp only [List.length_append, List.length_drop]; omega
    have hsll : sint.Z sl.len = 32768 := by
      have h1 := Hlen.1; have h2 := Hlen.2
      simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (ys.length : Int)) ∧
        sint.Z (W64 (ys.length : Int)) ≤ sint.Z sl.cap := by
      rw [hz0, hkZ]; refine ⟨Int.le_refl _, by omega, ?_⟩
      have := Hwf.2; simp only [sint.Z] at this hsll ⊢; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    rw [method_unfold (t := os.fileWithoutReadFrom.ty) (m := go!"Write")]
    wp_call
    icases (ownSlice_split_all (W64 (ys.length : Int)) sl _ _
      ⟨by rw [hkZ]; omega, by rw [hkZ, hsll]; omega⟩).1 $$ Hsl with ⟨Hs1, Hs2⟩
    have hdata : (ys ++ bv.drop ys.length).take (sint.nat (W64 (ys.length : Int))) = ys := by
      rw [hsk, List.take_left]
    rw [hdata]
    wp_apply (os.File.Write.wp_part bf fdd nd dd _ ys bs hfdd hwr (by omega) (by omega))
      $$ [$Hinv $Hbf $Hfdd $Hod $Hs1 $Hdst] as %nw %ew ⟨Hbf, Hfdd, Hs1, Hw⟩
    icases Hw with (⟨%hs, Hod, Hdst⟩ | ⟨%hew, #Hew, %o, Hod, Hf⟩)
    · obtain ⟨rfl, rfl⟩ := hs
      rw [decide_eq_false (show ¬ sint.Z (W64 (ys.length : Int)) < sint.Z (W64 0) by omega)]
      wp_auto
      rw [decide_eq_false (show ¬ sint.Z (W64 (ys.length : Int)) < sint.Z (W64 (ys.length : Int)) by omega)]
      wp_auto
      have hadd : W64 (bs.length : Int) + W64 (ys.length : Int) = W64 (bs ++ ys).length := by
        rw [os.cfr_W64_addI, List.length_append, Int.natCast_add]
      rw [hadd]
      rcases er with ei | _
      · obtain ⟨ty, v⟩ := ei
        wp_auto
        by_cases hty : ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty
        · obtain ⟨l', hl'⟩ := hpt ⟨ty, v⟩ _ rfl hty
          simp only at hl'
          subst hty hl'
          simp only [↓reduceIte]
          wp_auto
          wp_if_destruct
          · wp_for_post
            iapply HΦ
            iframe Hbf Hfdd
            unfold io.streamCopied
            ileft
            iexists (bs ++ ys)
            iframe Hod Hdst HS
            isplitr
            · ipureintro
              exact ⟨rfl, (os.cfr_natZ _ (by rw [List.length_append]; omega)).1⟩
            subst Hif
            iexists _
            iframe HEOF Her
          · wp_for_post
            iapply HΦ
            iframe Hbf Hfdd
            iapply io.streamCopied_failed _ _ _ _ _ _ _ _ hE (by intro h; cases h) $$ [$Her $Hod $Hdst]
        · simp only [hty, ↓reduceIte]
          wp_auto
          wp_for_post
          iapply HΦ
          iframe Hbf Hfdd
          iapply io.streamCopied_failed _ _ _ _ _ _ _ _ hE (by intro h; cases h) $$ [$Her $Hod $Hdst]
      · wp_auto
        wp_for_post
        iframe
        iexists (bs ++ ys), (ys ++ (ys ++ bv.drop ys.length).drop (sint.nat (W64 (ys.length : Int))))
        iframe
        isplitl [Hs1 Hs2]
        · have e := ownSlice_combine (GF := GF) (V := w8) (W64 (ys.length : Int)) sl
            (DFrac.own 1) ys ((ys ++ bv.drop ys.length).drop (sint.nat (W64 (ys.length : Int))))
            (W64 0) sl.len ⟨by rw [hsk]; rfl, by decide, by omega, by omega⟩
          iapply ownSlice_trivial_slice_2
          iapply e $$ Hs1 Hs2
        ipureintro
        simp only [List.length_append, List.length_drop, hsk]; omega
    · rcases ew with ei | _
      rotate_left
      · exact absurd rfl hew
      wp_if_destruct
      all_goals
        repeat (first | wp_if_destruct | wp_auto)
      all_goals
        wp_for_post
        iapply HΦ
        iframe Hbf Hfdd
        unfold io.streamCopied
        iright
        isplitr
        · ipureintro; intro h; cases h
        isplitr
        · iexact Hew
        iexists o
        iframe Hod Hf
  · rw [hz0, hkZ] at Hif
    have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ys
    simp only [List.length_nil, List.append_nil, List.drop_zero, List.nil_append] at *
    rcases er with ei | _
    · obtain ⟨ty, v⟩ := ei
      wp_auto
      by_cases hty : ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty
      · obtain ⟨l', hl'⟩ := hpt ⟨ty, v⟩ _ rfl hty
        simp only at hl'
        subst hty hl'
        simp only [↓reduceIte]
        wp_auto
        wp_if_destruct
        · wp_for_post
          iapply HΦ
          iframe Hbf Hfdd
          unfold io.streamCopied
          ileft
          iexists bs
          iframe Hod Hdst HS
          isplitr
          · ipureintro; exact ⟨rfl, (os.cfr_natZ _ (by omega)).1⟩
          subst Hif
          iexists _
          iframe HEOF Her
        · wp_for_post
          iapply HΦ
          iframe Hbf Hfdd
          iapply io.streamCopied_failed _ _ _ _ _ _ _ _ hE (by intro h; cases h) $$ [$Her $Hod $Hdst]
      · simp only [hty, ↓reduceIte]
        wp_auto
        wp_for_post
        iapply HΦ
        iframe Hbf Hfdd
        iapply io.streamCopied_failed _ _ _ _ _ _ _ _ hE (by intro h; cases h) $$ [$Her $Hod $Hdst]
    · wp_auto
      wp_for_post
      iframe
      iexists bs, bv
      iframe
      ipureintro; exact Hbv

end Perennial.EtcdGrove
