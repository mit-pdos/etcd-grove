/-
`(*PageWriter).Write` (see `Spec/go_etcd_io/etcd/pkg/v3/ioutil/PageWriter__Write.lean`).
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.PageWriter__Write
public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.PageWriter__Flush

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -3% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- `Write` when `p` fits below the watermark: it is copied into the buffer (the first branch). -/
theorem ioutil.PageWriter.Write.wp_proofFits (pw : Loc) (wi : GoInterfaceOk) (W : List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (ok : List w8 → Prop) (out pend : List w8) (p : GoSlice) (xs : List w8) (dq : DFrac)
    (hxs : xs.length < 2 ^ 62) (hfit : pend.length + xs.length ≤ 131072) :
    ⊢ io.writerStreamPNE wi ok W B -∗
    {{ ioutil.ownPageWriter pw wi pend ∗ W out ∗ p ↦*{dq} xs }}
      (App (Val (pw @!! go.GoType.PointerType go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.ty @!!
        go!"Write")) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜err = GoInterface.nil ∧ sint.Z n = xs.length⌝ ∗
        W out ∗ ioutil.ownPageWriter pw wi (pend ++ xs) ∗ p ↦*{dq} xs }} := by
  iintro #Hw
  wp_start as ⟨Hpw, Hout, Hp⟩
  iunfold ioutil.ownPageWriter at Hpw
  icases Hpw with ⟨%v, %bs, Hv, Hbuf, %Hwf⟩
  obtain ⟨Hwv, Hwm, Hok, Hpend⟩ := Hwf
  obtain ⟨w, off, pB, bb, buf, wm⟩ := v
  simp only at Hwv Hwm Hok Hpend
  subst Hwv Hwm Hpend
  dsimp only
  ihave %Hblen := ownSlice_len _ _ _ $$ Hbuf
  ihave %Hbwf := ownSlice_wf _ _ _ $$ Hbuf
  ihave %Hplen := ownSlice_len _ _ _ $$ Hp
  ihave %Hpwf := ownSlice_wf _ _ _ $$ Hp
  have hbbw := ioutil.pwOk_bb_le Hok
  obtain ⟨hpB, hpBle, hoff0, hoff1, hbb0, -, -, hlen⟩ := Hok
  simp only [ioutil.wmBytes] at hpBle hbbw hlen
  have hbl : sint.Z buf.len = 131072 + sint.Z pB := by
    have := Hblen.1; word
  have hpl : sint.Z p.len = xs.length := by
    have := Hplen.1; word
  have hm0 := Int.emod_nonneg (sint.Z off + sint.Z bb) (by omega : sint.Z pB ≠ 0)
  have hm1 := Int.emod_lt_of_pos (sint.Z off + sint.Z bb) hpB
  have hbbn : (sint.nat bb : Int) = sint.Z bb := by
    have : sint.nat bb = (sint.Z bb).toNat := rfl; omega
  have hbblt : sint.Z bb ≤ (bs.length : Int) := by omega
  have htk : (bs.take (sint.nat bb)).length = sint.nat bb := by
    rw [List.length_take]; omega
  rw [htk] at hfit
  wp_auto
  wp_if_destruct
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by refine ⟨hbb0, ?_, Hbwf.2⟩; omega))]
    have hsp : 0 ≤ sint.Z bb ∧ sint.Z bb ≤ sint.Z buf.len := ⟨hbb0, by omega⟩
    icases (ownSlice_split_all (V := w8) bb buf _ bs hsp).1 $$ Hbuf with ⟨Hb1, Hb2⟩
    wp_auto
    wp_apply wp_slice_copy (V := w8) _ _ p xs dq $$ [Hb2 Hp] as %c ⟨%Hc, Hb2, Hp⟩
    · iframe
    have hdl : xs.length ≤ (bs.drop (sint.nat bb)).length := by
      rw [List.length_drop]; omega
    rw [List.take_of_length_le hdl]
    ihave Hbuf := (ownSlice_split_all (V := w8) bb buf _
      (bs.take (sint.nat bb) ++ (xs ++ (bs.drop (sint.nat bb)).drop xs.length)) hsp).2 $$ [Hb1 Hb2]
    · rw [List.take_left' htk, List.drop_left' htk]; iframe
    wp_auto
    dsimp only
    have hsum : sint.Z (bb + p.len) = sint.Z bb + xs.length := by word
    have hsumn : sint.nat (bb + p.len) = sint.nat bb + xs.length := by
      have : sint.nat (bb + p.len) = (sint.Z (bb + p.len)).toNat := rfl; omega
    iapply HΦ
    iframe
    isplitr
    · ipureintro; exact ⟨rfl, hpl⟩
    iunfold ioutil.ownPageWriter
    iexists _, _
    iframe Hv
    dsimp only
    iframe
    ipureintro
    refine ⟨rfl, rfl, ioutil.pwOk_of_le hpB hpBle hoff0 hoff1 (by omega) (by simp only [ioutil.wmBytes]; omega) ?_, ?_⟩
    · simp only [List.length_append, List.length_take, List.length_drop, ioutil.wmBytes]; omega
    · rw [hsumn, ← List.append_assoc]
      exact (List.take_left' (by rw [List.length_append, htk])).symm
  · exfalso; apply Hif; word

set_option maxHeartbeats 1000000 in
theorem go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Write.wp_proofNE
    (wp_Flush : go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Flush.specNE (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Write.specNE (GF := GF) (hG := hG) := by
  intro pw wi W B ok out pend p xs dq hxs hpc hok
  by_cases hfit : pend.length + xs.length ≤ 131072
  · iintro #Hw
    ihave #Hf := ioutil.PageWriter.Write.wp_proofFits pw wi W B ok out pend p xs dq hxs hfit $$ Hw
    iintro !> %Φ Hpre HΦ
    iapply Hf $$ Hpre
    iintro !> %n %err ⟨%Hr, Hout, Hpw, Hp⟩
    iapply HΦ
    iexists pend ++ xs
    iframe Hpw Hp
    ileft
    iexists []
    rw [List.append_nil]
    iframe Hout
    ipureintro
    exact ⟨Hr.1, rfl, Hr.2⟩
  iintro #Hw
  wp_start as ⟨Hpw, Hout, Hp⟩
  iunfold ioutil.ownPageWriter at Hpw
  icases Hpw with ⟨%v, %bs, Hv, Hbuf, %Hwf⟩
  obtain ⟨Hwv, Hwm, Hok, Hpend⟩ := Hwf
  obtain ⟨w, off, pB, bb, buf, wm⟩ := v
  simp only at Hwv Hwm Hok Hpend
  subst Hwv Hwm Hpend
  dsimp only
  ihave %Hblen := ownSlice_len _ _ _ $$ Hbuf
  ihave %Hbwf := ownSlice_wf _ _ _ $$ Hbuf
  ihave %Hplen := ownSlice_len _ _ _ $$ Hp
  ihave %Hpwf := ownSlice_wf _ _ _ $$ Hp
  have Hok0 := Hok
  have hbbw := ioutil.pwOk_bb_le Hok
  obtain ⟨hpB, hpBle, hoff0, hoff1, hbb0, hal, hun, hlen⟩ := Hok
  simp only [ioutil.wmBytes] at hpBle hbbw hlen hal hun
  have hbl : sint.Z buf.len = 131072 + sint.Z pB := by
    have := Hblen.1; word
  have hpl : sint.Z p.len = xs.length := by
    have := Hplen.1; word
  have hm0 := Int.emod_nonneg (sint.Z off + sint.Z bb) (by omega : sint.Z pB ≠ 0)
  have hm1 := Int.emod_lt_of_pos (sint.Z off + sint.Z bb) hpB
  have hbbn : (sint.nat bb : Int) = sint.Z bb := by
    have : sint.nat bb = (sint.Z bb).toNat := rfl; omega
  have hbblt : sint.Z bb ≤ (bs.length : Int) := by omega
  have htk : (bs.take (sint.nat bb)).length = sint.nat bb := by
    rw [List.length_take]; omega
  rw [htk] at hfit
  wp_auto
  wp_if_destruct
  · exfalso; apply hfit
    have h : sint.Z (p.len + bb) = xs.length + sint.Z bb := by word
    have h2 : sint.Z (W64 131072) = 131072 := by decide
    omega
  simp only [show ¬ (sint.Z pB = 0) by omega, ↓reduceIte]
  wp_auto
  have hsrem : sint.Z (BitVec.srem (off + bb) pB) = (sint.Z off + sint.Z bb) % sint.Z pB := by
    rw [ioutil.sint_srem _ _ (by word)]; congr 1; word
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ ∃ (k : Nat) (nk : w64) (s' : GoSlice),
        ⌜k ≤ xs.length ∧ sint.Z nk = k⌝ ∗
        n_ptr ↦ nk ∗ p_ptr ↦ s' ∗ s' ↦*{dq} xs.drop k ∗
        (s' ↦*{dq} xs.drop k -∗ p ↦*{dq} xs) ∗
        ioutil.ownPageWriter pw wi (bs.take (sint.nat bb) ++ xs.take k) ∗ W out ∗
        err_ptr ↦ GoInterface.nil ∗ pw_ptr ↦ pw) ∨
      (⌜v = returnVal #()⌝ ∗ n_ptr ↦ (W64 xs.length) ∗ err_ptr ↦ GoInterface.nil ∗ W out ∗
        pw_ptr ↦ pw ∗
        ioutil.ownPageWriter pw wi (bs.take (sint.nat bb) ++ xs) ∗ p ↦*{dq} xs)))
    with [Hv Hbuf Hp Hout n p slack err pw]
  · ileft
    isplitl []
    · itrivial
    iexists 0, (zero_val w64 : w64), p
    rw [List.drop_zero, List.take_zero, List.append_nil]
    iframe n
    iframe p
    iframe Hp
    iframe Hout
    iframe err
    iframe pw
    isplitr
    · ipureintro; exact ⟨by omega, by decide⟩
    isplitr
    · iintro H; iexact H
    iunfold ioutil.ownPageWriter
    iexists _, bs
    iframe Hv
    dsimp only
    iframe
    ipureintro
    exact ⟨rfl, rfl, Hok0, rfl⟩
  · have hm : (sint.Z off + sint.Z bb) % sint.Z pB ≠ 0 := by
      intro h; apply Hif
      have : sint.Z (BitVec.srem (off + bb) pB) = 0 := by rw [hsrem, h]
      word
    have hbm := hun hm
    have hsl0 : sint.Z (pB - BitVec.srem (off + bb) pB) =
        sint.Z pB - (sint.Z off + sint.Z bb) % sint.Z pB := by word
    wp_join (iprop(∃ sl : w64, slack_ptr ↦ sl ∗ p_ptr ↦ p ∗
        ⌜sint.Z sl = min (sint.Z pB - (sint.Z off + sint.Z bb) % sint.Z pB) xs.length⌝))
      with [slack p] as ⟨%sl, slack, p, %Hsl⟩
    · iexists p.len; iframe; ipureintro; omega
    · iexists _; iframe; ipureintro; omega
    have hsl1 : sint.Z sl ≤ xs.length := by omega
    have hsl2 : 0 ≤ sint.Z sl := by omega
    have hroom : sint.Z bb + sint.Z sl ≤ sint.Z buf.len := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z bb ∧ sint.Z bb ≤ sint.Z buf.len ∧
      sint.Z buf.len ≤ sint.Z buf.cap by omega))]
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sl ∧
      sint.Z sl ≤ sint.Z p.cap by refine ⟨by decide, by word, by omega⟩))]
    have hsp : 0 ≤ sint.Z bb ∧ sint.Z bb ≤ sint.Z buf.len := ⟨hbb0, by omega⟩
    have hpsp : 0 ≤ sint.Z sl ∧ sint.Z sl ≤ sint.Z p.len := ⟨hsl2, by omega⟩
    have hsln : (sint.nat sl : Int) = sint.Z sl := by
      have : sint.nat sl = (sint.Z sl).toNat := rfl; omega
    have htks : (xs.take (sint.nat sl)).length = sint.nat sl := by
      rw [List.length_take]; omega
    icases (ownSlice_split_all (V := w8) bb buf _ bs hsp).1 $$ Hbuf with ⟨Hb1, Hb2⟩
    icases (ownSlice_split_all (V := w8) sl p _ xs hpsp).1 $$ Hp with ⟨Hp1, Hp2⟩
    try wp_auto
    wp_apply wp_slice_copy (V := w8) _ _ _ _ dq $$ [Hb2 Hp1] as %c ⟨%Hc, Hb2, Hp1⟩
    · iframe
    have hdl : (xs.take (sint.nat sl)).length ≤ (bs.drop (sint.nat bb)).length := by
      rw [htks, List.length_drop]; omega
    rw [List.take_of_length_le hdl, htks]
    ihave Hbuf := (ownSlice_split_all (V := w8) bb buf _ (bs.take (sint.nat bb) ++
      (xs.take (sint.nat sl) ++ (bs.drop (sint.nat bb)).drop (sint.nat sl))) hsp).2 $$ [Hb1 Hb2]
    · rw [List.take_left' htk, List.drop_left' htk]; iframe
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z sl ∧ sint.Z sl ≤ sint.Z p.len ∧
      sint.Z p.len ≤ sint.Z p.cap by omega))]
    wp_auto
    dsimp only
    have hbbsl : sint.Z (bb + sl) = sint.Z bb + sint.Z sl := by word
    have hbbsln : sint.nat (bb + sl) = sint.nat bb + sint.nat sl := by
      have : sint.nat (bb + sl) = (sint.Z (bb + sl)).toNat := rfl; omega
    have hbs'len : (bs.take (sint.nat bb) ++
        (xs.take (sint.nat sl) ++ (bs.drop (sint.nat bb)).drop (sint.nat sl))).length =
        bs.length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have htake' : (bs.take (sint.nat bb) ++
        (xs.take (sint.nat sl) ++ (bs.drop (sint.nat bb)).drop (sint.nat sl))).take
          (sint.nat (bb + sl)) = bs.take (sint.nat bb) ++ xs.take (sint.nat sl) := by
      rw [hbbsln, ← List.append_assoc]
      exact List.take_left' (by rw [List.length_append, htk, htks])
    wp_if_destruct
    · -- partial: all of `p` buffered, return
      have hslL : sint.Z sl = xs.length := by omega
      have hslx : xs.take (sint.nat sl) = xs := List.take_of_length_le (by omega)
      have hslw : sl = W64 xs.length := by word
      have hm' : (sint.Z off + sint.Z (bb + sl)) % sint.Z pB =
          (sint.Z off + sint.Z bb) % sint.Z pB + sint.Z sl := by
        rw [hbbsl, ← Int.add_assoc]; exact ioutil.emod_add_small _ _ _ hpB hsl2 (by omega)
      have hm0' := Int.emod_nonneg (sint.Z off + sint.Z bb) (by omega : sint.Z pB ≠ 0)
      iright
      isplitl []
      · itrivial
      rw [← hslw]
      iframe n
      iframe err
      iframe Hout
      iframe pw
      isplitl [Hv Hbuf]
      · iunfold ioutil.ownPageWriter
        iexists _, _
        iframe Hv
        dsimp only
        iframe
        ipureintro
        refine ⟨rfl, rfl, ⟨hpB, hpBle, hoff0, hoff1, by omega,
          fun h => by simp only [ioutil.wmBytes]; omega, fun _ => by simp only [ioutil.wmBytes]; omega,
          by rw [hbs'len]; simp only [ioutil.wmBytes]; omega⟩, ?_⟩
        rw [htake', hslx]
      · iapply (ownSlice_split_all (V := w8) sl p _ xs hpsp).2
        iframe
    · have hslv : sint.Z sl = sint.Z pB - (sint.Z off + sint.Z bb) % sint.Z pB := by omega
      have hm' : (sint.Z off + sint.Z (bb + sl)) % sint.Z pB = 0 := by
        rw [hbbsl, ← Int.add_assoc, hslv]; exact ioutil.emod_add_fill _ _
      ileft
      isplitl []
      · itrivial
      iexists sint.nat sl, sl, slice.slice p w8 sl p.len
      iframe n
      iframe p
      iframe Hp2
      iframe Hout
      iframe err
      iframe pw
      isplitr
      · ipureintro; exact ⟨by omega, by omega⟩
      isplitl [Hp1]
      · iintro H
        iapply (ownSlice_split_all (V := w8) sl p _ xs hpsp).2
        iframe
      iunfold ioutil.ownPageWriter
      iexists _, _
      iframe Hv
      dsimp only
      iframe
      ipureintro
      refine ⟨rfl, rfl, ⟨hpB, hpBle, hoff0, hoff1, by omega,
        fun _ => by simp only [ioutil.wmBytes]; omega, fun h => absurd hm' h,
        by rw [hbs'len]; simp only [ioutil.wmBytes]; omega⟩, htake'.symm⟩
  iintro HQ
  icases HQ with (⟨%Hv0, %k, %nk, %s', %Hk, n, p, Hs', Hback, Hpw, Hout, err, pw⟩ |
    ⟨%Hret, n, err, Hout, pw, Hpw, Hp⟩)
  · subst Hv0
    wp_auto
    wp_apply (wp_Flush pw wi W B ok out (List.take (sint.nat bb) bs ++ List.take k xs) hpc
      (hpc _ _ ⟨xs.drop k, by simp only [List.append_assoc, List.take_append_drop]⟩ hok)) $$ [Hw] [Hpw Hout] as %err0 ⟨Hpw, Hres⟩
    · iexact Hw
    · iframe
    icases Hres with (⟨%Herr0, Hout⟩ | ⟨%Herr0, #Hrd, Hbad⟩)
    rotate_left
    · -- the flush failed
      rcases err0 with ei | _
      rotate_left
      · exact absurd rfl Herr0
      wp_auto
      iapply HΦ
      iexists []
      iframe Hpw
      isplitl [Hback Hs']
      · iapply Hback; iexact Hs'
      iright
      iexists [], (List.take (sint.nat bb) bs ++ List.take k xs)
      rw [List.append_nil]
      iframe Hrd Hbad
      ipureintro
      refine ⟨fun h => (nomatch h), rfl, ?_⟩
      rw [List.nil_append]
      exact (List.prefix_append_right_inj _).2 (List.take_prefix _ _)
    subst Herr0
    wp_auto
    generalize hysd : List.take (sint.nat bb) bs ++ List.take k xs = ys
    have hys := hysd.symm
    iunfold ioutil.ownPageWriter at Hpw
    icases Hpw with ⟨%v2, %bs2, Hv, Hbuf, %Hwf2⟩
    obtain ⟨Hwv2, Hwm2, Hok2, Hpend2⟩ := Hwf2
    obtain ⟨w2, off2, pB2, bb2, buf2, wm2⟩ := v2
    simp only at Hwv2 Hwm2 Hok2 Hpend2
    subst Hwv2 Hwm2
    have Hok20 := Hok2
    obtain ⟨hpB2, hpBle2, -, -, hbb20, -, -, hlen2⟩ := Hok2
    simp only [ioutil.wmBytes] at hpBle2 hlen2
    have hbb2 : bb2 = W64 0 := by
      have h0 : sint.nat bb2 = 0 := by
        rcases Nat.eq_zero_or_pos (sint.nat bb2) with h | h
        · exact h
        · exfalso
          have := congrArg List.length Hpend2
          simp only [List.length_take, List.length_nil] at this
          omega
      have : sint.nat bb2 = (sint.Z bb2).toNat := rfl
      have : sint.Z bb2 = 0 := by omega
      word
    subst hbb2
    ihave %Hslen := ownSlice_len _ _ _ $$ Hs'
    ihave %Hswf := ownSlice_wf _ _ _ $$ Hs'
    have hsl' : sint.Z s'.len = xs.length - k := by
      have := Hslen.1; rw [List.length_drop] at this; word
    wp_auto
    have hdk : (xs.drop k).length = xs.length - k := List.length_drop
    wp_if_destruct
    · -- whole pages straight to the writer
      simp only [show ¬ (sint.Z pB2 = 0) by omega, ↓reduceIte]
      have hlen0 : 0 ≤ sint.Z s'.len := by omega
      have hpg : sint.Z (BitVec.sdiv s'.len pB2) = sint.Z s'.len / sint.Z pB2 :=
        ioutil.sint_sdiv _ _ hlen0 hpB2
      have hq0 : 0 ≤ sint.Z s'.len / sint.Z pB2 := Int.ediv_nonneg hlen0 (by omega)
      have hP0 : 0 ≤ sint.Z s'.len / sint.Z pB2 * sint.Z pB2 := Int.mul_nonneg hq0 (by omega)
      have e := Int.emod_add_mul_ediv (sint.Z s'.len) (sint.Z pB2)
      rw [Int.mul_comm] at e
      have hr0 := Int.emod_nonneg (sint.Z s'.len) (by omega : sint.Z pB2 ≠ 0)
      have hr1 := Int.emod_lt_of_pos (sint.Z s'.len) hpB2
      have hPz : sint.Z (BitVec.sdiv s'.len pB2 * pB2) =
          sint.Z s'.len / sint.Z pB2 * sint.Z pB2 := by
        rw [show sint.Z (BitVec.sdiv s'.len pB2 * pB2) = (BitVec.sdiv s'.len pB2 * pB2).toInt
          from rfl, ioutil.sint_mul_small _ _ (by change 0 ≤ sint.Z _ * sint.Z _; rw [hpg]; exact hP0)
            (by change sint.Z _ * sint.Z _ < _; rw [hpg]; omega)]
        change sint.Z _ * sint.Z _ = _
        rw [hpg]
      wp_auto
      generalize hPdef : BitVec.sdiv s'.len pB2 * pB2 = P at hPz ⊢
      have hPn : (sint.nat P : Int) = sint.Z P := by
        have : sint.nat P = (sint.Z P).toNat := rfl; omega
      have hsP : 0 ≤ sint.Z P ∧ sint.Z P ≤ sint.Z s'.len := ⟨by omega, by omega⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z P ∧
        sint.Z P ≤ sint.Z s'.cap by refine ⟨by decide, by word, by omega⟩))]
      icases (ownSlice_split_all (V := w8) P s' _ (xs.drop k) hsP).1 $$ Hs' with ⟨H1, H2⟩
      wp_auto
      unfold io.writerStreamPNE
      wp_apply Hw $$ %(out ++ ys) %_ %(List.take (sint.nat P) (List.drop k xs)) %_ %(hpc _ _ ⟨(xs.drop k).drop (sint.nat P), by rw [hys]; simp only [List.append_assoc, List.take_append_drop]⟩ hok) %(by
          rw [← List.length_pos_iff, List.length_take]
          have h1 : 1 ≤ sint.Z s'.len / sint.Z pB2 := by
            rw [Int.le_ediv_iff_mul_le hpB2]; omega
          have h2 : sint.Z pB2 ≤ sint.Z s'.len / sint.Z pB2 * sint.Z pB2 := by
            have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ sint.Z pB2)
            omega
          rw [hdk]; omega) [Hout H1] as %c %werr ⟨H1, Hres⟩
      · iframe
      icases Hres with (⟨%Hc, Hout⟩ | ⟨%Herr, #Hrd, Hbad⟩)
      rotate_left
      · -- the pages' write failed
        rcases werr with ei | _
        rotate_left
        · exact absurd rfl Herr
        wp_auto
        iapply HΦ
        iexists []
        isplitl [Hv Hbuf]
        · iunfold ioutil.ownPageWriter
          iexists _, bs2
          iframe Hv
          dsimp only
          iframe
          ipureintro
          exact ⟨rfl, rfl, Hok20, Hpend2⟩
        isplitl [Hback H1 H2]
        · iapply Hback
          iapply (ownSlice_split_all (V := w8) P s' _ (xs.drop k) hsP).2
          iframe
        iright
        iexists ys, _
        iframe Hrd Hbad
        ipureintro
        refine ⟨fun h => (nomatch h), rfl, ?_⟩
        rw [hys, List.append_assoc]
        refine (List.prefix_append_right_inj _).2 ?_
        refine List.IsPrefix.trans ((List.prefix_append_right_inj _).2
          (List.take_prefix _ _)) ?_
        rw [List.take_append_drop]
        exact List.prefix_refl _
      obtain ⟨rfl, Hc⟩ := Hc
      wp_auto
      rw [hPdef]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z P ∧ sint.Z P ≤ sint.Z s'.len ∧
        sint.Z s'.len ≤ sint.Z s'.cap by omega))]
      wp_auto
      ihave Hpw : ioutil.ownPageWriter pw wi [] $$ [Hv Hbuf]
      · iunfold ioutil.ownPageWriter
        iexists _, bs2
        iframe Hv
        dsimp only
        iframe
        ipureintro
        exact ⟨rfl, rfl, Hok20, Hpend2⟩
      have hdP : ((xs.drop k).drop (sint.nat P)).length = xs.length - k - sint.nat P := by
        rw [List.length_drop, hdk]
      wp_apply (ioutil.PageWriter.Write.wp_proofFits pw wi W B ok (out ++ ys ++ (List.take (sint.nat P) (List.drop k xs))) [] _ ((xs.drop k).drop (sint.nat P))
          dq (by rw [hdP]; omega) (by rw [List.length_nil, hdP]; omega)) $$ [Hw] [Hpw Hout H2]
          as %c2 %werr2 ⟨%Hc2, Hout, Hpw, H2⟩
      · unfold io.writerStreamPNE; iexact Hw
      · iframe
      obtain ⟨rfl, hc2⟩ := Hc2
      iapply HΦ
      iexists _
      iframe Hpw
      isplitl [Hback H1 H2]
      · iapply Hback
        iapply (ownSlice_split_all (V := w8) P s' _ (xs.drop k) hsP).2
        iframe
      ileft
      iexists ys ++ (List.take (sint.nat P) (List.drop k xs))
      rw [List.append_assoc]
      iframe Hout
      ipureintro
      refine ⟨rfl, ?_, ?_⟩
      · rw [hys, List.nil_append, List.append_assoc, List.append_assoc,
          List.take_append_drop, List.take_append_drop]
      · rw [hdP] at hc2
        have := Hk.2
        have := Hc
        rw [List.length_take, hdk] at this
        have h1 : sint.nat P ≤ xs.length - k := by omega
        rw [Nat.min_eq_left h1] at this
        have h2 : ((xs.length - k - sint.nat P : Nat) : Int) = xs.length - k - sint.nat P := by
          omega
        rw [h2] at hc2
        have hsum : sint.Z nk + sint.Z c + sint.Z c2 = xs.length := by omega
        have b1 : 0 ≤ sint.Z nk := by omega
        have b2 : 0 ≤ sint.Z c := by omega
        have b3 : 0 ≤ sint.Z c2 := by omega
        have b4 : (xs.length : Int) < 2 ^ 62 := by omega
        clear hc2 this h2
        word
    · -- the rest fits in the buffer
      have hfit2 : ([] : List w8).length + (xs.drop k).length ≤ 131072 := by
        rw [List.length_nil, hdk]; omega
      ihave Hpw : ioutil.ownPageWriter pw wi [] $$ [Hv Hbuf]
      · iunfold ioutil.ownPageWriter
        iexists _, bs2
        iframe Hv
        dsimp only
        iframe
        ipureintro
        exact ⟨rfl, rfl, Hok20, Hpend2⟩
      wp_apply (ioutil.PageWriter.Write.wp_proofFits pw wi W B ok (out ++ ys) [] s' (xs.drop k) dq
          (by rw [hdk]; omega) hfit2) $$ [Hw] [Hpw Hout Hs'] as %c %werr ⟨%Hc, Hout, Hpw, Hs'⟩
      · iexact Hw
      · iframe
      obtain ⟨rfl, hc⟩ := Hc
      iapply HΦ
      iexists _
      iframe Hpw
      isplitl [Hback Hs']
      · iapply Hback; iexact Hs'
      ileft
      iexists ys
      iframe Hout
      ipureintro
      refine ⟨rfl, ?_, ?_⟩
      · rw [hys, List.nil_append, List.append_assoc, List.take_append_drop]
      · rw [hdk] at hc
        have := Hk.2
        word
  · subst Hret
    wp_auto
    iapply HΦ
    iexists _
    iframe Hpw Hp
    ileft
    iexists []
    rw [List.append_nil]
    iframe Hout
    ipureintro
    exact ⟨rfl, by simp, by word⟩

/-- `Write.spec`: `specNE`'s instance (`io.writerStreamP_NE`). -/
theorem go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Write.wp_proof
    (wp_Flush : go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Flush.specNE (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Write.spec (GF := GF) (hG := hG) := by
  intro pw wi W B ok out pend p xs dq hxs hpc hok
  iintro #Hw
  iapply (go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.Write.wp_proofNE wp_Flush pw wi W B ok out pend p xs dq
    hxs hpc hok)
  iapply io.writerStreamP_NE
  iexact Hw

end proof

end EtcdGrove
end Perennial
