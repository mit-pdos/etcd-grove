/-
The proof of `Spec/go_etcd_io/bbolt/DB__needsInit.lean` (U11 of `notes/bbolt-proof-plan.md`; until
the fork's 2026-11-25 port of the etcd fork's recovery, `Open/MetasZero.lean`'s `metasZero`): the
file's bytes read whole, then compared byte by byte with `initImage`'s; since the fork's 8ca0aa7 (#88),
both meta pages read in place and validated before `validMetaOverPages`.
-/
module

public import Spec.go_etcd_io.bbolt.DB__needsInit
public import Spec.go_etcd_io.bbolt.DB__validMetaOverPages
public import Spec.go_etcd_io.bbolt.DB__pageInBuffer
public import Spec.go_etcd_io.bbolt.internal.common.Page__Meta
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Validate
public import Proof.go_etcd_io.bbolt.internal.common.Lemmas.Layout
public import Perennial.Proof.io
import Proof.go_etcd_io.bbolt.Open.Commit

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section views
variable [GooseExts]

/-- A page's meta is the decoding of 64 bytes 16 past its offset (as `validMetaOverPages`' proof's
`metaOf_view`, a proof module this one cannot import). -/
private theorem metaOf_view' (B : List w8) (i : Nat) :
    metaOf (bytesAt B (4096 * i) 4096) = (decode ((B.drop (i * 4096 + 16)).take 64) : go_etcd_io.bbolt.internal.common.Meta) := by
  unfold metaOf bytesAt
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide),
    Nat.mul_comm 4096 i]

end views

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

omit hos sem package_sem in
include go_gctx in
/-- (#85 A4) **`init`'s whole image has a valid meta over the pages it names** (its current slot's): it is
`openOK` at `initC` (`openOK_init`, at any `OsMeta` of its size), and an `openOK` file's current meta is
(`openOK_metaOverPages`). -/
private theorem initImg_metaOverPages : metaOverPages initImg (initC.txid % 2) := by
  have h := openOK_metaOverPages initC ∅ { newMeta with size := 16384 } (initImg.map Fs.durB)
    (openOK_init _ _ (by rw [List.map_map]; exact List.map_id _)
      (by simp only [List.length_map, initImg_length]))
    (by simp only [List.length_map, initImg_length])
  rwa [List.map_map, show (Prod.fst ∘ Fs.durB) = (id : w8 → w8) from rfl, List.map_id] at h

theorem DB.needsInit.wp_proof
    (hRead : os.File.ReadAt.specRacyLt (GF := GF) (hG := hG))
    (hImage : DB.initImage.spec (GF := GF) (hG := hG))
    (hVM : DB.validMetaOverPages.spec (GF := GF) (hG := hG))
    (hPIB : DB.pageInBuffer.spec_own (GF := GF) (hG := hG))
    (hMeta : internal.common.Page.Meta.spec (GF := GF) (hG := hG))
    (hValidate : internal.common.Meta.Validate.spec (GF := GF) (hG := hG)) :
    DB.needsInit.spec (GF := GF) (hG := hG) := by
  intro db f fd p dqdb dqf dq dqb d ro xs hrd hp hx
  rcases p with ⟨pp, pi, pcs⟩; dsimp only at hp ⊢; subst hp
  wp_start as ⟨#Hos, Hf, Hps, Hro, Hfo, Hfd, Hb⟩
  by_cases h0 : xs.length = 0
  · rw [h0]
    wp_auto
    iapply HΦ
    iframe Hf Hps Hro Hfo Hfd Hb
    ileft; ipureintro
    refine ⟨rfl, fun _ => rfl, fun _ => Or.inl rfl, fun _ => Or.inr (fun i _ h => ?_), fun _ _ => rfl, fun _ _ _ => rfl⟩
    have := h.1; simp only [List.length_map, h0, Nat.zero_div] at this; omega
  ihave #Hio : (isPkgInit (PROP := IProp GF) pkg_id.io) $$ []
  · iPkgInit
  ihave #Hn := io.eof_of_init $$ Hio
  isimp only [_root_.Perennial.errors.newVar] at Hn
  icases Hn with ⟨%eofl, #Heof, -⟩
  have hn : W64 (xs.length : Int) ≠ W64 0 := by word
  try wp_auto
  rw [decide_eq_false hn]
  try wp_auto
  cases ro
  rotate_left
  · -- read-only: only an empty file is initialized
    try wp_auto
    iapply HΦ
    iframe Hf Hps Hro Hfo Hfd Hb
    ileft; ipureintro; exact ⟨rfl, fun h => absurd h h0, fun (h : false = true) => (nomatch h),
      fun (h : false = true) => (nomatch h), fun (h : true = false) => (nomatch h), fun (h : true = false) => (nomatch h)⟩
  try wp_auto
  wp_if_destruct
  · -- more than four pages
    try wp_auto
    iapply HΦ
    iframe Hf Hps Hro Hfo Hfd Hb
    ileft; ipureintro
    refine ⟨rfl, fun h => absurd h h0, fun (h : false = true) => (nomatch h),
      fun (h : false = true) => (nomatch h), fun _ hni => ?_, fun _ hip hno => ?_⟩
    exfalso
    rcases hni with h | ⟨⟨hl, -⟩, -⟩
    · exact h0 h
    · simp only [List.length_map] at hl
      rw [show W64 4096 * W64 4 = W64 16384 from rfl] at Hif; word
    exfalso
    have hl := hip.1
    simp only [List.length_map] at hl
    rw [show W64 4096 * W64 4 = W64 16384 from rfl] at Hif; word
  have hle : xs.length ≤ 16384 := by
    have := Hif
    first
      | (rw [show W64 4096 * W64 4 = W64 16384 from rfl] at this; word)
      | word
  clear Hif
  try wp_auto
  -- the file's bytes
  wp_apply wp_slice_make2 (V := w8) (W64 (xs.length : Int)) as %sl ⟨Hsl, -⟩
  · ipureintro; word
  have hsn : sint.nat (W64 (xs.length : Int)) = xs.length := by word
  rw [hsn]
  try wp_auto
  wp_apply os.File.ReadAt.wp_heldW hRead f fd pp dqf sl (List.replicate xs.length (W8 0)) (W64 0) dq
    dqb d xs _ hrd (by decide) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate, show (W64 0).toNat = 0 from rfl]; omega) (by omega)
    $$ [Hfo Hsl Hfd Hb] as %n %err ⟨Hfo, Hfd, Hb, %vs', Hsl, %hr, #Hek⟩
  · iframe; iframe #; rw [← fileOwn_eq]; iexact Hfo
  rw [List.length_replicate, show (W64 0).toNat = 0 from rfl, List.drop_zero] at hr
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨pe, rfl, hne⟩
  rotate_left
  · -- a read error
    wp_auto
    iapply HΦ
    rw [fileOwn_eq]
    iframe Hf Hps Hro Hfo Hfd Hb
    iright
    isplitr
    · ipureintro; exact ⟨(fun h => by cases h), hne⟩
    · iapply fmtErrorOkOrNil_ne (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)
        (by intro h; cases h) $$ Hek
  have htk : List.take xs.length (List.map Prod.fst xs) = List.map Prod.fst xs :=
    List.take_of_length_le (by simp)
  rw [htk]
  wp_auto
  -- the image `init` writes
  wp_apply hImage db dqdb $$ [Hps] as %im ⟨Hps, Him, -⟩
  · iframe Hps; try iframe #
  -- `initImg` as a variable, so that no unification in the loop unfolds it
  have hIl : initImg.length = 16384 := initImg_length
  generalize hI : initImg = I at hIl ⊢
  have hBl : (List.map Prod.fst xs).length = xs.length := by simp
  generalize hB : List.map Prod.fst xs = B at hBl ⊢
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  ihave %Himl := ownSlice_len _ _ _ $$ Him
  have hsl : sint.Z sl.len = (xs.length : Int) := by
    have := Hsll.1; rw [hBl] at this; have := Hsll.2; word
  have him : sint.Z im.len = 16384 := by
    have := Himl.1; rw [hIl] at this; have := Himl.2; word
  try wp_auto
  -- the comparison
  ihave IH : (∃ (k : Nat) (bv : w8) (jv : w64) (wv : Bool),
      "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "b" ∷ b_ptr ↦ bv ∗ "j" ∷ j_ptr ↦ jv ∗
      "whole" ∷ whole_ptr ↦ wv ∗
      "%Hk" ∷ ⌜k ≤ xs.length ∧ (∀ (i : Nat) (c : w8), i < k → B[i]? = some c →
        c = W8 0 ∨ I[i]? = some c) ∧
        (wv = true → B.length = I.length ∧ ∀ i < k, B[i]? = I[i]?)⌝ ∗
      "Hsl" ∷ sl ↦* B ∗ "Him" ∷ im ↦* I : IProp GF) $$ [i b j whole Hsl Him]
  · iexists 0, _, _, _
    simp only [named]
    iframe i b j whole Hsl Him
    ipureintro
    refine ⟨Nat.zero_le _, fun i _ h => absurd h (Nat.not_lt_zero _), fun hw => ⟨?_, fun i h => absurd h (Nat.not_lt_zero _)⟩⟩
    simp_all
  wp_for IH
  have hkZ : sint.Z (W64 (k : Int)) = (k : Int) := by word
  rw [hsl, hkZ]
  by_cases hlt : (k : Int) < xs.length
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    rw [hkZ, hsl, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hlt⟩)]
    obtain ⟨bk, hbk⟩ : ∃ bk, B[k]? = some bk :=
      ⟨B[k]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ik, hik⟩ : ∃ ik, I[k]? = some ik :=
      ⟨I[k]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    icases ownSlice_elem_acc (k : Int) bk sl _ B (by omega) (by simpa using hbk) $$ Hsl
      with ⟨He, Hsl⟩
    wp_auto
    ihave Hsl := Hsl $$ He
    try rw [show (k : Int).toNat = k from rfl]
    rw [list_set_lookup_self B k bk hbk]
    rw [hkZ, him, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
    icases ownSlice_elem_acc (k : Int) ik im _ I (by omega) (by simpa using hik) $$ Him
      with ⟨Hie, Him⟩
    wp_auto
    ihave Him := Him $$ Hie
    try rw [show (k : Int).toNat = k from rfl]
    rw [list_set_lookup_self I k ik hik]
    have hstep : ∀ (i : Nat) (c : w8), i < k + 1 → B[i]? = some c →
        (bk = ik ∨ bk = W8 0) → c = W8 0 ∨ I[i]? = some c := by
      intro i c hi hc hbe
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Hk.2.1 i c h hc
      · subst h
        rw [hbk] at hc
        cases hc
        rcases hbe with hbe | hbe
        · right; rw [hik, hbe]
        · left; exact hbe
    by_cases he : bk = ik
    · -- the byte is init's
      rw [decide_eq_true he]
      wp_auto
      wp_for_post
      iframe
      iexists k + 1, _, _, _
      simp only [named]
      rw [show W64 ((k + 1 : Nat) : Int) = W64 (k : Int) + W64 1 by word]
      iframe i b j whole Hsl Him
      ipureintro
      refine ⟨by omega, fun i c hi hc => hstep i c hi hc (Or.inl he), fun hw => ⟨(Hk.2.2 hw).1, fun i hi => ?_⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact (Hk.2.2 hw).2 i h
      · subst h; rw [hbk, hik, he]
    · rw [decide_eq_false he]
      wp_auto
      by_cases hz : bk = W8 0
      · -- a zero byte (not written yet)
        rw [decide_eq_true hz]
        wp_auto
        wp_for_post
        iframe
        iexists k + 1, _, _, _
        simp only [named]
        rw [show W64 ((k + 1 : Nat) : Int) = W64 (k : Int) + W64 1 by word]
        iframe i b j whole Hsl Him
        ipureintro
        exact ⟨by omega, fun i c hi hc => hstep i c hi hc (Or.inr hz), fun (h : false = true) => nomatch h⟩
      · -- a byte `init` does not write: not an interrupted `init`
        rw [decide_eq_false hz]
        wp_auto
        iapply wp_for_post_return
        wp_auto
        iapply HΦ
        rw [fileOwn_eq]
        iframe Hf Hps Hro Hfo Hfd Hb
        ileft
        ipureintro
        refine ⟨rfl, fun h => absurd h h0, fun (h : false = true) => (nomatch h),
          fun (h : false = true) => (nomatch h), fun _ hni => ?_, fun _ hip hno => ?_⟩
        exfalso
        rcases hni with h | ⟨⟨-, hp⟩, -⟩
        · exact h0 h
        · rcases hp k bk hbk with h | h
          · exact hz h
          · rw [hI, hik] at h; cases h; exact he rfl
        exfalso
        rcases hip.2 k bk hbk with h | h
        · exact hz h
        · rw [hI, hik] at h; cases h; exact he rfl
  · simp only [hlt, _root_.decide_false, intoVal_eq_iff, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    have hpart : initPartial (List.map Prod.fst xs) := by
      refine ⟨by simp only [List.length_map]; omega, fun i c hc => ?_⟩
      rw [hB] at hc
      have hi : i < B.length := by
        rcases Nat.lt_or_ge i B.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hc
          cases hc
      rw [hI]
      exact Hk.2.1 i c (by omega) hc
    wp_auto
    wp_if_destruct
    · -- the fork's 2c660ee: a valid meta over the pages it names is a database
      clear Hk
      imod ownSlice_persist sl _ _ $$ Hsl with #Hsl
      try wp_auto
      -- the fork's 8ca0aa7 (#88): without two valid metas, an interrupted `init`
      ihave #Hcom : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
      · iPkgInit
      have hB0 : B ≠ [] := by intro h; rw [h, List.length_nil] at hBl; omega
      ihave %Hp := ownSlice_ptr_pos _ _ _ hB0 $$ Hsl
      icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hp $$ Hsl
        with ⟨#Hbs, -⟩
      rw [flatMap_encode_w8]
      icases persistent_entails_left (internal.common.bytesPointsto_in_bounds _ _ _ hB0) $$ Hbs
        with ⟨-, %Hib⟩
      ihave IH1 : (∃ (n : Nat), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
          "%Hn" ∷ ⌜n ≤ 2 ∧ ∀ i' < n, i' < B.length / 4096 ∧
            metaValid (metaOf (bytesAt B (4096 * i') 4096))⌝ : IProp GF) $$ [i]
      · iexists 0
        simp only [named]
        iframe i
        ipureintro
        exact ⟨by decide, fun i' h => absurd h (Nat.not_lt_zero _)⟩
      wp_for IH1
      have hnZ : sint.Z (W64 (n : Int)) = (n : Int) := by word
      wp_if_destruct
      · have hn2 : n < 2 := by word
        try wp_auto
        wp_if_destruct
        · -- meta page `n` not in the file
          try wp_auto
          iapply wp_for_post_return
          wp_auto
          iapply HΦ
          rw [fileOwn_eq]
          iframe Hf Hps Hro Hfo Hfd Hb
          ileft; ipureintro
          refine ⟨rfl, fun h => absurd h h0, fun _ => Or.inr (hB ▸ hpart),
            fun _ => Or.inl ⟨n, hn2, fun h => ?_⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
          have := h.1
          word
        have hiB : n < B.length / 4096 := by word
        wp_apply hPIB db sl (W64 (n : Int)) dqdb (by word) (by word) Hp $$ [Hps] as Hps
        · iframe Hps; try iframe #
        have hi64 : (W64 (n : Int)).toNat = n := by word
        rw [hi64]
        wp_apply hMeta (sl.ptr +ₗ ((n * 4096 : Nat) : Int)) (by simp [Loc.add]; omega)
          (by simp [Loc.add]; omega)
        try wp_auto
        have e16 : sl.ptr +ₗ ((n * 4096 : Nat) : Int) +ₗ 16 =
            sl.ptr +ₗ ((n * 4096 + 16 : Nat) : Int) := by
          simp [Loc.add]; omega
        rw [e16]
        icases bytesPointsto_view_read (V := go_etcd_io.bbolt.internal.common.Meta) sl.ptr DFrac.discard B (n * 4096 + 16) _ rfl
          (by omega) Hp $$ Hbs with ⟨#HM, -⟩
        rw [← metaOf_view' B n]
        generalize hmv : metaOf (bytesAt B (4096 * n) 4096) = mv
        wp_apply hValidate _ _ _ (by simp [Loc.add]; omega) $$ [HM] as %e1 ⟨-, %He1⟩
        · iexact HM
        cases e1 with
        | ok ei =>
          -- meta page `n` does not validate
          try wp_auto
          iapply wp_for_post_return
          wp_auto
          iapply HΦ
          rw [fileOwn_eq]
          iframe Hf Hps Hro Hfo Hfd Hb
          ileft; ipureintro
          refine ⟨rfl, fun h => absurd h h0, fun _ => Or.inr (hB ▸ hpart),
            fun _ => Or.inl ⟨n, hn2, fun h => ?_⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
          have h2 := h.2
          rw [hmv] at h2
          exact nomatch He1.2 h2
        | nil =>
          have hval : metaValid mv := He1.1 rfl
          try wp_auto
          wp_for_post
          iframe
          iexists n + 1
          simp only [named]
          rw [show W64 ((n + 1 : Nat) : Int) = W64 (n : Int) + W64 1 by word]
          iframe i
          ipureintro
          refine ⟨by omega, fun i' hi' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
          · exact Hn.2 i' h
          · subst h; rw [hmv]; exact ⟨hiB, hval⟩
      have hn2 : ¬ n < 2 := by word
      have hd : decide (sint.Z (W64 (n : Int)) < sint.Z (W64 2)) = false :=
        decide_eq_false (by rw [hnZ]; word)
      try simp only [hd, decide_true, decide_false, ↓reduceIte]
      have Hall : ∀ i' < 2, i' < B.length / 4096 ∧ metaValid (metaOf (bytesAt B (4096 * i') 4096)) :=
        fun i' h => Hn.2 i' (by omega)
      clear Hn hnZ hd
      try wp_auto
      ihave IH2 : (∃ (n : Nat), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
          "%Hn" ∷ ⌜n ≤ 2 ∧ ∀ i' < n, ¬ metaOverPages B i'⌝ : IProp GF) $$ [i]
      · iexists 0
        simp only [named]
        iframe i
        ipureintro
        exact ⟨by decide, fun i' h => absurd h (Nat.not_lt_zero _)⟩
      wp_for IH2
      have hnZ : sint.Z (W64 (n : Int)) = (n : Int) := by word
      wp_if_destruct
      · have hn2 : n < 2 := by word
        try wp_auto
        wp_apply hVM db sl B dqdb n (by omega) (by omega) $$ [Hps] as %r ⟨Hps, %Hr⟩
        · iframe Hps; iframe #
        cases r
        · -- not valid: the next meta
          wp_auto
          wp_for_post
          iframe
          iexists n + 1
          simp only [named]
          rw [show W64 ((n + 1 : Nat) : Int) = W64 (n : Int) + W64 1 by word]
          iframe i
          ipureintro
          refine ⟨by omega, fun i' hi' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
          · exact Hn.2 i' h
          · subst h; exact Hr.1 rfl
        · -- a valid meta over its pages: a database
          wp_auto
          wp_for_post
          iapply HΦ
          rw [fileOwn_eq]
          iframe Hf Hps Hro Hfo Hfd Hb
          ileft; ipureintro
          refine ⟨rfl, fun h => absurd h h0, fun (h : false = true) => (nomatch h),
            fun (h : false = true) => (nomatch h), fun _ hni => ?_, fun _ hip hno => ?_⟩
          exfalso
          rcases hni with h | ⟨-, i', hi', hn⟩
          · exact h0 h
          · exact hn (Hall i' hi')
          exact (hno n hn2 (Hr.2 rfl)).elim
      · have hn2 : ¬ n < 2 := by word
        try wp_auto
        iapply HΦ
        rw [fileOwn_eq]
        iframe Hf Hps Hro Hfo Hfd Hb
        ileft; ipureintro
        refine ⟨rfl, fun h => absurd h h0, fun _ => Or.inr (hB ▸ hpart),
          fun _ => Or.inr (fun i' hi' => Hn.2 i' (by omega)), fun _ _ => rfl, fun _ _ _ => rfl⟩
    · -- `init`'s whole image: a database
      try wp_auto
      iapply HΦ
      rw [fileOwn_eq]
      iframe Hf Hps Hro Hfo Hfd Hb
      ileft; ipureintro
      have hk : k = xs.length := by omega
      obtain ⟨hlen, hall⟩ := Hk.2.2 rfl
      have hBI : B = I := List.ext_getElem? fun i => by
        rcases Nat.lt_or_ge i B.length with h | h
        · exact hall i (by omega)
        · rw [List.getElem?_eq_none h, List.getElem?_eq_none (by omega)]
      refine ⟨rfl, fun h => absurd h h0, fun (h : false = true) => (nomatch h),
        fun (h : false = true) => (nomatch h), fun _ hni => ?_, fun _ _ hno => ?_⟩
      rotate_left
      · -- (#85 A4) `init`'s whole image has a valid meta over its pages: not an `initLeft` file
        exfalso
        apply hno (initC.txid % 2) (Nat.mod_lt _ (by decide))
        rw [hBI, ← hI]
        exact initImg_metaOverPages
      exfalso
      rcases hni with h | ⟨-, i', hi', hn⟩
      · exact h0 h
      · apply hn
        rw [hBI, ← hI]
        refine ⟨by rw [initImg_length]; omega, ?_⟩
        rw [initImg_slot i' (by omega)]
        rcases (show i' = 0 ∨ i' = 1 by omega) with rfl | rfl
        · simp only [List.getElem_cons_zero]; rw [metaOf_metaBuf]; exact initMv_valid 0
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [metaOf_metaBuf]
          exact initMv_valid 1

end proof

end bbolt
end EtcdGrove
end Perennial
