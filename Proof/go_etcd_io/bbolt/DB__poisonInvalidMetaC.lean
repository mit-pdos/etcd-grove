/-
The proof of `Spec/go_etcd_io/bbolt/DB__poisonInvalidMetaC.lean` (T1b, crash mode): the two meta
pages read (`ReadAt` over bbolt's share of the bytes), validated; when exactly one validates (the
current meta's slot, `C.metaOk`), the other, `pzSlot C`, is poisoned (`pzPage`, over the buffer's
meta view) and written back through the crash invariant (`bMeta_poison`, `wp_bWritePoisonC`). The
byte-level fact that no mix of the invalid page and its poisoned image validates is the premise
`pzMixInvalid` (the plain side's lemma).
-/
module

public import Spec.go_etcd_io.bbolt.DB__poisonInvalidMetaC
public import Spec.go_etcd_io.bbolt.DB__pageInBuffer
public import Spec.go_etcd_io.bbolt.internal.common.Page__Meta
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Validate
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Sum64
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetChecksum
public import Spec.os.File__WriteAt
public import Spec.os.CrashStIL
public import Proof.go_etcd_io.bbolt.Open.ReadHeld
public import Proof.go_etcd_io.bbolt.internal.common.Lemmas.Bytes
public import Perennial.Proof.io

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem DB.poisonInvalidMeta.wp_proof_ownC
    (hRead : os.File.ReadAt.specRacyLt (GF := GF) (hG := hG))
    (hPIB : DB.pageInBuffer.spec (GF := GF) (hG := hG))
    (hMeta : internal.common.Page.Meta.spec (GF := GF) (hG := hG))
    (hValidate : internal.common.Meta.Validate.spec (GF := GF) (hG := hG))
    (hSum : internal.common.Meta.Sum64.spec (GF := GF) (hG := hG))
    (hSet : internal.common.Meta.SetChecksum.spec (GF := GF) (hG := hG))
    (hWC : os.File.WriteAt.specCrashILR (GF := GF) (hG := hG))
    (hmix : pzMixInvalid) :
    DB.poisonInvalidMeta.spec_ownC (GF := GF) (hG := hG) := by
  intro db f fd p c C m xs hpc hns hfs himg hmok hxl h12 hlt hmaps hlo hhi
  wp_start as ⟨#Hos, #Hinv, Hfile, #Hps, Hwa, Hfo, Hfd, Hm, Hb⟩
  ihave #Hio : (isPkgInit (PROP := IProp GF) pkg_id.io) $$ []
  · iPkgInit
  ihave #Hn := io.eof_of_init $$ Hio
  isimp only [_root_.Perennial.errors.newVar] at Hn
  icases Hn with ⟨%eofl, #Heof, -⟩
  wp_auto
  icases (bBytes_os p 0 (DFrac.own 1) xs).1 $$ Hb with ⟨Hxs, Hgh⟩
  rw [show zero_val (GoArray GoSlice 2) = array.mk 2 [zero_val GoSlice, zero_val GoSlice] from rfl,
    show zero_val (GoArray Bool 2) = array.mk 2 [false, false] from rfl] at *
  ihave IH : (∃ (n : w64) (s0 s1 : GoSlice) (v0 v1 : Bool),
      "i" ∷ i_ptr ↦ n ∗ "bufs" ∷ bufs_ptr ↦ (array.mk 2 [s0, s1] : GoArray GoSlice 2) ∗
      "valid" ∷ valid_ptr ↦ (array.mk 2 [v0, v1] : GoArray Bool 2) ∗
      "%Hn" ∷ ⌜n = W64 0 ∨ n = W64 1 ∨ n = W64 2⌝ ∗
      "Hfile" ∷ db.[DB, go!"file"] ↦ f ∗ "Hfo" ∷ fileOwn f fd p.path (DFrac.own 1) ∗
      "Hfd" ∷ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
      "Hxs" ∷ osBytes p.ino 0 (p.dq (DFrac.own 1)) xs ∗
      "H0" ∷ (⌜n = W64 0⌝ ∨ (s0 ↦* bytesAt (xs.map Prod.fst) 0 4096 ∗
        ⌜v0 = decide (metaValid (metaOf (bytesAt (xs.map Prod.fst) 0 4096)))⌝)) ∗
      "H1" ∷ (⌜n ≠ W64 2⌝ ∨ (s1 ↦* bytesAt (xs.map Prod.fst) 4096 4096 ∗
        ⌜v1 = decide (metaValid (metaOf (bytesAt (xs.map Prod.fst) 4096 4096)))⌝)) : IProp GF)
    $$ [i bufs valid Hfile Hfo Hfd Hxs]
  · iexists W64 0, zero_val GoSlice, zero_val GoSlice, false, false
    simp only [named]
    iframe
    isplitr
    · ipureintro; exact .inl trivial
    isplitr
    · ileft; itrivial
    · ileft; ipureintro; decide
  wp_for IH
  wp_if_destruct
  · have hn2 : n = W64 0 ∨ n = W64 1 := by
      rcases Hn with h | h | h
      · exact .inl h
      · exact .inr h
      · subst h; simp at Hif
    wp_apply wp_slice_make2 (V := w8) $$ [] as %sl ⟨Hsl, -⟩
    · ipureintro; decide
    rw [show (zero_val w8 : w8) = W8 0 from rfl] at *
    have hn1 : n.toNat ≤ 1 := by rcases hn2 with rfl | rfl <;> decide
    have hb : 0 ≤ sint.Z n ∧ sint.Z n < 2 := by rcases hn2 with rfl | rfl <;> decide
    have hoff : (n * W64 4096).toNat = 4096 * n.toNat := by rcases hn2 with rfl | rfl <;> decide
    have hsz : 12288 ≤ xs.length := by omega
    wp_apply os.File.ReadAt.wp_heldW hRead f fd p.path (DFrac.own 1) sl (List.replicate 4096 (W8 0))
      (n * W64 4096) (DFrac.own 1) (p.dq (DFrac.own 1)) (dbFd p.ino) xs _ rfl
      (by rcases hn2 with rfl | rfl <;> decide) (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate, hoff]; omega)
      (by omega) $$ [Hfo Hsl Hfd Hxs] as %nr %err ⟨Hfo, Hfd, Hxs, %vs', Hsl, %hr, #Hek⟩
    · iframe; iframe #; rw [← fileOwn_eq]; iexact Hfo
    rw [List.length_replicate, hoff] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨pe, -, hne⟩
    rotate_left
    · exact absurd hfs hne
    wp_auto
    rw [if_pos hb]
    icases array_acc _ (sint.Z n) _ _ _ (if n = W64 0 then s0 else s1) hb.1
      (by rcases hn2 with rfl | rfl <;> rfl) $$ bufs with ⟨Hbn, Hbback⟩
    wp_auto
    ihave bufs := Hbback $$ Hbn
    have hX : (List.take 4096 (List.drop (4096 * n.toNat) (List.map Prod.fst xs))).length = 4096 := by
      simp; omega
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    ihave %Hp := ownSlice_ptr_pos _ _ _ (by intro h; rw [h] at hX; simp at hX) $$ Hsl
    have hsl4 : sl.len.toNat = 4096 := by rw [hX] at Hlen; word
    wp_apply hPIB db sl (W64 0) (by rw [hsl4]; decide) (by rw [hsl4]; decide) Hp $$ []
    · iframe #
    icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hp $$ Hsl
      with ⟨Hbs, Hback⟩
    rw [flatMap_encode_w8]
    icases persistent_entails_left (internal.common.bytesPointsto_in_bounds _ _ _
      (by intro h; rw [h] at hX; simp at hX)) $$ Hbs with ⟨Hbs, %Hib⟩
    simp only [hX] at Hib
    wp_apply hMeta (sl.ptr +ₗ ((0 * 4096 : Nat) : Int)) (by simpa [Loc.add] using Hp)
      (by simp [Loc.add]; omega)
    try wp_auto
    have e16 : sl.ptr +ₗ ((0 * 4096 : Nat) : Int) +ₗ 16 = sl.ptr +ₗ ((16 : Nat) : Int) := by
      simp [Loc.add]
    rw [e16]
    icases bytesPointsto_view_read (V := Meta) sl.ptr (DFrac.own 1) _ 16 _ rfl
      (by rw [hX]; omega) Hp $$ Hbs with ⟨HM, HMb⟩
    wp_apply hValidate _ _ _ (by simp [Loc.add]; omega) $$ [HM] as %e1 ⟨HM, %He1⟩
    · iframe
    have hmeta : (decode ((List.take 4096 (List.drop (4096 * n.toNat) (List.map Prod.fst xs))).drop 16
        |>.take 64) : Meta) = metaOf (bytesAt (List.map Prod.fst xs) (4096 * n.toNat) 4096) := rfl
    rw [hmeta] at He1
    ihave Hbs := HMb $$ HM
    ihave Hsl := Hback $$ %(List.take 4096 (List.drop (4096 * n.toNat) (List.map Prod.fst xs))) %rfl
      [Hbs]
    · rw [flatMap_encode_w8]; iexact Hbs
    have hpgn : List.take 4096 (List.drop (4096 * n.toNat) (List.map Prod.fst xs)) =
        bytesAt (List.map Prod.fst xs) (4096 * n.toNat) 4096 := rfl
    rw [hpgn]
    cases e1
    all_goals (
      wp_auto
      rw [if_pos hb]
      icases array_acc _ (sint.Z n) _ _ _ (if n = W64 0 then v0 else v1) hb.1
        (by rcases hn2 with rfl | rfl <;> rfl) $$ valid with ⟨Hvn, Hvback⟩
      wp_auto
      ihave valid := Hvback $$ Hvn
      ihave Hfo : fileOwn f fd p.path (DFrac.own 1) $$ [Hfo]
      · rw [fileOwn_eq]; iexact Hfo
      wp_for_post
      rcases hn2 with rfl | rfl
      · simp only [show (sint.Z (W64 0)).toNat = 0 from rfl, List.set,
          show 4096 * (W64 0).toNat = 0 from rfl]
        iframe HΦ Hwa Hm «$res0» db Hgh
        iexists W64 0 + W64 1, sl, s1, _, v1
        simp only [named]
        iframe
        isplitr
        · ipureintro; decide
        isplitl [Hsl]
        · iright; iframe Hsl; ipureintro
          first
            | exact (decide_eq_true (He1.1 rfl)).symm
            | exact (decide_eq_false (fun h => nomatch He1.2 h)).symm
        · ileft; ipureintro; decide
      · simp only [show (sint.Z (W64 1)).toNat = 1 from rfl, List.set,
          show 4096 * (W64 1).toNat = 4096 from rfl]
        icases H0 with (%h0 | H0)
        · exact absurd h0 (by decide)
        iframe HΦ Hwa Hm «$res0» db Hgh
        iexists W64 1 + W64 1, s0, sl, v0, _
        simp only [named]
        iframe
        isplitr
        · ipureintro; decide
        iright; iframe Hsl; ipureintro
        first
          | exact (decide_eq_true (He1.1 rfl)).symm
          | exact (decide_eq_false (fun h => nomatch He1.2 h)).symm)
  · obtain rfl : n = W64 2 := by
      rcases Hn with h | h | h
      · subst h; exact absurd (by decide : sint.Z (W64 0) < sint.Z (W64 2)) Hif
      · subst h; exact absurd (by decide : sint.Z (W64 1) < sint.Z (W64 2)) Hif
      · exact h
    icases H0 with (%h | ⟨Hs0, %hv0⟩)
    · exact absurd h (by decide)
    icases H1 with (%h | ⟨Hs1, %hv1⟩)
    · exact absurd h (by decide)
    icases array_acc _ (sint.Z (W64 0)) _ _ _ v0 (by decide) rfl $$ valid with ⟨Hv0, Hvback⟩
    wp_auto
    ihave valid := Hvback $$ Hv0
    simp only [show (sint.Z (W64 0)).toNat = 0 from rfl, List.set]
    icases array_acc _ (sint.Z (W64 1)) _ _ _ v1 (by decide) rfl $$ valid with ⟨Hv1, Hvback⟩
    wp_auto
    ihave valid := Hvback $$ Hv1
    simp only [show (sint.Z (W64 1)).toNat = 1 from rfl, List.set]
    -- the current meta's slot validates
    have hcv : metaValid (metaOf (bytesAt (xs.map Prod.fst) (4096 * (C.txid % 2)) 4096)) := by
      have h := hmok.2.2.2.2.2.1
      unfold CommitSt.slot at h
      rcases Nat.mod_two_eq_zero_or_one C.txid with ht | ht
      · rw [if_pos ht, himg.1] at h; rw [ht]; exact h
      · rw [if_neg (by omega), himg.2.1] at h; rw [ht]; exact h
    wp_if_destruct
    · iapply HΦ
      isplitr
      · ipureintro; rfl
      iframe Hfile Hwa Hfo Hfd
      ileft
      iframe Hm
      iapply (bBytes_os p 0 (DFrac.own 1) xs).2; iframe
    · icases array_acc _ (sint.Z (W64 0)) _ _ _ v0 (by decide) rfl $$ valid with ⟨Hv0, Hvback⟩
      wp_auto
      ihave valid := Hvback $$ Hv0
      simp only [show (sint.Z (W64 0)).toNat = 0 from rfl, List.set]
      have hXl : (xs.map Prod.fst).length = xs.length := List.length_map _
      have hsz : 12288 ≤ xs.length := by omega
      wp_if_destruct
      · -- slot 0 does not validate: it is `pzSlot C`
        have hinv : ¬ metaValid (metaOf (bytesAt (xs.map Prod.fst) 0 4096)) := fun h => by
          rw [decide_eq_true h] at hv0; cases hv0
        have hpz : pzSlot C = 0 := by
          unfold pzSlot
          rcases Nat.mod_two_eq_zero_or_one C.txid with ht | ht
          · rw [ht] at hcv; exact absurd hcv hinv
          · omega
        have hslot : C.slot (pzSlot C) = bytesAt (xs.map Prod.fst) 0 4096 := by
          rw [hpz, ← himg.1]; rfl
        icases array_acc _ (sint.Z (W64 0)) _ _ _ s0 (by decide) rfl $$ bufs with ⟨Hbn, -⟩
        have hP : (bytesAt (xs.map Prod.fst) 0 4096).length = 4096 :=
          bytesAt_length' _ _ _ (by omega)
        ihave %Hlen := ownSlice_len _ _ _ $$ Hs0
        ihave %Hp := ownSlice_ptr_pos _ _ _ (by intro h; rw [h] at hP; simp at hP) $$ Hs0
        have hsl4 : s0.len.toNat = 4096 := by rw [hP] at Hlen; word
        wp_auto
        wp_apply hPIB db s0 (W64 0) (by rw [hsl4]; decide) (by rw [hsl4]; decide) Hp $$ []
        · iframe #
        icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hp $$ Hs0
          with ⟨Hbs, Hback⟩
        rw [flatMap_encode_w8]
        icases persistent_entails_left (internal.common.bytesPointsto_in_bounds _ _ _
          (by intro h; rw [h] at hP; simp at hP)) $$ Hbs with ⟨Hbs, %Hib⟩
        simp only [hP] at Hib
        wp_apply hMeta (s0.ptr +ₗ ((0 * 4096 : Nat) : Int)) (by simpa [Loc.add] using Hp)
          (by simp [Loc.add]; omega)
        try wp_auto
        have e16 : s0.ptr +ₗ ((0 * 4096 : Nat) : Int) +ₗ 16 = s0.ptr +ₗ ((16 : Nat) : Int) := by
          simp [Loc.add]
        rw [e16]
        icases bytesPointsto_view (V := Meta) s0.ptr (DFrac.own 1) _ 16 (by rw [hP]; omega) Hp
          $$ Hbs with ⟨HM, HMw⟩
        wp_apply hSum (s0.ptr +ₗ ((16 : Nat) : Int)) _ (DFrac.own 1) (by simp [Loc.add]; omega)
          $$ [HM] as HM
        · iframe
        try wp_auto
        wp_apply hSet (s0.ptr +ₗ ((16 : Nat) : Int)) _ _ $$ [HM] as HM
        · iframe
        ihave Hbs := HMw $$ %_ HM
        ihave Hs0 := Hback $$ %(pzPage (C.slot (pzSlot C)))
          %(by rw [pzPage_length _ (by rw [hslot]; exact hP), hP]) [Hbs]
        · rw [flatMap_encode_w8, hslot]; simp only [pzPage, metaOf, bytesAt]; iexact Hbs
        try wp_auto
        -- the poisoning starts (ghost); the page's bytes
        have hpg := pzPage_PzPg hmix C hmok (by rw [hslot]; exact hinv)
        ihave Hb := (bBytes_os p 0 (DFrac.own 1) xs).2 $$ [Hxs Hgh]
        · iframe
        imod bMeta_poison p c hpc C m _ hpg hlo hhi $$ Hinv Hm with Hm
        have hoff : (W64 0 * W64 4096).toNat = 4096 * pzSlot C := by rw [hpz]; rfl
        icases (bBytes_take_drop p 0 (DFrac.own 1) xs (4096 * pzSlot C) (by omega)).1 $$ Hb
          with ⟨Hb0, Hb⟩
        rw [Nat.zero_add]
        icases (bBytes_take_drop p (4096 * pzSlot C) (DFrac.own 1) (xs.drop (4096 * pzSlot C)) 4096
          (by simp; omega)).1 $$ Hb with ⟨Hbj, Hb2⟩
        ihave Hmc : mcellsAny (GF := GF) m.maps (W64 0 * W64 4096).toNat
            ((W64 0 * W64 4096).toNat + (pzPage (C.slot (pzSlot C))).length) $$ []
        · unfold mcellsAny; rw [hmaps]; iapply BigSepM.bigSepM_empty.2; iempintro
        wp_apply wp_bWritePoisonC hWC f fd p.path (DFrac.own 1) s0 (pzPage (C.slot (pzSlot C)))
          (DFrac.own 1) (W64 0 * W64 4096) (DFrac.own 1) (dbFd p.ino) p c hpc C m
          ((xs.drop (4096 * pzSlot C)).take 4096) rfl rfl (by decide) hns hoff hpg.1 (by simp; omega)
          $$ [Hfo Hs0 Hfd Hm Hbj Hmc] as %nw %errw ⟨%hnw, Hfo, Hs0, Hfd, Hmc, %m', %ys, %Hys, Hm, Hys⟩
        · rw [hoff]; iframe; iframe #; rw [← fileOwn_eq]; iexact Hfo
        obtain ⟨rfl, rfl⟩ := hnw
        rw [hoff]
        iapply HΦ
        isplitr
        · ipureintro; rfl
        iframe Hfile Hwa Hfd
        isplitl [Hfo]
        · rw [fileOwn_eq]; iexact Hfo
        iright
        iexists pzPage (C.slot (pzSlot C)), m', ys
        have edd : (xs.drop (4096 * pzSlot C)).drop 4096 = xs.drop (4096 * pzSlot C + 4096) := by
          rw [List.drop_drop, Nat.add_comm]
        rw [edd]
        iframe
        ipureintro; exact ⟨hpg, Hys⟩
      · -- slot 1 does not validate: it is `pzSlot C`
        have hinv : ¬ metaValid (metaOf (bytesAt (xs.map Prod.fst) 4096 4096)) := fun h => by
          rw [decide_eq_true h] at hv1; exact Hif hv1.symm
        have hpz : pzSlot C = 1 := by
          unfold pzSlot
          rcases Nat.mod_two_eq_zero_or_one C.txid with ht | ht
          · omega
          · rw [ht] at hcv; exact absurd hcv hinv
        have hslot : C.slot (pzSlot C) = bytesAt (xs.map Prod.fst) 4096 4096 := by
          rw [hpz, ← himg.2.1]; rfl
        icases array_acc _ (sint.Z (W64 1)) _ _ _ s1 (by decide) rfl $$ bufs with ⟨Hbn, -⟩
        have hP : (bytesAt (xs.map Prod.fst) 4096 4096).length = 4096 :=
          bytesAt_length' _ _ _ (by omega)
        ihave %Hlen := ownSlice_len _ _ _ $$ Hs1
        ihave %Hp := ownSlice_ptr_pos _ _ _ (by intro h; rw [h] at hP; simp at hP) $$ Hs1
        have hsl4 : s1.len.toNat = 4096 := by rw [hP] at Hlen; word
        wp_auto
        wp_apply hPIB db s1 (W64 0) (by rw [hsl4]; decide) (by rw [hsl4]; decide) Hp $$ []
        · iframe #
        icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hp $$ Hs1
          with ⟨Hbs, Hback⟩
        rw [flatMap_encode_w8]
        icases persistent_entails_left (internal.common.bytesPointsto_in_bounds _ _ _
          (by intro h; rw [h] at hP; simp at hP)) $$ Hbs with ⟨Hbs, %Hib⟩
        simp only [hP] at Hib
        wp_apply hMeta (s1.ptr +ₗ ((0 * 4096 : Nat) : Int)) (by simpa [Loc.add] using Hp)
          (by simp [Loc.add]; omega)
        try wp_auto
        have e16 : s1.ptr +ₗ ((0 * 4096 : Nat) : Int) +ₗ 16 = s1.ptr +ₗ ((16 : Nat) : Int) := by
          simp [Loc.add]
        rw [e16]
        icases bytesPointsto_view (V := Meta) s1.ptr (DFrac.own 1) _ 16 (by rw [hP]; omega) Hp
          $$ Hbs with ⟨HM, HMw⟩
        wp_apply hSum (s1.ptr +ₗ ((16 : Nat) : Int)) _ (DFrac.own 1) (by simp [Loc.add]; omega)
          $$ [HM] as HM
        · iframe
        try wp_auto
        wp_apply hSet (s1.ptr +ₗ ((16 : Nat) : Int)) _ _ $$ [HM] as HM
        · iframe
        ihave Hbs := HMw $$ %_ HM
        ihave Hs1 := Hback $$ %(pzPage (C.slot (pzSlot C)))
          %(by rw [pzPage_length _ (by rw [hslot]; exact hP), hP]) [Hbs]
        · rw [flatMap_encode_w8, hslot]; simp only [pzPage, metaOf, bytesAt]; iexact Hbs
        try wp_auto
        -- the poisoning starts (ghost); the page's bytes
        have hpg := pzPage_PzPg hmix C hmok (by rw [hslot]; exact hinv)
        ihave Hb := (bBytes_os p 0 (DFrac.own 1) xs).2 $$ [Hxs Hgh]
        · iframe
        imod bMeta_poison p c hpc C m _ hpg hlo hhi $$ Hinv Hm with Hm
        have hoff : (W64 1 * W64 4096).toNat = 4096 * pzSlot C := by rw [hpz]; rfl
        icases (bBytes_take_drop p 0 (DFrac.own 1) xs (4096 * pzSlot C) (by omega)).1 $$ Hb
          with ⟨Hb0, Hb⟩
        rw [Nat.zero_add]
        icases (bBytes_take_drop p (4096 * pzSlot C) (DFrac.own 1) (xs.drop (4096 * pzSlot C)) 4096
          (by simp; omega)).1 $$ Hb with ⟨Hbj, Hb2⟩
        ihave Hmc : mcellsAny (GF := GF) m.maps (W64 1 * W64 4096).toNat
            ((W64 1 * W64 4096).toNat + (pzPage (C.slot (pzSlot C))).length) $$ []
        · unfold mcellsAny; rw [hmaps]; iapply BigSepM.bigSepM_empty.2; iempintro
        wp_apply wp_bWritePoisonC hWC f fd p.path (DFrac.own 1) s1 (pzPage (C.slot (pzSlot C)))
          (DFrac.own 1) (W64 1 * W64 4096) (DFrac.own 1) (dbFd p.ino) p c hpc C m
          ((xs.drop (4096 * pzSlot C)).take 4096) rfl rfl (by decide) hns hoff hpg.1 (by simp; omega)
          $$ [Hfo Hs1 Hfd Hm Hbj Hmc] as %nw %errw ⟨%hnw, Hfo, Hs1, Hfd, Hmc, %m', %ys, %Hys, Hm, Hys⟩
        · rw [hoff]; iframe; iframe #; rw [← fileOwn_eq]; iexact Hfo
        obtain ⟨rfl, rfl⟩ := hnw
        rw [hoff]
        iapply HΦ
        isplitr
        · ipureintro; rfl
        iframe Hfile Hwa Hfd
        isplitl [Hfo]
        · rw [fileOwn_eq]; iexact Hfo
        iright
        iexists pzPage (C.slot (pzSlot C)), m', ys
        have edd : (xs.drop (4096 * pzSlot C)).drop 4096 = xs.drop (4096 * pzSlot C + 4096) := by
          rw [List.drop_drop, Nat.add_comm]
        rw [edd]
        iframe
        ipureintro; exact ⟨hpg, Hys⟩

end proof

end bbolt
end EtcdGrove
end Perennial
