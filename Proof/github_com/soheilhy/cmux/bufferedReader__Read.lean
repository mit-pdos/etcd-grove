/-
The proof of `(*bufferedReader).Read`: a replay copies from the kept bytes; else the source is read, and what it gave is
kept while sniffing.
-/
module

public import Spec.github_com.soheilhy.cmux.bufferedReader__Read
public import Perennial.Spec.bytes.Buffer__Cap
public import Perennial.Spec.bytes.Buffer__Bytes
public import Perennial.Spec.bytes.Buffer__Write

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.bufferedReader.Read.wp_proof
    (hBytes : bytes.Buffer.Bytes.spec (GF := GF) (hG := hG))
    (hCap : bytes.Buffer.Cap.spec (GF := GF) (hG := hG))
    (hWrite : bytes.Buffer.Write.spec (GF := GF) (hG := hG)) :
    cmux.bufferedReader.Read.spec (GF := GF) (hG := hG) := by
  intro b ii S Rd sn j e R p xs
  wp_start as ⟨#Hsrc, #HR, %hpos, HS, H, Hp⟩
  iunfold cmux.isBufSrc at Hsrc
  iunfold connReadOk at HR
  iunfold cmux.sniffRd at H
  icases H with ⟨%d, %B, %Bf, %n, %rd, HB, H1, H2, H3, H4, H5, %h⟩
  obtain ⟨h0, hk, hend, h⟩ := h
  ihave %hpl := ownSlice_len $$ Hp
  wp_auto
  wp_if_destruct
  · -- a replay of kept bytes
    obtain ⟨-, hn, rfl, rfl⟩ : sint.Z rd < sint.Z n ∧ sint.Z n = B.length ∧ Bf = B ∧ R = B.take (sint.nat rd) := by
      rcases h with h | h
      · exact h
      · omega
    wp_apply hBytes _ Bf $$ [$H5] as %s ⟨Hs, Hback⟩
    ihave %hsl := ownSlice_len $$ Hs
    ihave %hwf := ownSlice_wf $$ Hs
    have Hb : 0 ≤ sint.Z rd ∧ sint.Z rd ≤ sint.Z n ∧ sint.Z n ≤ sint.Z s.cap := ⟨h0, by omega, by word⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    have hsn : n = s.len := by word
    subst hsn
    icases (ownSlice_split_all rd s _ _ ⟨h0, by omega⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
    wp_apply wp_slice_copy_int $$ [Hp Hs2] as %k ⟨%hk0, Hp, Hs2⟩
    · iframe
    ihave Hs := ownSlice_combine (GF := GF) (V := w8) rd s (DFrac.own 1) _ _ (W64 0) s.len
      ⟨by rw [List.length_take]; word, by decide, h0, by omega⟩ $$ Hs1 Hs2
    rw [List.take_append_drop]
    ihave Hs := ownSlice_trivial_slice_2 $$ Hs
    ihave H5 := Hback $$ Hs
    have hdl : (Bf.drop (sint.nat rd)).length = Bf.length - sint.nat rd := List.length_drop
    have hkn : sint.nat k = min xs.length (Bf.length - sint.nat rd) := by
      rw [show sint.nat k = (sint.Z k).toNat from rfl, hk0, hdl]; simp
    have hyl : ((Bf.drop (sint.nat rd)).take xs.length).length = sint.nat k := by
      rw [List.length_take, hdl, hkn]
    have hrl : sint.nat rd < Bf.length := by word
    have hrd : sint.nat (rd + k) = sint.nat rd + sint.nat k := by
      have : sint.nat rd + sint.nat k ≤ Bf.length := by omega
      word
    wp_auto
    have he : e = .live := by
      rcases Decidable.em (e = .live) with h | h
      · exact h
      · have := (hend h).2; omega
    subst he
    iapply HΦ
    unfold connReadPost
    iexists (Bf.drop (sint.nat rd)).take xs.length, .live
    have hd : xs.drop (Bf.drop (sint.nat rd)).length = xs.drop ((Bf.drop (sint.nat rd)).take xs.length).length := by
      rw [hyl, hdl, hkn]
      rcases Nat.le_total (Bf.length - sint.nat rd) xs.length with h | h
      · rw [Nat.min_eq_right h]
      · rw [Nat.min_eq_left h, List.drop_eq_nil_of_le h, List.drop_length]
    rw [← hd]
    iframe Hp
    isplitr
    · ipureintro
      rw [hyl]
      exact ⟨by word, by omega⟩
    isplitl
    · unfold cmux.sniffRd
      iexists d, Bf, Bf, s.len, rd + k
      iframe
      ipureintro
      refine ⟨by word, hk, fun h => absurd rfl h, ?_⟩
      have hR : Bf.take (sint.nat rd) ++ (Bf.drop (sint.nat rd)).take xs.length = Bf.take (sint.nat (rd + k)) := by
        rw [hrd, List.take_add]
        congr 1
        rw [hkn]
        rcases Nat.le_total (Bf.length - sint.nat rd) xs.length with h | h
        · rw [Nat.min_eq_right h, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        · rw [Nat.min_eq_left h]
      rw [hR]
      by_cases hlt : sint.nat (rd + k) < Bf.length
      · left; exact ⟨by word, hn, rfl, rfl⟩
      · right; exact ⟨by word, List.take_of_length_le (by omega)⟩
    · ileft
      isplit
      rotate_left
      · iintro %i %h; cases h
      ipureintro
      refine ⟨rfl, ?_, nofun, rfl⟩
      intro hnil
      rw [hnil] at hyl
      simp only [List.length_nil] at hyl
      omega
  · -- nothing left to replay: the source is read
    obtain ⟨hrn, rfl⟩ : sint.Z rd = sint.Z n ∧ R = B := by
      rcases h with h | h
      · omega
      · exact h
    clear h
    -- the kept bytes are dropped once they are replayed for the last time
    wp_bind (If _ _ _)
    iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ s_ptr ↦ b ∗ b.[cmux.bufferedReader, go!"sniffing"] ↦ sn ∗ ∃ Bf',
      bytes.ownBuffer (b.[cmux.bufferedReader, go!"buffer"]) Bf' ∗ ⌜sn = true → Bf' = R⌝)) $$ [H5 H3 s]
    · cases sn
      · simp only [Bool.not_false, ↓reduceIte]
        wp_auto
        wp_apply hCap _ Bf $$ [$H5] as %c ⟨H5, %_⟩
        wp_if_destruct
        · (try iapply wp_value)
          iframe
          ipureintro; simp
        · iunfold bytes.ownBuffer at H5
          icases H5 with ⟨%bv, %all, Hbv, -, -, -⟩
          wp_auto
          (try iapply wp_value)
          iframe
          isplitr
          · ipureintro; rfl
          iexists []
          isplitl
          · iapply bytes.ownBuffer_new
            iframe
          · ipureintro; simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        wp_auto
        (try iapply wp_value)
        iframe
        isplitr
        · ipureintro; rfl
        · ipureintro; intro _; exact hk rfl
    iintro %v ⟨%hv, s, H3, %Bf', H5, %hk'⟩
    subst hv
    wp_auto
    wp_bind (App (Val #(methods ii.ty go!"Read" ii.v)) (Val #p))
    iapply HR $$ %j %d %R %p %xs [HS HB Hp]
    · iframe HS HB Hp
      ipureintro; exact hpos
    iintro !> %k %err HQ
    iunfold connReadPost at HQ
    icases HQ with ⟨%ys, %d', %hk0, Hp, HB, HE⟩
    ihave HE : ((⌜err = interface.nil ∧ ys ≠ [] ∧ d ≠ .ended ∧ d' = .live⌝ ∗ (∀ i, ⌜d = .failed i⌝ → S (i + 1))) ∨
        (⌜ys = []⌝ ∗ (⌜(d = .ended → d' = .ended) ∧ (d ≠ .ended → ∃ i, j ≤ i ∧ d' = .failed i)⌝ ∗ connErrOk err ∨
          ⌜d' = .ended⌝ ∗ connEOF err)) : IProp GF) $$ [HE]
    · icases HE with (H | ⟨%hy, #He⟩ | ⟨%hy, #He⟩)
      · ileft; iexact H
      · iright
        isplit
        · ipureintro; exact hy.1
        · ileft
          iframe He
          ipureintro; exact hy.2
      · iright
        isplit
        · ipureintro; exact hy.1
        · iright
          iframe He
          ipureintro; exact hy.2
    icases HE with (⟨%he, HSj⟩ | ⟨%hy, #He⟩)
    · obtain ⟨rfl, hy, hdn, rfl⟩ := he
      have hen : e ≠ .ended ∧ ∀ i, e = .failed i → d = .failed i := by
        refine ⟨fun h => ?_, fun i h => ?_⟩
        · rcases (hend (by rw [h]; nofun)).1 with h' | h'
          · exact hdn (h'.trans h)
          · exact hdn h'
        · rcases (hend (by rw [h]; nofun)).1 with h' | h'
          · exact h'.trans h
          · exact absurd h' hdn
      have hyl : 0 < ys.length := List.length_pos_iff.mpr hy
      wp_auto
      have hgt : sint.Z (W64 0) < sint.Z k := by word
      simp only [hgt, _root_.decide_true, ↓reduceIte]
      wp_auto
      have hkl : sint.nat k = ys.length := by word
      cases sn
      · (try simp only [Bool.false_eq_true, ↓reduceIte])
        (try wp_auto)
        iapply HΦ
        unfold connReadPost
        iexists ys, .live
        iframe Hp
        isplitr
        · ipureintro; exact hk0
        isplitl [HB H1 H2 H3 H4 H5]
        · unfold cmux.sniffRd
          iexists .live, R ++ ys, Bf', n, rd
          iframe
          ipureintro
          exact ⟨h0, (fun h => absurd h Bool.false_ne_true), (fun h => absurd rfl h), Or.inr ⟨hrn, rfl⟩⟩
        · ileft
          isplitr
          · ipureintro; exact ⟨rfl, hy, hen.1, rfl⟩
          · iintro %i %h
            iapply HSj $$ %i %(hen.2 i h)
      · (try simp only [↓reduceIte])
        (try wp_auto)
        obtain rfl := hk' rfl
        ihave %hwf := ownSlice_wf $$ Hp
        have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z p.cap := by
          refine ⟨by decide, by word, by word⟩
        simp only [hb, _root_.and_self, ↓reduceIte]
        wp_auto
        icases (ownSlice_split_all k p _ _ ⟨by word, by word⟩).1 $$ Hp with ⟨Hp1, Hp2⟩
        rw [hkl, List.take_left, List.drop_left]
        wp_apply hWrite _ Bf' _ _ ys $$ [$H5 $Hp1] as ⟨H5, Hp1⟩
        ihave Hp := ownSlice_combine (GF := GF) (V := w8) k p (DFrac.own 1) _ _ (W64 0) p.len
          ⟨by word, by decide, by word, by word⟩ $$ Hp1 Hp2
        ihave Hp := ownSlice_trivial_slice_2 $$ Hp
        iapply HΦ
        unfold connReadPost
        iexists ys, .live
        iframe Hp
        isplitr
        · ipureintro; exact hk0
        isplitl [HB H1 H2 H3 H4 H5]
        · unfold cmux.sniffRd
          iexists .live, Bf' ++ ys, Bf' ++ ys, n, rd
          iframe
          ipureintro
          exact ⟨h0, fun _ => rfl, (fun h => absurd rfl h), Or.inr ⟨hrn, rfl⟩⟩
        · ileft
          isplitr
          · ipureintro; exact ⟨rfl, hy, hen.1, rfl⟩
          · iintro %i %h
            iapply HSj $$ %i %(hen.2 i h)
    · subst hy
      wp_auto
      have hgt : ¬ sint.Z (W64 0) < sint.Z k := by
        have := hk0.1
        simp only [List.length_nil] at this
        word
      simp only [hgt, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      unfold connReadPost
      icases He with (⟨%hdd, #He⟩ | ⟨%hd', #He⟩)
      · -- an error of the source: it failed, or had ended before
        obtain ⟨e', he1, he2, he3⟩ : ∃ e' : RdSt, (e = .ended → e' = .ended) ∧ (e ≠ .ended → ∃ i, j ≤ i ∧ e' = .failed i) ∧
            (d' = e' ∨ d' = .ended) := by
          by_cases hde : d = .ended
          · by_cases hee : e = .ended
            · exact ⟨.ended, fun _ => rfl, fun h => absurd hee h, .inl (hdd.1 hde)⟩
            · exact ⟨.failed j, fun h => absurd h hee, fun _ => ⟨j, Nat.le_refl _, rfl⟩, .inr (hdd.1 hde)⟩
          · obtain ⟨i, hi, hd'⟩ := hdd.2 hde
            have hee : e ≠ .ended := by
              intro h
              rcases (hend (by rw [h]; nofun)).1 with h' | h'
              · exact hde (h'.trans h)
              · exact hde h'
            exact ⟨d', fun h => absurd h hee, fun _ => ⟨i, hi, hd'⟩, .inl rfl⟩
        iexists [], e'
        iframe Hp
        isplitr
        · ipureintro; exact hk0
        isplitl
        · unfold cmux.sniffRd
          rw [List.append_nil]
          iexists d', R, Bf', n, rd
          iframe
          ipureintro
          exact ⟨h0, hk', fun _ => ⟨he3, hrn⟩, Or.inr ⟨hrn, rfl⟩⟩
        · iright; ileft
          iframe He
          ipureintro; exact ⟨rfl, he1, he2⟩
      · -- the source ended, and nothing is left to replay
        iexists [], .ended
        iframe Hp
        isplitr
        · ipureintro; exact hk0
        isplitl
        · unfold cmux.sniffRd
          rw [List.append_nil]
          iexists d', R, Bf', n, rd
          iframe
          ipureintro
          exact ⟨h0, hk', fun _ => ⟨.inl hd', hrn⟩, Or.inr ⟨hrn, rfl⟩⟩
        · iright; iright
          iframe He
          ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
