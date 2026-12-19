/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/prefixInterval.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.prefixInterval

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- The loop's store: the byte at `k`, the last one kept, replaced. -/
theorem take_succ_append_set (p R : List w8) (k : Nat) (hk : k < p.length) (x : w8) :
    (p.take (k + 1) ++ R).set k x = p.take k ++ x :: R := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.append_assoc,
    List.singleton_append, List.set_append_right _ _ (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), Nat.sub_self]
  rfl

theorem take_succ_append_get (p R : List w8) (k : Nat) (hk : k < p.length) :
    (p.take (k + 1) ++ R)[k]? = p[k]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
  simp

/-- The loop's index moved down: the bytes after `i - 1` are those after `i` and `i`'s. -/
theorem prefixInterval_idx_eq (i : w64) (j : Nat) (hi0 : 0 ≤ sint.Z i) (h : sint.Z (i - W64 1) < j)
    (hj : sint.nat i ≥ j) : j = sint.nat i := by
  word

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem prefixInterval.wp_proof : prefixInterval.spec (GF := GF) (hG := hG) := by
  intro pfx ksl esl key e dk de
  wp_start as ⟨Hk, He, %Hsz⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ He
  try wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  try wp_auto
  have hkn : sint.nat (W64 (pfx.length : Int) + ksl.len) = pfx.length + key.length := by word
  wp_apply wp_slice_make2 (V := w8) as %ks ⟨Hks, Hkscap⟩
  · ipureintro; word
  try wp_auto
  wp_apply wp_string_to_bytes pfx as %ps ⟨Hps, -⟩
  wp_apply wp_slice_copy_int ks _ ps _ _ $$ [$Hks $Hps] as %n ⟨%Hn, Hks, -⟩
  simp only [hkn, List.length_replicate] at Hn ⊢
  have hn : sint.Z n = pfx.length := by rw [Hn]; omega
  have hks : List.take (pfx.length + key.length) pfx ++
      List.drop pfx.length (List.replicate (pfx.length + key.length) (zero_val w8)) =
      pfx ++ List.replicate key.length (zero_val w8) := by
    rw [List.take_of_length_le (by omega), List.drop_replicate]; congr 2; omega
  rw [hks]
  ihave %Hksl := ownSlice_len _ _ _ $$ Hks
  ihave %Hkscw := ownSliceCap_wf _ _ $$ Hkscap
  simp only [List.length_append, List.length_replicate] at Hksl
  have hb : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z ks.len ∧ sint.Z ks.len ≤ sint.Z ks.cap := by
    refine ⟨by word, by word, Hkscw.2⟩
  simp only [hb, _root_.and_self, ite_true]
  have hnn : sint.nat n = pfx.length := by word
  icases (ownSlice_split_all n ks (DFrac.own 1) _ ⟨hb.1, hb.2.1⟩).1 $$ Hks with ⟨Hk1, Hk2⟩
  rw [hnn, List.take_left, List.drop_left]
  try wp_auto
  wp_apply wp_slice_copy_int _ _ ksl key dk $$ [$Hk2 $Hk] as %n2 ⟨-, Hk2, Hk⟩
  have h2 : List.take (List.replicate key.length (zero_val w8)).length key ++
      List.drop key.length (List.replicate key.length (zero_val w8)) = key := by
    simp
  rw [h2]
  ihave Hks := ownSlice_combine n ks (DFrac.own 1) pfx key (W64 0) ks.len ⟨by word, by decide, hb.1, hb.2.1⟩ $$ Hk1 Hk2
  ihave Hks := (ownSlice_trivial_slice ks (DFrac.own 1) _).2 $$ Hks
  try wp_auto
  wp_if_destruct
  · -- `len(end) == 1`
    have he1 : e.length = 1 := by rw [Hel.1, Hif]; rfl
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 he1
    have Hbnd : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z esl.len := by rw [Hif]; decide
    simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_load_slice_index esl (sint.Z (W64 0)) [b] de b (by decide) $$ [He] as He
    · iframe He; ipureintro; rfl
    try wp_auto
    wp_if_destruct
    · -- from the key on: `GetPrefixRangeEnd`'s increment, with the carried bytes kept
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      try wp_auto
      have hpn : sint.nat (W64 (pfx.length : Int)) = pfx.length := by word
      wp_apply wp_slice_make2 (V := w8) as %es ⟨Hes, Hescap⟩
      · ipureintro; word
      try wp_auto
      wp_apply wp_string_to_bytes pfx as %ps2 ⟨Hps2, -⟩
      wp_apply wp_slice_copy_int es _ ps2 _ _ $$ [$Hes $Hps2] as %m ⟨-, Hes, -⟩
      have h3 : List.take (List.replicate (sint.nat (W64 (pfx.length : Int))) (zero_val w8)).length pfx ++
          List.drop pfx.length (List.replicate (sint.nat (W64 (pfx.length : Int))) (zero_val w8)) = pfx := by
        rw [hpn]; simp
      rw [h3]
      ihave %Hesl := ownSlice_len _ _ _ $$ Hes
      try wp_auto
      ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "ok" ∷ ok_ptr ↦ false ∗
          "Hes" ∷ es ↦* (pfx.take (sint.Z i + 1).toNat ++
            List.replicate (pfx.length - (sint.Z i + 1).toNat) (W8 0)) ∗
          "%Hi" ∷ ⌜-1 ≤ sint.Z i ∧ sint.Z i < sint.Z es.len ∧
            ∀ j : Nat, sint.Z i < j → ∀ x, pfx[j]? = some x → x = W8 255⌝ : IProp GF) $$ [i ok Hes]
      · iexists (es.len - W64 1)
        have h1 : sint.Z (es.len - W64 1) = sint.Z es.len - 1 := by word
        have h2 : (sint.Z (es.len - W64 1) + 1).toNat = pfx.length := by rw [h1]; word
        rw [h2, List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
        iframe
        ipureintro
        refine ⟨by omega, by omega, ?_⟩
        intro j hj x hx
        have : j < pfx.length := (List.getElem?_eq_some_iff.1 hx).1
        have : (pfx.length : Int) = sint.Z es.len := by word
        omega
      wp_for HI
      wp_if_destruct
      · have hi0 : 0 ≤ sint.Z i := by simpa using Hif
        have hlen : (pfx.length : Int) = sint.Z es.len := by word
        have hk : (sint.Z i + 1).toNat = sint.nat i + 1 := by word
        have hilt : sint.nat i < pfx.length := by word
        obtain ⟨b, hb⟩ : ∃ b, pfx[sint.nat i]? = some b := ⟨_, List.getElem?_eq_getElem hilt⟩
        have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z es.len := ⟨hi0, Hi.2.1⟩
        try simp only [Hbnd, _root_.and_self, ite_true]
        rw [hk]
        try wp_auto
        try simp only [Hbnd, _root_.and_self, ite_true]
        have hget : (pfx.take (sint.nat i + 1) ++
            List.replicate (pfx.length - (sint.nat i + 1)) (W8 0))[(sint.Z i).toNat]? = some b := by
          rw [show (sint.Z i).toNat = sint.nat i from rfl, take_succ_append_get _ _ _ hilt, hb]
        wp_apply wp_load_slice_index es (sint.Z i) _ _ b hi0 $$ [Hes] as Hes
        · iframe Hes; ipureintro; exact hget
        try wp_auto
        try simp only [Hbnd, _root_.and_self, ite_true]
        wp_apply wp_store_slice_index (V := w8) (t := go.byte) es _ _ (b + W8 1) $$ [$Hes] as Hes
        · ipureintro
          simp only [List.length_append, List.length_take, List.length_replicate]
          omega
        rw [show (sint.Z i).toNat = sint.nat i from rfl, take_succ_append_set _ _ _ hilt]
        try wp_auto
        try simp only [Hbnd, _root_.and_self, ite_true]
        have hget2 : (pfx.take (sint.nat i) ++ (b + W8 1) ::
            List.replicate (pfx.length - (sint.nat i + 1)) (W8 0))[(sint.Z i).toNat]? = some (b + W8 1) := by
          rw [show (sint.Z i).toNat = sint.nat i from rfl, List.getElem?_append_right (by simp; omega)]
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hilt)]
        wp_apply wp_load_slice_index es (sint.Z i) _ _ (b + W8 1) hi0 $$ [Hes] as Hes
        · iframe Hes; ipureintro; exact hget2
        try wp_auto
        wp_if_destruct
        · -- `b = 0xff`: the byte becomes `0`, carry on
          have hl : pfx.take (sint.nat i) ++ (b + W8 1) ::
              List.replicate (pfx.length - (sint.nat i + 1)) (W8 0) =
              pfx.take (sint.Z (i - W64 1) + 1).toNat ++
                List.replicate (pfx.length - (sint.Z (i - W64 1) + 1).toNat) (W8 0) := by
            have h1 : (sint.Z (i - W64 1) + 1).toNat = sint.nat i := by word
            rw [h1, Hif, show pfx.length - sint.nat i = (pfx.length - (sint.nat i + 1)) + 1 by omega,
              List.replicate_succ]
          rw [hl]
          wp_for_post
          iframe
          iexists (i - W64 1)
          iframe
          ipureintro
          have Hi1 : sint.Z (i - W64 1) = sint.Z i - 1 := by word
          have hb255 : b = W8 255 := by bv_omega
          refine ⟨by omega, by omega, ?_⟩
          intro j hj x hx
          rcases Nat.lt_or_ge (sint.nat i) j with hj' | hj'
          · exact Hi.2.2 j (by word) x hx
          · have : j = sint.nat i := prefixInterval_idx_eq i j hi0 hj hj'
            subst this
            rw [hb] at hx
            cases hx
            exact hb255
        · -- the byte was below `0xff`: the end is found
          wp_for_post
          try wp_auto
          iapply HΦ
          iframe
          have hb255 : b ≠ W8 255 := by intro h; subst h; exact Hif (by decide)
          have hend : nsEndGo pfx [W8 0] = pfx.take (sint.nat i) ++ (b + W8 1) ::
              List.replicate (pfx.length - (sint.nat i + 1)) (W8 0) := by
            have h0 : nsEndGo pfx [W8 0] = goPfxEnd pfx := by simp [nsEndGo]
            rw [h0, goPfxEnd_of_lt pfx (sint.nat i) b hb hb255
              (fun j hj x hx => Hi.2.2 j (by word) x hx)]
            simp only [List.append_assoc, List.singleton_append]
            congr 3
            omega
          rw [hend]
          iframe
          ipureintro; simp
      · -- the loop ran out: every byte was `0xff`
        have hneg : sint.Z i < 0 := by simpa using Hif
        have Hall : ∀ x ∈ pfx, x = W8 255 := by
          intro x hx
          obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
          exact Hi.2.2 j (by omega) x (by rw [List.getElem?_eq_getElem hj, hjx])
        try wp_auto
        wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
          (Val (LiteralValueV _)))
        iapply wp_slice_literal (V := w8) (t := go.byte) [W8 0]
        wp_auto
        isplitl []
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        try wp_auto
        iapply HΦ
        iframe
        have h0 : nsEndGo pfx [W8 0] = [W8 0] := by simp [nsEndGo, goPfxEnd_of_all pfx Hall]
        rw [h0]
        iframe
        ipureintro; simp
    · have hb0 : ¬ b = W8 0 := Hif
      try wp_auto
      wp_if_destruct
      · try wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        try wp_auto
        have hen : sint.nat (W64 (pfx.length : Int) + esl.len) = pfx.length + ([b]).length := by word
        wp_apply wp_slice_make2 (V := w8) as %es ⟨Hes, Hescap⟩
        · ipureintro; word
        try wp_auto
        wp_apply wp_string_to_bytes pfx as %ps3 ⟨Hps3, -⟩
        wp_apply wp_slice_copy_int es _ ps3 _ _ $$ [$Hes $Hps3] as %n3 ⟨%Hn3, Hes, -⟩
        simp only [hen, List.length_replicate] at Hn3 ⊢
        have hes : List.take (pfx.length + ([b]).length) pfx ++
            List.drop pfx.length (List.replicate (pfx.length + ([b]).length) (zero_val w8)) =
            pfx ++ List.replicate ([b]).length (zero_val w8) := by
          rw [List.take_of_length_le (by omega), List.drop_replicate]; congr 2; omega
        rw [hes]
        ihave %Hesl := ownSlice_len _ _ _ $$ Hes
        ihave %Hescw := ownSliceCap_wf _ _ $$ Hescap
        simp only [List.length_append, List.length_replicate] at Hesl
        have hn3 : sint.Z n3 = pfx.length := by rw [Hn3]; omega
        have hb3 : 0 ≤ sint.Z n3 ∧ sint.Z n3 ≤ sint.Z es.len ∧ sint.Z es.len ≤ sint.Z es.cap :=
          ⟨by word, by word, Hescw.2⟩
        try simp only [hb3, _root_.and_self, ite_true]
        have hnn3 : sint.nat n3 = pfx.length := by word
        icases (ownSlice_split_all n3 es (DFrac.own 1) _ ⟨hb3.1, hb3.2.1⟩).1 $$ Hes with ⟨He1, He2⟩
        rw [hnn3, List.take_left, List.drop_left]
        try wp_auto
        wp_apply wp_slice_copy_int _ _ esl ([b]) de $$ [$He2 $He] as %n4 ⟨-, He2, He⟩
        have h4 : List.take (List.replicate ([b]).length (zero_val w8)).length ([b]) ++
            List.drop ([b]).length (List.replicate ([b]).length (zero_val w8)) = ([b]) := by
          simp
        rw [h4]
        ihave Hes := ownSlice_combine n3 es (DFrac.own 1) pfx ([b]) (W64 0) es.len
          ⟨by word, by decide, hb3.1, hb3.2.1⟩ $$ He1 He2
        ihave Hes := (ownSlice_trivial_slice es (DFrac.own 1) _).2 $$ Hes
        try wp_auto
        iapply HΦ
        iframe
        have h5 : nsEndGo pfx ([b]) = pfx ++ ([b]) := by
          simp only [nsEndGo, List.cons_ne_nil, ↓reduceIte, List.cons.injEq, _root_.and_true]
          simp only [hb0, ↓reduceIte]
        rw [h5]
        iframe
        ipureintro; simp
      · exfalso
        have : esl.len = W64 1 := by word
        rw [this] at Hif; exact Hif (by decide)
  · -- `len(end) != 1`
    have hl1 : ¬ esl.len = W64 1 := Hif
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      try wp_auto
      have hen : sint.nat (W64 (pfx.length : Int) + esl.len) = pfx.length + (e).length := by word
      wp_apply wp_slice_make2 (V := w8) as %es ⟨Hes, Hescap⟩
      · ipureintro; word
      try wp_auto
      wp_apply wp_string_to_bytes pfx as %ps3 ⟨Hps3, -⟩
      wp_apply wp_slice_copy_int es _ ps3 _ _ $$ [$Hes $Hps3] as %n3 ⟨%Hn3, Hes, -⟩
      simp only [hen, List.length_replicate] at Hn3 ⊢
      have hes : List.take (pfx.length + (e).length) pfx ++
          List.drop pfx.length (List.replicate (pfx.length + (e).length) (zero_val w8)) =
          pfx ++ List.replicate (e).length (zero_val w8) := by
        rw [List.take_of_length_le (by omega), List.drop_replicate]; congr 2; omega
      rw [hes]
      ihave %Hesl := ownSlice_len _ _ _ $$ Hes
      ihave %Hescw := ownSliceCap_wf _ _ $$ Hescap
      simp only [List.length_append, List.length_replicate] at Hesl
      have hn3 : sint.Z n3 = pfx.length := by rw [Hn3]; omega
      have hb3 : 0 ≤ sint.Z n3 ∧ sint.Z n3 ≤ sint.Z es.len ∧ sint.Z es.len ≤ sint.Z es.cap :=
        ⟨by word, by word, Hescw.2⟩
      try simp only [hb3, _root_.and_self, ite_true]
      have hnn3 : sint.nat n3 = pfx.length := by word
      icases (ownSlice_split_all n3 es (DFrac.own 1) _ ⟨hb3.1, hb3.2.1⟩).1 $$ Hes with ⟨He1, He2⟩
      rw [hnn3, List.take_left, List.drop_left]
      try wp_auto
      wp_apply wp_slice_copy_int _ _ esl (e) de $$ [$He2 $He] as %n4 ⟨-, He2, He⟩
      have h4 : List.take (List.replicate (e).length (zero_val w8)).length (e) ++
          List.drop (e).length (List.replicate (e).length (zero_val w8)) = (e) := by
        simp
      rw [h4]
      ihave Hes := ownSlice_combine n3 es (DFrac.own 1) pfx (e) (W64 0) es.len
        ⟨by word, by decide, hb3.1, hb3.2.1⟩ $$ He1 He2
      ihave Hes := (ownSlice_trivial_slice es (DFrac.own 1) _).2 $$ Hes
      try wp_auto
      iapply HΦ
      iframe
      have h5 : nsEndGo pfx (e) = pfx ++ (e) := by
        have hne : e ≠ [] := by intro h; subst h; simp at Hel; word
        have hn0 : e ≠ [W8 0] := by intro h; subst h; simp at Hel; exact hl1 (by word)
        unfold nsEndGo
        simp only [hne, hn0, ↓reduceIte]
      rw [h5]
      iframe
      ipureintro; intro h; subst h; simp at Hel; word
    · -- an empty end: `pfxEnd` stays `nil`
      have he0 : e = [] := by
        have : sint.Z esl.len < 1 := by simpa using Hif
        apply List.eq_nil_of_length_eq_zero; word
      subst he0
      try wp_auto
      iapply HΦ
      iframe
      ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
      have hz : (zero_val GoSlice) = slice.nil := rfl
      have hn : nsEndGo pfx [] = [] := by simp [nsEndGo]
      rw [hz, hn]
      iframe
      isplitl [Hnil]
      · iexact Hnil
      ipureintro; intro; rfl

end proof

end EtcdGrove
end Perennial
