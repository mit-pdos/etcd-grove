/-
The proof of `jsoncodec.unqEsc` (`Net/Spec/models_lab/jsoncodec/unqEsc.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.unqEsc
public import Net.Spec.models_lab.jsoncodec.byteAt
public import Net.Spec.models_lab.jsoncodec.hex4
public import Net.Spec.models_lab.jsoncodec.appendRune
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

theorem escF_short (bs : List w8) (j : Nat) (h : bs.length ≤ j + 1) : escF bs j = ([W8 92], j + 1) := by
  unfold escF; rw [if_pos h]

theorem escF_simple (bs : List w8) (j : Nat) (h : ¬ bs.length ≤ j + 1) (c : w8)
    (hc : escSimple (bs.getD (j + 1) (W8 0)) = some c) : escF bs j = ([c], j + 2) := by
  unfold escF; rw [if_neg h, hc]

theorem escF_notu (bs : List w8) (j : Nat) (h : ¬ bs.length ≤ j + 1)
    (hc : escSimple (bs.getD (j + 1) (W8 0)) = none) (hu : bs.getD (j + 1) (W8 0) ≠ W8 117) :
    escF bs j = ([W8 92], j + 1) := by
  unfold escF; rw [if_neg h, hc]; dsimp only; rw [if_neg hu]

theorem escF_u (bs : List w8) (j : Nat) (h : ¬ bs.length ≤ j + 1)
    (hu : bs.getD (j + 1) (W8 0) = W8 117) : escF bs j = escU bs j := by
  have hc : escSimple (bs.getD (j + 1) (W8 0)) = none := by rw [hu]; rfl
  unfold escF; rw [if_neg h, hc]; dsimp only; rw [if_pos hu]

theorem unqEsc.wp_proof (wp_byteAt : byteAt.spec (GF := GF) (hG := hG))
    (wp_hex4 : hex4.spec (GF := GF) (hG := hG))
    (wp_appendRune : appendRune.spec (GF := GF) (hG := hG)) :
    unqEsc.spec (GF := GF) (hG := hG) := by
  intro out os b dq bs j hj
  wp_start as ⟨Ho, Hocap, Hs⟩
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  have e1 : uint.nat (j + W64 1) = uint.nat j + 1 := by word
  have e2 : uint.nat (j + W64 2) = uint.nat j + 2 := by word
  have e6 : uint.nat (j + W64 6) = uint.nat j + 6 := by word
  have e7 : uint.nat (j + W64 7) = uint.nat j + 7 := by word
  have e8 : uint.nat (j + W64 8) = uint.nat j + 8 := by word
  try wp_auto
  wp_if_destruct
  · rw [escF_short bs _ (by word)]
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [show j + W64 1 = W64 ((uint.nat j + 1 : Nat) : Int) by word]
    iapply HΦ
    iframe
  have hn : ¬ bs.length ≤ uint.nat j + 1 := by word
  wp_apply wp_byteAt $$ Hs as Hs
  rw [e1]
  generalize he : bs.getD (uint.nat j + 1) (W8 0) = e
  have hs : ∀ c, escSimple e = some c → escF bs (uint.nat j) = ([c], uint.nat j + 2) :=
    fun c hc => escF_simple bs _ hn c (by rw [he]; exact hc)
  wp_if_destruct
  · have n34 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 34) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n34 := Hif
  try wp_auto
  wp_if_destruct
  · have n92 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 92) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n92 := Hif
  wp_if_destruct
  · have n47 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 47) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n47 := Hif
  try wp_auto
  wp_if_destruct
  · have h98 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 8) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n98 := Hif
  try wp_auto
  wp_if_destruct
  · have h102 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 12) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n102 := Hif
  try wp_auto
  wp_if_destruct
  · have h110 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 10) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n110 := Hif
  try wp_auto
  wp_if_destruct
  · have h114 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 13) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n114 := Hif
  try wp_auto
  wp_if_destruct
  · have h116 := Hif
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hs (W8 9) (by subst_vars; unfold escSimple; simp), w64_add2 j (by omega)]
    iapply HΦ
    iframe
  have n116 := Hif
  try wp_auto
  have hnone : escSimple e = none := by
    unfold escSimple; simp_all
  wp_if_destruct
  · rw [escF_u bs _ hn he]
    try wp_auto
    wp_apply (wp_hex4 b dq bs (j + W64 2) (by word)) $$ Hs as Hs
    rw [e2]
    try wp_auto
    cases hok : hex4Ok bs (uint.nat j + 2)
    · try wp_auto
      wp_apply wp_slice_literal (V := w8)
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
      try wp_auto
      rw [show escU bs (uint.nat j) = ([W8 92], uint.nat j + 1) by unfold escU; rw [if_pos hok],
        w64_succ j (by omega)]
      iapply HΦ
      iframe
    have nok : ¬ hex4Ok bs (uint.nat j + 2) = false := by simp [hok]
    try wp_auto
    wp_if_destruct
    · have hr : escU bs (uint.nat j) = (encR (hex4V bs (uint.nat j + 2)), uint.nat j + 6) := by
        unfold escU; rw [if_neg nok, if_pos (Or.inl Hif)]
      wp_apply wp_appendRune $$ [$Ho $Hocap] as %o' ⟨Ho, Hocap⟩
      try wp_auto
      rw [hr, w64_add6 j (by omega)]
      iapply HΦ
      iframe
    have lo := Hif
    wp_if_destruct
    · have hr : escU bs (uint.nat j) = (encR (hex4V bs (uint.nat j + 2)), uint.nat j + 6) := by
        unfold escU; rw [if_neg nok, if_pos (Or.inr Hif)]
      wp_apply wp_appendRune $$ [$Ho $Hocap] as %o' ⟨Ho, Hocap⟩
      try wp_auto
      rw [hr, w64_add6 j (by omega)]
      iapply HΦ
      iframe
    have hi := Hif
    have hU : escU bs (uint.nat j) = if surPair bs (uint.nat j) = true then
        (encR (pairCP (hex4V bs (uint.nat j + 2)) (hex4V bs (uint.nat j + 8))), uint.nat j + 12)
        else (fffd, uint.nat j + 6) := by
      unfold escU; rw [if_neg nok, if_neg (fun h => h.elim lo hi)]
    rw [hU]
    wp_if_destruct
    · have A1 := Hif
      wp_if_destruct
      · have A2 : uint.nat j + 7 < bs.length := by word
        wp_apply wp_byteAt $$ Hs as Hs
        rw [e6]
        try wp_auto
        wp_if_destruct
        · have A3 := Hif
          wp_apply wp_byteAt $$ Hs as Hs
          rw [e7]
          try wp_auto
          wp_if_destruct
          · have A4 := Hif
            try wp_auto
            wp_apply (wp_hex4 b dq bs (j + W64 8) (by word)) $$ Hs as Hs
            rw [e8]
            try wp_auto
            cases hok2 : hex4Ok bs (uint.nat j + 8)
            · try wp_auto
              have hsp := surPair_false bs (uint.nat j) (by rintro ⟨-, -, -, -, h, -⟩; rw [hok2] at h; cases h)
              try wp_auto
              wp_apply wp_slice_literal (V := w8)
              isplitr
              · ipureintro; rfl
              iintro %lsl ⟨Hlsl, -⟩
              wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
              try wp_auto
              rw [if_neg hsp, w64_add6 j (by omega)]
              iapply HΦ
              iframe
            try wp_auto
            wp_if_destruct
            · have A5 := Hif
              wp_if_destruct
              · have hsp : surPair bs (uint.nat j) = true :=
                  (surPair_eq bs (uint.nat j)).2 ⟨A1, A2, A3, A4, hok2, A5, Hif⟩
                try wp_auto
                wp_apply wp_appendRune $$ [$Ho $Hocap] as %o' ⟨Ho, Hocap⟩
                try wp_auto
                rw [if_pos hsp, w64_add12 j (by omega)]
                unfold pairCP
                iapply HΦ
                iframe
              have hsp := surPair_false bs (uint.nat j) (by rintro ⟨-, -, -, -, -, -, h⟩; exact Hif h)
              try wp_auto
              wp_apply wp_slice_literal (V := w8)
              isplitr
              · ipureintro; rfl
              iintro %lsl ⟨Hlsl, -⟩
              wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
              try wp_auto
              rw [if_neg hsp, w64_add6 j (by omega)]
              iapply HΦ
              iframe
            have hsp := surPair_false bs (uint.nat j) (by rintro ⟨-, -, -, -, -, h, -⟩; exact Hif h)
            try wp_auto
            wp_apply wp_slice_literal (V := w8)
            isplitr
            · ipureintro; rfl
            iintro %lsl ⟨Hlsl, -⟩
            wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
            try wp_auto
            rw [if_neg hsp, w64_add6 j (by omega)]
            iapply HΦ
            iframe
          have hsp := surPair_false bs (uint.nat j) (by rintro ⟨-, -, -, h, -⟩; exact Hif h)
          try wp_auto
          wp_apply wp_slice_literal (V := w8)
          isplitr
          · ipureintro; rfl
          iintro %lsl ⟨Hlsl, -⟩
          wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
          try wp_auto
          rw [if_neg hsp, w64_add6 j (by omega)]
          iapply HΦ
          iframe
        have hsp := surPair_false bs (uint.nat j) (by rintro ⟨-, -, h, -⟩; exact Hif h)
        try wp_auto
        wp_apply wp_slice_literal (V := w8)
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hlsl, -⟩
        wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
        try wp_auto
        rw [if_neg hsp, w64_add6 j (by omega)]
        iapply HΦ
        iframe
      have hsp := surPair_false bs (uint.nat j) (by rintro ⟨-, h, -⟩; apply Hif; word)
      try wp_auto
      wp_apply wp_slice_literal (V := w8)
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
      try wp_auto
      rw [if_neg hsp, w64_add6 j (by omega)]
      iapply HΦ
      iframe
    have hsp := surPair_false bs (uint.nat j) (by rintro ⟨h, -⟩; exact Hif h)
    try wp_auto
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [if_neg hsp, w64_add6 j (by omega)]
    iapply HΦ
    iframe
  have hu : e ≠ W8 117 := Hif
  wp_apply wp_slice_literal (V := w8)
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
  try wp_auto
  rw [escF_notu bs _ hn (by rw [he]; exact hnone) (by rw [he]; exact hu), w64_succ j (by omega)]
  iapply HΦ
  iframe

end proof

end models_lab.jsoncodec
end Perennial
