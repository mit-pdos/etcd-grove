/-
The proof of `Spec/google_golang_org/grpc/encodeGrpcMessageUnchecked.lean` over the translated model
(`model_http_util.go`):

```go
func encodeGrpcMessageUnchecked(msg string) string {
	var sb strings.Builder
	for len(msg) > 0 {
		r, size := utf8.DecodeRuneInString(msg)
		for _, b := range []byte(string(r)) {
			if size > 1 {
				fmt.Fprintf(&sb, "%%%02X", b)
				continue
			}
			if b >= spaceByte && b <= tildeByte && b != percentByte {
				sb.WriteByte(b)
			} else {
				fmt.Fprintf(&sb, "%%%02X", b)
			}
		}
		msg = msg[size:]
	}
	return sb.String()
}
```

over `utf8.DecodeRuneInString`'s, `fmt.Fprintf`'s (`SprintfOut.pct_02X_uint8`) and `strings.Builder`'s
specs (the builder is `Fprintf`'s writer: `strings.Builder.writeSpec`). Each byte of `string(r)` is
written `pctByte b`: a rune of more than one byte is not ASCII, so its bytes are all `0x80` or above
(`runeString_high`), which `pctByte` percent-encodes too.
-/
module

public import Spec.google_golang_org.grpc.encodeGrpcMessageUnchecked
public import Perennial.Spec.unicode.utf8.DecodeRuneInString
public import Perennial.Spec.fmt.Fprintf
public import Perennial.Spec.strings.Builder__WriteByte
public import Perennial.Spec.strings.Builder__String
public import Perennial.Proof.strings.BuilderWriter

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- More fuel than the length changes nothing. -/
private theorem utf8FixN_fuel (n m : Nat) (s : GoString) (hn : s.length ≤ n) (hm : s.length ≤ m) :
    grpcHdr.utf8FixN n s = grpcHdr.utf8FixN m s := by
  induction n generalizing m s with
  | zero =>
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases m <;> simp [grpcHdr.utf8FixN]
  | succ n ih =>
    cases m with
    | zero =>
      have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [grpcHdr.utf8FixN]
    | succ m =>
      simp only [grpcHdr.utf8FixN]
      by_cases hs : s = []
      · simp [hs]
      · have hlt : 0 < s.length := List.length_pos_iff.mpr hs
        have := go.decodeRune_snd s 0 hlt
        simp only [hs, ↓reduceIte]
        rw [ih m _ (by simp; omega) (by simp; omega)]

/-- One rune of a non-empty `s`. -/
private theorem utf8Fix_cons (s : GoString) (hs : s ≠ []) :
    grpcHdr.utf8Fix s = go.runeString (sint.Z (go.decodeRune s 0).1) ++
      grpcHdr.utf8Fix (s.drop (go.decodeRune s 0).2) := by
  have hlt : 0 < s.length := List.length_pos_iff.mpr hs
  have := go.decodeRune_snd s 0 hlt
  unfold grpcHdr.utf8Fix
  obtain ⟨n, hn⟩ : ∃ n, s.length = n + 1 := ⟨s.length - 1, by omega⟩
  rw [hn]
  simp only [grpcHdr.utf8FixN, hs, ↓reduceIte]
  exact congrArg (go.runeString (sint.Z (go.decodeRune s 0).1) ++ ·)
    (utf8FixN_fuel _ _ _ (by simp; omega) (Nat.le_refl _))

/-- The rune `decodeMulti` reads is not ASCII (`U+FFFD` for an invalid sequence). -/
private theorem decodeMulti_high (t : GoString) : 0x7F < sint.Z (go.decodeMulti t).1 := by
  have hE : sint.Z go.runeError = 0xFFFD := go.runeError_sint
  unfold go.decodeMulti
  simp only
  repeat' split
  all_goals first | omega | (simp only at *; omega)

/-- A rune of more than one byte is not ASCII. -/
private theorem decodeRune_wide (s : GoString) (h : 1 < (go.decodeRune s 0).2) :
    ¬ (0 ≤ sint.Z (go.decodeRune s 0).1 ∧ sint.Z (go.decodeRune s 0).1 < 0x80) := by
  unfold go.decodeRune at h ⊢
  simp only [List.drop_zero] at h ⊢
  by_cases hb : uint.Z (s.getD 0 0) < 0x80
  · simp only [hb, ↓reduceIte] at h; omega
  · have := decodeMulti_high s
    simp only [hb, ↓reduceIte]
    omega

/-- The UTF-8 encoding of a non-ASCII code point (or of U+FFFD) has only bytes of `0x80` or above. -/
private theorem runeString_high (v : Int) (hv : ¬ (0 ≤ v ∧ v < 0x80)) :
    ∀ b ∈ go.runeString v, 0x80 ≤ uint.Z b := by
  unfold go.runeString
  have hc : 0x7f < (if 0 ≤ v ∧ v.toNat.isValidChar then Char.ofNat v.toNat else '�').val.toNat := by
    split
    · rename_i h
      rw [Char.ofNat, dite_eq_left h.2]
      change 0x7f < v.toNat
      omega
    · decide
  generalize (if 0 ≤ v ∧ v.toNat.isValidChar then Char.ofNat v.toNat else '�') = c at hc ⊢
  unfold String.utf8EncodeChar
  simp only [show ¬ c.val.toNat ≤ 0x7f by omega, ↓reduceIte]
  have hb : ∀ n : Nat, 128 ≤ n → n < 256 → 128 ≤ uint.Z (BitVec.ofNat 8 (UInt8.ofNat n).toNat) := by
    intro n h1 h2
    rw [UInt8.toNat_ofNat']
    word
  repeat' split
  all_goals simp only [List.map_cons, List.map_nil, List.forall_mem_cons]
  all_goals repeat' (first | exact hb _ (by omega) (by omega) | (intro x hx; simp at hx) | constructor)

/-- A byte of `0x80` or above is percent-encoded. -/
private theorem pctByte_high (b : w8) (h : 0x80 ≤ uint.Z b) :
    grpcHdr.pctByte b = W8 37 :: _root_.Perennial.fmt.bytesHex true [b] := by
  unfold grpcHdr.pctByte
  rw [if_neg]
  intro hok
  have := hok.1; rw [grpcHdr.printable_iff] at this; omega

section ite
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] [go.PreSemantics]

private theorem ite_ft {A : Type _} (x y : A) :
    (if decide ((#false : val) = #true) = true then x else y) = y := by
  rw [if_neg]; intro h; exact false_neq_true (of_decide_eq_true h)

end ite

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

/-- `fmt.Fprintf(&sb, "%%%02X", b)`: `sb` gains `%` and the two upper-case hexadecimal digits of
`b` (`SprintfOut.pct_02X_uint8`), the builder being the writer (`strings.Builder.writeSpec`). -/
private theorem wp_Fprintf_pct
    (wp_Fprintf : _root_.Perennial.fmt.Fprintf.spec (GF := GF) (hG := hG))
    (wp_Write : _root_.Perennial.strings.Builder.Write.spec (GF := GF) (hG := hG))
    (l : Loc) (s : GoString) (x : w8) (sl : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦* [interface.mkOk go.uint8 #x] ∗ strings.ownBuilder l s }}
      (App (App (App (Val (@! _root_.Perennial.fmt.Fprintf))
        (Val #(interface.mkOk (go.GoType.PointerType strings.Builder.ty) #l))) (Val #go!"%%%02X"))
        (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        strings.ownBuilder l (s ++ W8 37 :: _root_.Perennial.fmt.bytesHex true [x]) }} := by
  iintro %Φ ⟨#Hfmt, Hsl, Hb⟩ HΦ
  wp_apply (wp_Fprintf _ go!"%%%02X" sl [interface.mkOk go.uint8 #x] (DFrac.own 1)
    (strings.ownBuilder l s)
    (fun s' n err => iprop(⌜n = W64 (s'.length : Int) ∧ err = interface.nil⌝ ∗
      strings.ownBuilder l (s ++ s')))) $$ [Hsl Hb] as %n %err ⟨Hsl, %s', %Hout, -, Hb⟩
  · iframe Hsl Hb
    isplitl []
    · iapply _root_.Perennial.fmt.argsOk_of_argsWf
        (_root_.Perennial.fmt.ArgsWf.cons_int _ (uint.Z x) []
          (_root_.Perennial.fmt.IntArgValue.uint8 x) _root_.Perennial.fmt.ArgsWf.nil)
    iexists ⟨go.GoType.PointerType strings.Builder.ty, #l⟩
    isplitr
    · ipureintro; rfl
    iapply strings.Builder.writeSpec wp_Write
  have hs' := _root_.Perennial.fmt.SprintfOut.pct_02X_uint8 x s' Hout
  subst hs'
  iapply HΦ $$ Hb

theorem grpc.encodeGrpcMessageUnchecked.wp_proof
    (wp_DecodeRuneInString : _root_.Perennial.unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG))
    (wp_Fprintf : _root_.Perennial.fmt.Fprintf.spec (GF := GF) (hG := hG))
    (wp_Write : _root_.Perennial.strings.Builder.Write.spec (GF := GF) (hG := hG))
    (wp_WriteByte : _root_.Perennial.strings.Builder.WriteByte.spec (GF := GF) (hG := hG))
    (wp_String : _root_.Perennial.strings.Builder.String.spec (GF := GF) (hG := hG)) :
    grpc.encodeGrpcMessageUnchecked.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as #Hpkg
  ihave #Hu : isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8 $$ []
  · iPkgInit
  ihave #Hf : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  ihave Hsb := strings.ownBuilder_zero sb_ptr $$ sb
  ihave HI : (∃ (cur acc : GoString), "msg" ∷ msg_ptr ↦ cur ∗
      "Hsb" ∷ strings.ownBuilder sb_ptr acc ∗
      "%Hc" ∷ ⌜acc ++ (grpcHdr.utf8Fix cur).flatMap grpcHdr.pctByte = grpcHdr.grpcMsgEnc m⌝ :
      IProp GF) $$ [msg Hsb]
  · iexists m, []
    iframe
    ipureintro; rfl
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  by_cases hne : cur = []
  · subst hne
    have hlt : ¬ sint.Z (W64 0) < sint.Z (W64 (([] : GoString).length : Int)) := by simp
    simp only [hlt, _root_.decide_false]
    rw [ite_ft]
    simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply (wp_String sb_ptr acc) $$ [$Hsb] as Hsb
    have he : acc = grpcHdr.grpcMsgEnc m := by
      rw [← Hc]; simp [grpcHdr.utf8Fix, grpcHdr.utf8FixN]
    rw [he]
    iapply HΦ; ipureintro; trivial
  · have hlt : sint.Z (W64 0) < sint.Z (W64 (cur.length : Int)) := by
      have : 0 < cur.length := List.length_pos_iff.mpr hne
      word
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply (wp_DecodeRuneInString cur) as %r %size %Hd
    obtain ⟨hr, hsz⟩ := Hd.2.2 hne
    have hw := go.decodeRune_snd cur 0 (List.length_pos_iff.mpr hne)
    wp_apply (wp_string_to_bytes (go.runeString (sint.Z r))) as %rs ⟨Hrs, -⟩
    ihave %Hrs_len := ownSlice_len _ _ _ $$ Hrs
    ihave HJ : (∃ (j : w64) (bv : w8), "i" ∷ i_ptr ↦ j ∗ "b" ∷ b_ptr ↦ bv ∗
        "Hsb" ∷ strings.ownBuilder sb_ptr
          (acc ++ ((go.runeString (sint.Z r)).take (sint.nat j)).flatMap grpcHdr.pctByte) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z rs.len⌝ : IProp GF) $$ [i b Hsb]
    · iexists W64 0, _
      simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.flatMap_nil,
        List.append_nil]
      iframe
      ipureintro; word
    have hwide : 1 < sint.Z size → ∀ b ∈ go.runeString (sint.Z r),
        grpcHdr.pctByte b = W8 37 :: _root_.Perennial.fmt.bytesHex true [b] := by
      intro h b hb
      apply pctByte_high
      refine runeString_high _ ?_ b hb
      have h2 : 1 < sint.nat size := by show 1 < (sint.Z size).toNat; omega
      rw [hr]; apply decodeRune_wide; rw [← hsz]; exact h2
    wp_for HJ
    wp_if_destruct
    · have Hif' : sint.Z j < sint.Z rs.len := Hif
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hj.1, Hif'⟩)]
      obtain ⟨x, Hx⟩ : ∃ x, (go.runeString (sint.Z r))[(sint.Z j).toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by simp only [sint.nat, sint.Z] at Hrs_len Hj Hif' ⊢; omega)⟩
      wp_apply wp_load_slice_index _ _ _ _ x Hj.1 $$ [Hrs] with Hrs
      · iframe; ipureintro; exact Hx
      have hxm : x ∈ go.runeString (sint.Z r) := List.mem_of_getElem? Hx
      have hsum : sint.Z (j + W64 1) = sint.Z j + 1 := by word
      have hn : sint.nat (j + W64 1) = sint.nat j + 1 := by
        show (sint.Z (j + W64 1)).toNat = (sint.Z j).toNat + 1
        rw [hsum]; omega
      have htake : ((go.runeString (sint.Z r)).take (sint.nat (j + W64 1))).flatMap grpcHdr.pctByte =
          ((go.runeString (sint.Z r)).take (sint.nat j)).flatMap grpcHdr.pctByte ++
            grpcHdr.pctByte x := by
        rw [hn, List.take_add_one]
        have hx' : (go.runeString (sint.Z r))[sint.nat j]? = some x := Hx
        rw [hx']; simp
      have hJ' : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z rs.len := by
        rw [hsum]; omega
      wp_if_destruct
      · wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.uint8 #x]
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hl, -⟩
        wp_apply (wp_Fprintf_pct wp_Fprintf wp_Write sb_ptr _ x _) $$ [Hl Hsb] as %n1 %e1 Hsb
        · iframe
        wp_for_post
        iframe
        iexists (j + W64 1), x
        rw [htake, hwide (by assumption) x hxm, List.append_assoc]
        iframe
        ipureintro; exact hJ'
      · wp_if_destruct
        · wp_if_destruct
          · wp_if_destruct
            · have hpx : grpcHdr.pctByte (W8 37) = W8 37 :: _root_.Perennial.fmt.bytesHex true [W8 37] := by
                unfold grpcHdr.pctByte grpcHdr.msgByteOk grpcHdr.printable
                rw [if_neg]; intro ⟨⟨h1, h2⟩, h3⟩; exact h3 rfl
              wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.uint8 #(W8 37)]
              isplitr
              · ipureintro; rfl
              iintro %lsl ⟨Hl, -⟩
              wp_apply (wp_Fprintf_pct wp_Fprintf wp_Write sb_ptr _ (W8 37) _) $$ [Hl Hsb] as %n1 %e1 Hsb
              · iframe
              wp_for_post
              iframe
              iexists (j + W64 1), W8 37
              rw [htake, hpx, List.append_assoc]
              iframe
              ipureintro; exact hJ'
            · have hpx : grpcHdr.pctByte x = [x] := by
                unfold grpcHdr.pctByte grpcHdr.msgByteOk grpcHdr.printable
                rw [if_pos]; refine ⟨⟨by word, by word⟩, by assumption⟩
              wp_apply (wp_WriteByte sb_ptr _ x) $$ [$Hsb] as Hsb
              wp_for_post
              iframe
              iexists (j + W64 1), x
              rw [htake, hpx, List.append_assoc]
              iframe
              ipureintro; exact hJ'
          · have hpx : grpcHdr.pctByte x = W8 37 :: _root_.Perennial.fmt.bytesHex true [x] := by
              unfold grpcHdr.pctByte grpcHdr.msgByteOk grpcHdr.printable
              rw [if_neg]; intro ⟨⟨h1, h2⟩, h3⟩; word
            wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.uint8 #x]
            isplitr
            · ipureintro; rfl
            iintro %lsl ⟨Hl, -⟩
            wp_apply (wp_Fprintf_pct wp_Fprintf wp_Write sb_ptr _ x _) $$ [Hl Hsb] as %n1 %e1 Hsb
            · iframe
            wp_for_post
            iframe
            iexists (j + W64 1), x
            rw [htake, hpx, List.append_assoc]
            iframe
            ipureintro; exact hJ'
        · have hpx : grpcHdr.pctByte x = W8 37 :: _root_.Perennial.fmt.bytesHex true [x] := by
            unfold grpcHdr.pctByte grpcHdr.msgByteOk grpcHdr.printable
            rw [if_neg]; intro ⟨⟨h1, h2⟩, h3⟩; word
          wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.uint8 #x]
          isplitr
          · ipureintro; rfl
          iintro %lsl ⟨Hl, -⟩
          wp_apply (wp_Fprintf_pct wp_Fprintf wp_Write sb_ptr _ x _) $$ [Hl Hsb] as %n1 %e1 Hsb
          · iframe
          wp_for_post
          iframe
          iexists (j + W64 1), x
          rw [htake, hpx, List.append_assoc]
          iframe
          ipureintro; exact hJ'
    · have hje : sint.nat j = (go.runeString (sint.Z r)).length := by
        have : sint.Z j = sint.Z rs.len := by omega
        show (sint.Z j).toNat = _
        rw [Hrs_len.1, this]
      rw [hje, List.take_length]
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl2
      try wp_auto
      have hsize : 1 ≤ sint.Z size ∧ sint.Z size ≤ cur.length := by
        rcases Hd.1 with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hne
        · exact h
      have hLen : sint.Z (W64 (cur.length : Int)) = cur.length := by word
      have hLn : sint.nat (W64 (cur.length : Int)) = cur.length := by
        show (sint.Z (W64 (cur.length : Int))).toNat = _
        rw [hLen]; simp
      rw [if_pos ⟨by omega, by omega, by omega⟩]
      have hdrop : List.take (sint.nat (W64 (cur.length : Int)) - sint.nat size)
          (List.drop (sint.nat size) cur) = cur.drop (go.decodeRune cur 0).2 := by
        rw [hsz]; apply List.take_of_length_le; simp only [List.length_drop]; omega
      rw [hdrop]
      have hcons := utf8Fix_cons cur hne
      rw [← hr] at hcons
      generalize cur.drop (go.decodeRune cur 0).2 = rest at hcons ⊢
      wp_auto
      wp_for_post
      iframe
      iexists rest, acc ++ (go.runeString (sint.Z r)).flatMap grpcHdr.pctByte
      iframe
      ipureintro
      rw [← Hc, hcons, List.flatMap_append, List.append_assoc]

end proof

end EtcdGrove
end Perennial
