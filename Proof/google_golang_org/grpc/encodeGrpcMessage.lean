/-
The proof of `Spec/google_golang_org/grpc/encodeGrpcMessage.lean` over the translated model
(`model_http_util.go`), and `encodeGrpcMessageUnchecked`'s spec: a loop over the bytes of `msg`
until one is not kept (`msgByteOk`), and then the slow path; a `msg` all of whose bytes are kept is
its own encoding (`grpcMsgEnc_ok`).
-/
module

public import Spec.google_golang_org.grpc.encodeGrpcMessage
public import Spec.google_golang_org.grpc.encodeGrpcMessageUnchecked

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- `string(r)` of the rune of an ASCII byte `c` is `c`. -/
private theorem runeString_ascii (c : w8) (h : uint.Z c < 128) :
    go.runeString (sint.Z (W32 (uint.Z c))) = [c] := by
  have hv : sint.Z (W32 (uint.Z c)) = uint.Z c := by word
  rw [hv]
  unfold go.runeString
  have hn : (uint.Z c).toNat = c.toNat := by word
  have h1 : 0 ≤ uint.Z c ∧ (uint.Z c).toNat.isValidChar := by
    refine ⟨by word, ?_⟩
    rw [hn]; left; have : c.toNat < 128 := by word
    omega
  rw [if_pos h1, hn]
  have hc : c.toNat < 128 := by word
  have hval : (Char.ofNat c.toNat).val.toNat = c.toNat := by
    rw [Char.ofNat, dif_pos (Or.inl (by omega))]
    simp [Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [hval, if_pos (by omega)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, _root_.and_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  omega

/-- The runes of a string of ASCII bytes are its bytes. -/
private theorem utf8FixN_ascii (n : Nat) (s : GoString) (hn : s.length ≤ n)
    (h : ∀ c ∈ s, uint.Z c < 128) : grpcHdr.utf8FixN n s = s := by
  induction n generalizing s with
  | zero => cases s with
    | nil => rfl
    | cons _ _ => simp at hn
  | succ n ih =>
    cases s with
    | nil => simp [grpcHdr.utf8FixN]
    | cons c rest =>
      have hc := h c (List.mem_cons_self ..)
      have hd : go.decodeRune (c :: rest) 0 = (W32 (uint.Z c), 1) := by
        unfold go.decodeRune
        simp only [List.drop_zero, List.getD_cons_zero]
        rw [if_pos hc]
      simp only [grpcHdr.utf8FixN, reduceCtorEq, ↓reduceIte, hd, runeString_ascii c hc,
        List.drop_one, List.tail_cons, List.cons_append, List.nil_append]
      rw [ih rest (by simp at hn; omega) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]

/-- A `msg` all of whose bytes are kept is its own encoding. -/
theorem grpcMsgEnc_ok (msg : GoString) (h : ∀ c ∈ msg, grpcHdr.msgByteOk c) :
    grpcHdr.grpcMsgEnc msg = msg := by
  unfold grpcHdr.grpcMsgEnc grpcHdr.utf8Fix
  rw [utf8FixN_ascii _ _ (Nat.le_refl _) (fun c hc => by
    have := (h c hc).1; rw [grpcHdr.printable_iff] at this; omega)]
  have : ∀ s : GoString, (∀ c ∈ s, grpcHdr.msgByteOk c) → s.flatMap grpcHdr.pctByte = s := by
    intro s hs
    induction s with
    | nil => rfl
    | cons c rest ih =>
      rw [List.flatMap_cons, ih (fun c' hc' => hs c' (List.mem_cons_of_mem _ hc'))]
      unfold grpcHdr.pctByte
      rw [if_pos (hs c (List.mem_cons_self ..))]; rfl
  exact this msg h

private theorem msgByteOk_iff (c : w8) :
    grpcHdr.msgByteOk c ↔ (W8 32 ≤ c ∧ c ≤ W8 126 ∧ ¬ c = W8 37) := by
  unfold grpcHdr.msgByteOk grpcHdr.printable
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.encodeGrpcMessage.wp_proof
    (wp_encodeGrpcMessageUnchecked : grpc.encodeGrpcMessageUnchecked.spec (GF := GF) (hG := hG)) :
    grpc.encodeGrpcMessage.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as #Hpkg
  wp_auto
  wp_if_destruct
  · have he : grpcHdr.grpcMsgEnc ([] : GoString) = [] := by
      simp [grpcHdr.grpcMsgEnc, grpcHdr.utf8Fix, grpcHdr.utf8FixN]
    rw [he]
    iapply HΦ
    ipureintro; trivial
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  try wp_auto
  ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ m.length ∧
        ∀ c ∈ m.take (sint.nat i), grpcHdr.msgByteOk c⌝ : IProp GF) $$ [i]
  · iexists W64 0
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; simp
  wp_for HI
  by_cases hlt : sint.Z i < sint.Z (W64 (m.length : Int))
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    have hi : sint.nat i < m.length := by word
    have hsum : sint.Z (i + W64 1) = sint.Z i + 1 := by word
    have hn : sint.nat (i + W64 1) = sint.nat i + 1 := by
      show (sint.Z (i + W64 1)).toNat = (sint.Z i).toNat + 1
      rw [hsum]; omega
    obtain ⟨x, hx⟩ : ∃ x, m[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hi.1), hx]
    wp_auto
    wp_if_destruct
    · wp_if_destruct
      · wp_if_destruct
        · wp_apply (wp_encodeGrpcMessageUnchecked m)
          wp_for_post
          iapply HΦ; ipureintro; trivial
        · have hok : grpcHdr.msgByteOk x :=
            (msgByteOk_iff x).2 ⟨by word, by word, by assumption⟩
          wp_for_post
          iframe
          iexists (i + W64 1)
          iframe
          ipureintro
          refine ⟨by rw [hsum]; omega, by omega, ?_⟩
          rw [hn, List.take_add_one, hx]
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact Hi.2.2 c hc
          · simp at hc; rw [hc]; exact hok
      · wp_apply (wp_encodeGrpcMessageUnchecked m)
        wp_for_post
        iapply HΦ; ipureintro; trivial
    · wp_apply (wp_encodeGrpcMessageUnchecked m)
      wp_for_post
      iapply HΦ; ipureintro; trivial
  · simp only [hlt, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hi : sint.nat i = m.length := by word
    have hall := Hi.2.2
    rw [hi, List.take_length] at hall
    rw [grpcMsgEnc_ok m hall]
    iapply HΦ
    ipureintro; trivial

end proof

end EtcdGrove
end Perennial
