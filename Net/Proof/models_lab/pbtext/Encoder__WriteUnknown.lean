/-
The proof of `Net/Spec/models_lab/pbtext/Encoder__WriteUnknown.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.Encoder__WriteUnknown
public import Net.Spec.models_lab.pbcodec.ConsumeTag
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeFixed32
public import Net.Spec.models_lab.pbcodec.ConsumeFixed64
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Perennial.Spec.strconv.FormatInt
public import Perennial.Spec.strconv.FormatUint
public import Net.Spec.models_lab.pbtext.sliceFrom
public import Net.Spec.models_lab.pbtext.length
public import Net.Spec.models_lab.pbtext.groupBody
public import Net.Spec.models_lab.pbtext.Encoder__WriteName
public import Net.Spec.models_lab.pbtext.Encoder__WriteUint
public import Net.Spec.models_lab.pbtext.Encoder__WriteLiteral
public import Net.Spec.models_lab.pbtext.Encoder__WriteString
public import Net.Spec.models_lab.pbtext.Encoder__StartMessage
public import Net.Spec.models_lab.pbtext.Encoder__EndMessage
public import Net.Proof.models_lab.pbtext.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbtext

set_option hygiene false in
/-- Steps through the comparisons of the wire type, a literal. -/
local macro "wu_if" : tactic => `(tactic| (
  repeat first
    | wp_auto
    | rw [decide_eq_false (by decide)]
    | rw [decide_eq_true (by decide)]))

set_option hygiene false in
/-- A value read, `k` its length: the slice after it, and the next field. -/
local macro "wu_tail" : tactic => `(tactic| (
  wp_apply wp_length
  try simp only [↓reduceIte]
  try wp_auto
  have hkv : uint.nat k = v.length := by first | omega | word
  wp_apply (wp_sliceFrom _ k dq (v ++ rest') (by word) (by simp only [List.length_append]; word)) $$ [Hc]
    as %cur2 ⟨Hc, Hk2⟩
  · iframe
  rw [show sint.nat k = v.length by word, List.drop_left]
  try wp_auto
  wp_for_post
  iframe
  iexists cur2, rest', _
  iframe
  isplitl
  · iintro H
    iapply Hk
    iapply Hk1
    iapply Hk2 $$ H
  · ipureintro
    refine ⟨hwf', by omega, ?_⟩
    try simp only [List.length_append, List.length_cons, List.length_nil] at hvl2 ⊢
    omega))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

set_option goose.wp.extras true

theorem Encoder.WriteUnknown.wp_proof
    (wp_ConsumeTag : models_lab.pbcodec.ConsumeTag.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeFixed32 : models_lab.pbcodec.ConsumeFixed32.spec (GF := GF) (hG := hG))
    (wp_ConsumeFixed64 : models_lab.pbcodec.ConsumeFixed64.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_FormatInt : _root_.Perennial.strconv.FormatInt.spec (GF := GF) (hG := hG))
    (wp_FormatUint : _root_.Perennial.strconv.FormatUint.spec (GF := GF) (hG := hG))
    (wp_sliceFrom : sliceFrom.spec (GF := GF) (hG := hG))
    (wp_length : length.spec (GF := GF) (hG := hG))
    (wp_groupBody : groupBody.spec (GF := GF) (hG := hG))
    (wp_WriteName : Encoder.WriteName.spec (GF := GF) (hG := hG))
    (wp_WriteUint : Encoder.WriteUint.spec (GF := GF) (hG := hG))
    (wp_WriteLiteral : Encoder.WriteLiteral.spec (GF := GF) (hG := hG))
    (wp_WriteString : Encoder.WriteString.spec (GF := GF) (hG := hG))
    (wp_StartMessage : Encoder.StartMessage.spec (GF := GF) (hG := hG))
    (wp_EndMessage : Encoder.EndMessage.spec (GF := GF) (hG := hG)) :
    Encoder.WriteUnknown.spec (GF := GF) (hG := hG) := by
  intro e N b dq bs hbs
  obtain ⟨n, hn⟩ : ∃ n, bs.length = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing N b dq bs with
  | ind n ih =>
  wp_start as ⟨He, Hb⟩
  wp_auto
  ihave HI : (∃ (cur : GoSlice) (rest : List w8) (m : Nat), "b" ∷ b_ptr ↦ cur ∗ "He" ∷ ownEncoderN e m ∗
      "Hc" ∷ cur ↦*{dq} rest ∗ "Hk" ∷ (cur ↦*{dq} rest -∗ b ↦*{dq} bs) ∗
      "%Hr" ∷ ⌜EtcdGrove.WFields 10001 rest ∧ rest.length ≤ bs.length ∧
        m + 64 * rest.length ≤ N + 64 * bs.length⌝ : IProp GF) $$ [b He Hb]
  · iexists b, bs, N
    iframe
    isplitr
    · iintro H; iexact H
    · ipureintro; exact ⟨hbs, Nat.le_refl _, Nat.le_refl _⟩
  wp_for HI
  obtain ⟨hwf, hle, hm⟩ := Hr
  ihave %Hlen := ownSlice_len _ _ _ $$ Hc
  by_cases hne : rest = []
  · subst hne
    simp only [List.length_nil] at Hlen
    rw [decide_eq_false (by word)]
    try wp_auto
    try simp only [false_neq_true, _root_.decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    iapply HΦ
    isplitl [He]
    · iapply (ownEncoderN_mono e (by simp only [List.length_nil] at hm; omega)) $$ He
    iapply Hk $$ Hc
  · have hpos : 0 < rest.length := List.length_pos_iff.2 hne
    rw [decide_eq_true (by word)]
    try simp only [false_neq_true, _root_.decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    obtain ⟨num, wt, tag, v, rest', rfl, htl, hrt, hv, hwf'⟩ := EtcdGrove.TextWire.wfields_step hwf hne
    simp only [List.length_append] at Hlen hle hm
    have hvl2 : True := trivial
    wp_apply wp_ConsumeTag $$ [$Hc] as %num1 %typ1 %tn %tok ⟨Hc, %Ht⟩
    rw [hrt] at Ht
    obtain ⟨rfl, hnum, htyp, htn⟩ := Ht
    simp only [List.length_append] at htn
    try wp_auto
    wp_apply wp_length
    try simp only [↓reduceIte]
    try wp_auto
    wp_apply (wp_sliceFrom _ tn dq (tag ++ (v ++ rest')) (by word) (by simp only [List.length_append]; word)) $$ [$Hc]
      as %cur1 ⟨Hc, Hk1⟩
    rw [show sint.nat tn = tag.length by word, List.drop_left]
    try wp_auto
    wp_apply (wp_FormatInt _ _ (by decide) (by decide))
    try wp_auto
    wp_apply wp_WriteName $$ [$He] as He
    try wp_auto
    have hnl := fmtInt10_length_le num1
    subst hnum
    have hty : typ1 = W64 (wt : Int) := by rw [← htyp]; simp [W64, uint.nat]
    subst hty
    clear htyp
    rcases EtcdGrove.TextWire.wval_read (rest := rest') hv with ⟨rfl, x, hrd⟩ | ⟨rfl, hvl, x, hrd⟩ | ⟨rfl, body, hrd, hvl2⟩ |
      ⟨rfl, hrd, body, etag, rfl, hbody, hetag⟩ | ⟨rfl, hvl, x, hrd⟩
    · -- a varint
      wu_if
      wp_apply wp_ConsumeVarint $$ [$Hc] as %x1 %k %ok ⟨Hc, %Hx⟩
      rw [hrd] at Hx
      obtain ⟨rfl, -, hk⟩ := Hx
      simp only [List.length_append] at hk
      try wp_auto
      wp_apply wp_WriteUint $$ [$He] as He
      try wp_auto
      wu_tail
    · -- a fixed64
      wu_if
      wp_apply wp_ConsumeFixed64 $$ [$Hc] as %x1 %k %ok ⟨Hc, %Hx⟩
      rw [hrd] at Hx
      obtain ⟨rfl, -, hk⟩ := Hx
      try wp_auto
      wp_apply (wp_FormatUint _ _ (by decide) (by decide))
      try wp_auto
      generalize hu : _root_.Perennial.internal.strconv.fmtUint _ (W64 16) = u
      have hul : u.length ≤ 16 := hu ▸ fmtUint16_length_le _
      wp_apply wp_WriteLiteral $$ [$He] as He
      try wp_auto
      wu_tail
    · -- bytes
      wu_if
      wp_apply wp_ConsumeBytes $$ [$Hc] as %sl %k %ok Hx
      rw [hrd]
      icases Hx with ⟨%Hx, Hsl, Hkb⟩
      obtain ⟨rfl, hk⟩ := Hx
      simp only [List.length_append] at hk
      try wp_auto
      wp_apply wp_bytes_to_string $$ Hsl as Hsl
      ihave Hc := Hkb $$ Hsl
      try wp_auto
      wp_apply wp_WriteString $$ [$He] as He
      try wp_auto
      wu_tail
    · -- a group
      wu_if
      wp_apply wp_StartMessage $$ [$He] as He
      try wp_auto
      wp_apply wp_SkipField $$ [$Hc] as %k %ok ⟨Hc, %Hx⟩
      rw [show uint.nat (W64 ((3 : Nat) : Int)) = 3 from rfl, hrd] at Hx
      obtain ⟨rfl, hk⟩ := Hx
      try wp_auto
      have hk : uint.nat k = (body ++ etag).length := by
        rw [hk]; simp only [List.length_append]; omega
      have hksz : sint.nat k = (body ++ etag).length := by simp only [List.length_append] at hk Hlen ⊢; word
      ihave %Hl1 := ownSlice_len _ _ _ $$ Hc
      ihave %Hw1 := ownSlice_wf _ _ _ $$ Hc
      have hin : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z cur1.len := by
        simp only [List.length_append] at hk Hl1; exact ⟨by word, by word⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true
        (⟨by decide, hin.1, by omega⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z cur1.cap))]
      wp_auto
      icases (ownSlice_split_all k cur1 dq (body ++ etag ++ rest') hin).1 $$ Hc with ⟨Hg, Hc2⟩
      rw [hksz, List.take_left, List.drop_left]
      wp_apply (wp_groupBody _ _ dq body etag hetag) $$ [$Hg] as %g ⟨Hg, Hgk⟩
      try wp_auto
      have hlt : body.length < n := by
        simp only [List.length_append] at hle; omega
      wp_apply (ih body.length hlt _ g dq body hbody rfl) $$ [$He $Hg] as ⟨He, Hg⟩
      ihave Hg := Hgk $$ Hg
      ihave Hc : cur1 ↦*{dq} (body ++ etag ++ rest') $$ [Hg Hc2]
      · iapply (ownSlice_split_all k cur1 dq (body ++ etag ++ rest') hin).2
        rw [hksz, List.take_left, List.drop_left]
        iframe
      try wp_auto
      wp_apply wp_EndMessage $$ [$He] as He
      try wp_auto
      have hvl0 : body.length ≤ (body ++ etag).length := by simp
      generalize hvd : body ++ etag = v at *
      wu_tail
    · -- a fixed32
      wu_if
      wp_apply wp_ConsumeFixed32 $$ [$Hc] as %x1 %k %ok ⟨Hc, %Hx⟩
      rw [hrd] at Hx
      obtain ⟨rfl, -, hk⟩ := Hx
      try wp_auto
      wp_apply (wp_FormatUint _ _ (by decide) (by decide))
      try wp_auto
      generalize hu : _root_.Perennial.internal.strconv.fmtUint _ (W64 16) = u
      have hul : u.length ≤ 16 := hu ▸ fmtUint16_length_le _
      wp_apply wp_WriteLiteral $$ [$He] as He
      try wp_auto
      wu_tail

end proof

end models_lab.pbtext
end Perennial
