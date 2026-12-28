/-
Check inside a private Perennial checkout with the two time methods
and both strict RFC 3339 helpers translated. Their helper contracts are hypotheses.
-/
module

public import Perennial.Proof.time.Base
public import Perennial.Proof.errors.Link

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [time.Assumptions]

/-- parseStrictRFC3339 falls back to Parse on exactly the original bytes.
The strict validation cases are disabled by the unconditional first case
of Go's switch. Neither branch inspects an unsuccessful parse's result. -/
theorem time.parseStrictRFC3339.of_parsers (E : GoInterface → IProp GF)
    (hNil : ⊢ E GoInterface.nil)
    (hFast : ∀ (s : GoSlice) (bs : List w8) (l : Loc),
      {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ s ↦* bs ∗ globalAddr time.Local ↦□ l }}
        (App (App (Val #(functions time.parseRFC3339 [go.GoType.SliceType go.byte])) (Val #s)) (Val #l))
      {{ (t : time.Time) (ok : Bool), RET (PairV #t #ok); s ↦* bs }})
    (hFallback : ∀ (bs : GoString),
      {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
        (App (App (Val (@! time.Parse)) (Val #(go!"2006-01-02T15:04:05Z07:00"))) (Val #bs))
      {{ (t : time.Time) (e : GoInterface), RET (PairV #t #e); E e }}) :
    ∀ (s : GoSlice) (bs : List w8),
      {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ s ↦* bs }}
        (App (Val (@! time.parseStrictRFC3339)) (Val #s))
      {{ (t : time.Time) (e : GoInterface), RET (PairV #t #e); E e }} := by
  intro s bs
  wp_start as Hs
  ihave ⟨-, ⟨%l, #Hl⟩, -⟩ := time.isInit_access $$ Hpkg
  wp_auto
  wp_apply (hFast s bs l) $$ [$Hs $Hl] as %t %ok Hs
  cases ok
  · wp_auto
    wp_apply wp_bytes_to_string $$ Hs as -
    wp_apply (hFallback bs) as %t' %e He
    cases e <;> wp_auto <;> iapply HΦ <;> iexact He
  · wp_auto
    iapply HΦ
    iapply hNil

#print axioms time.parseStrictRFC3339.of_parsers

/-- The caller chooses the error predicate. The worker uses http.errStrOk.
The assignment updates the temporary even if parsing fails. -/
theorem time.Time.UnmarshalText.of_parse (E : GoInterface → IProp GF)
    (hParse : ∀ (s : GoSlice) (bs : List w8),
      {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ s ↦* bs }}
        (App (Val (@! time.parseStrictRFC3339)) (Val #s))
      {{ (t : time.Time) (e : GoInterface), RET (PairV #t #e); E e }}) :
    ∀ (p : Loc) (s : GoSlice) (bs : List w8),
    {{ (isPkgInit (PROP := IProp GF) pkg_id.time ∗ p ↦ Perennial.zero_val time.Time ∗ s ↦* bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType time.Time.ty @!! go!"UnmarshalText")) (Val #s))
    {{ (err : GoInterface) (t : time.Time), RET #err; p ↦ t ∗ E err }} := by
  intro p s bs
  wp_start as ⟨Hp, Hs⟩
  wp_auto
  wp_apply (hParse s bs) $$ [$Hs] as %t %e He
  iapply HΦ
  iframe Hp He

/-- The opening quote is already in the buffer. The shortest RFC 3339
timestamp has twenty bytes, including its zone. That suffices for the
year separator, the last byte and the numeric zone checks. -/
theorem time.Time.appendStrictRFC3339.of_format (plain : w8 → Prop)
    (hFormat : ∀ (t : time.Time) (l : Loc) (b : GoSlice), t.loc' = l →
      {{ (globalAddr time.Local ↦□ l ∗ b ↦* [W8 34] ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
        (App (App (Val (t @!! time.Time.ty @!! go!"appendFormatRFC3339")) (Val #b)) (Val #true))
      {{ (x : GoSlice), RET #x;
          ∃ s : List w8, x ↦* (W8 34 :: s) ∗ ownSliceCap w8 x (DFrac.own 1) ∗
            ⌜20 ≤ s.length ∧ ∀ c ∈ s, plain c⌝ }}) :
    ∀ (t : time.Time) (l : Loc) (b : GoSlice), t.loc' = l →
      {{ (globalAddr time.Local ↦□ l ∗ b ↦* [W8 34] ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
        (App (Val (t @!! time.Time.ty @!! go!"appendStrictRFC3339")) (Val #b))
      {{ (x : GoSlice) (e : GoInterface), RET (PairV #x #e);
          ∃ s : List w8, x ↦* (W8 34 :: s) ∗ ownSliceCap w8 x (DFrac.own 1) ∗
            (⌜e = GoInterface.nil ∧ ∀ c ∈ s, plain c⌝ ∨
              ∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗
                {{ (True : IProp GF) }}
                  (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #()))
                {{ (msg : GoString), RET #msg; True }}) }} := by
  intro t l b ht
  wp_start as ⟨#Hl, Hb, Hc⟩
  ihave %hb := ownSlice_len $$ Hb
  have hn : b.len = W64 1 := by simp at hb; word
  wp_auto
  wp_apply (hFormat t l b ht) $$ [$Hl $Hb $Hc] as %x ⟨%s, Hx, Hcap, %hs⟩
  ihave %hx := ownSlice_len $$ Hx
  obtain ⟨hlen, hp⟩ := hs
  simp only [List.length_cons] at hx
  let bs : List w8 := W8 34 :: s
  have lt : 5 < bs.length := by simp [bs]; omega
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index _ _ _ _ bs[5] (by word) $$ [Hx] as Hx
  · iframe; ipureintro; rw [hn]; exact List.getElem?_eq_getElem lt
  wp_if_destruct

  · wp_apply errors.wp_New as %err ⟨-, #HE⟩
    iapply HΦ
    iexists s
    iframe Hx Hcap
    iright
    iexists err
    isplitr
    · ipureintro; rfl
    iintro !> %Ψ - HΨ
    iapply HE
    inext
    iapply HΨ
    itrivial
  have last : (sint.Z (x.len - W64 1)).toNat < bs.length := by
    simp only [bs, List.length_cons]; word
  rw [ite_eq_left (by word)]
  obtain ⟨z, hz⟩ : ∃ z, bs[(sint.Z (x.len - W64 1)).toNat]? = some z := ⟨_, List.getElem?_eq_getElem last⟩
  wp_apply wp_load_slice_index _ _ _ _ z (by word) $$ [Hx] as Hx
  · iframe; ipureintro; exact hz
  wp_if_destruct
  rotate_left
  · iapply HΦ
    iexists s
    iframe Hx Hcap
    ileft
    ipureintro; exact ⟨rfl, hp⟩
  have prev : (sint.Z (x.len - W64 6)).toNat < bs.length := by
    simp only [bs, List.length_cons]; word
  rw [ite_eq_left (by word)]
  obtain ⟨d, hd⟩ : ∃ d, bs[(sint.Z (x.len - W64 6)).toNat]? = some d := ⟨_, List.getElem?_eq_getElem prev⟩
  wp_apply wp_load_slice_index _ _ _ _ d (by word) $$ [Hx] as Hx
  · iframe; ipureintro; exact hd
  wp_if_destruct
  wp_if_destruct
  · wp_apply errors.wp_New as %err ⟨-, #HE⟩
    iapply HΦ
    iexists s
    iframe Hx Hcap
    iright
    iexists err
    isplitr
    · ipureintro; rfl
    iintro !> %Ψ - HΨ
    iapply HE
    inext
    iapply HΨ
    itrivial
  all_goals
    ihave %hc := ownSliceCap_wf $$ Hcap
    have hk : 0 ≤ sint.Z (x.len - W64 5) ∧ sint.Z (x.len - W64 5) ≤ sint.Z x.len := by word
    rw [ite_eq_left (by word)]
    ihave ⟨Hpre, Hsuf⟩ := (ownSlice_split_all (V := w8) (x.len - W64 5) x _ bs hk).1 $$ Hx
    wp_auto
    let suf := bs.drop (sint.nat (x.len - W64 5))
    have hlen' : suf.length = 5 := by
      simp only [suf, List.length_drop, bs, List.length_cons]
      word
    have ht0 : 0 < suf.length := by omega
    have ht1 : 1 < suf.length := by omega
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index _ _ _ _ suf[0] (by decide) $$ [Hsuf] as Hsuf
    · iframe; ipureintro; exact List.getElem?_eq_getElem ht0
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index _ _ _ _ suf[1] (by decide) $$ [Hsuf] as Hsuf
    · iframe; ipureintro; exact List.getElem?_eq_getElem ht1
    ihave Hx := (ownSlice_split_all (V := w8) (x.len - W64 5) x _ bs hk).2 $$ [$Hpre $Hsuf]
    wp_if_destruct
    · wp_apply errors.wp_New as %err ⟨-, #HE⟩
      iapply HΦ
      iexists s
      iframe Hx Hcap
      iright
      iexists err
      isplitr
      · ipureintro; rfl
      iintro !> %Ψ - HΨ
      iapply HE
      inext
      iapply HΨ
      itrivial
    · iapply HΦ
      iexists s
      iframe Hx Hcap
      ileft
      ipureintro; exact ⟨rfl, hp⟩


#print axioms time.Time.appendStrictRFC3339.of_format

/-- The helper appends into a buffer already holding the opening quote.
Go appends the closing quote on both paths, then discards the slice on
failure and constructs an error with a prefix. -/
theorem time.Time.MarshalJSON.of_append (plain : w8 → Prop)
    (hAppend : ∀ (t : time.Time) (l : Loc) (b : GoSlice), t.loc' = l →
      {{ (globalAddr time.Local ↦□ l ∗ b ↦* [W8 34] ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
        (App (Val (t @!! time.Time.ty @!! go!"appendStrictRFC3339")) (Val #b))
      {{ (x : GoSlice) (e : GoInterface), RET (PairV #x #e);
          ∃ s : List w8, x ↦* (W8 34 :: s) ∗ ownSliceCap w8 x (DFrac.own 1) ∗
            (⌜e = GoInterface.nil ∧ ∀ c ∈ s, plain c⌝ ∨
              ∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗
                {{ (True : IProp GF) }}
                  (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #()))
                {{ (msg : GoString), RET #msg; True }}) }}) :
    ∀ (t : time.Time) (l : Loc), t.loc' = l →
    {{ (globalAddr time.Local ↦□ l : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"MarshalJSON")) (Val #()))
    {{ (x : GoSlice) (err : GoInterface), RET (PairV #x #err);
        (⌜err = interface.nil⌝ ∗ ∃ s : List w8,
          x ↦* (W8 34 :: (s ++ [W8 34])) ∗ ⌜∀ c ∈ s, plain c⌝) ∨
        ⌜err ≠ interface.nil⌝ }} := by
  intro t l ht
  wp_start as #Hl
  wp_auto
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 35 + W64 2) (by decide)) as %b ⟨Hb, Hcap, -⟩
  wp_apply wp_slice_literal (V := w8) [W8 34]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_apply wp_slice_append b _ _ _ _ $$ [$Hb $Hcap $Hlit] as %b1 ⟨Hb, Hcap, -⟩
  simp only [List.replicate_zero, List.nil_append]
  wp_apply (hAppend t l b1 ht) $$ [$Hl $Hb $Hcap] as %x %e ⟨%s, Hx, Hcap, Hres⟩
  wp_apply wp_slice_literal (V := w8) [W8 34]
  isplitr
  · ipureintro; rfl
  iintro %lit2 ⟨Hlit, -⟩
  wp_apply wp_slice_append x _ _ _ _ $$ [$Hx $Hcap $Hlit] as %x2 ⟨Hx, -, -⟩
  icases Hres with (%h | ⟨%ei, %he, #Herr⟩)
  · obtain ⟨rfl, hs⟩ := h
    wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexists s
    isplitl [Hx]
    · simp only [List.cons_append]; iexact Hx
    ipureintro; exact hs
  · subst e
    wp_auto
    wp_apply Herr as %msg -
    wp_apply errors.wp_New as %err -
    iapply HΦ
    iright
    ipureintro; simp

#print axioms time.Time.UnmarshalText.of_parse
#print axioms time.Time.MarshalJSON.of_append
end proof
end Perennial
