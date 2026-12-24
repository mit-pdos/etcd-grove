/-
yaml.v2's `init` (`resolve.go:22`; real start-up, 2026-12-24): it fills `resolveTable` (a `[]byte` of length 256,
indexed by the characters of constant strings, all below 256) and `resolveMap` (the words `true`, `null`, `.inf`, ...
to their values). Its spec takes the two variables with the slice and the map their initializers made and says that it
returns: nothing translated reads them, so their contents are not described. Used by the package's generated
initializer (etc/gen-init.py's `initfn_apply`).
-/
module

public import Proof.go_yaml_in.yaml.v2.Base
public import Perennial.Proof.math.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : _root_.Perennial.go_yaml_in.yaml.v2.Assumptions]

/-- The runes of the two constant strings are below 256. -/
theorem yaml.digits_lt : ∀ e ∈ go.runes go!"0123456789", 0 ≤ sint.Z e.2 ∧ sint.Z e.2 < 256 := by
  decide +kernel

theorem yaml.words_lt : ∀ e ∈ go.runes go!"yYnNtTfFoO~", 0 ≤ sint.Z e.2 ∧ sint.Z e.2 < 256 := by
  decide +kernel

/-- `resolveTable`'s slice, its contents forgotten. -/
def yaml.tableOwned (srt : GoSlice) : IProp GF :=
  iprop(∃ vs : List w8, ⌜vs.length = 256⌝ ∗ srt ↦* vs)

theorem yaml.wp_store_table (srt : GoSlice) (i : Int) (v : w8) (h : 0 ≤ i ∧ i < 256) :
    {{ yaml.tableOwned (GF := GF) srt }}
      (App (Val (GoInstruction (GoStore go.byte))) (Val (PairV #(sliceIndexRef w8 i srt) #v)))
    {{ RET #(); yaml.tableOwned (GF := GF) srt }} := by
  unfold yaml.tableOwned
  iintro %Φ ⟨%vs, %hl, Hs⟩ HΦ
  wp_apply (wp_store_slice_index (t := go.byte) srt i vs v) $$ [$Hs] as Hs
  · ipureintro; rw [hl]; exact h
  iapply HΦ
  iexists _; iframe Hs; ipureintro; rw [List.length_set]; exact hl

/-- A list of words, never written. -/
def yaml.words (sl : GoSlice) : IProp GF := iprop(∃ ws : List GoString, sl ↦*□ ws)

instance (sl : GoSlice) : Persistent (yaml.words (GF := GF) sl) := by
  unfold yaml.words; infer_instance

theorem yaml.wp_words {kvs : List keyed_element} (l : List GoString) (Φ : val → IProp GF) :
    WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType (go.arrayLiteralSize kvs) go.string))))
          (Val (LiteralValueV kvs)))
      {{ v, ⌜v = #(array.mk (go.arrayLiteralSize kvs) l)⌝ ∗
        (∀ sl : GoSlice, yaml.words (GF := GF) sl -∗ Φ #sl) }} ⊢
    WP (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string)))) (Val (LiteralValueV kvs)))
      {{ Φ }} := by
  iintro H
  iapply wp_fupd
  iapply (wp_slice_literal (V := GoString) (t := go.string) l kvs _)
  iapply wp_wand $$ H
  iintro %v ⟨%hv, HΦ⟩
  isplitr
  · ipureintro; exact hv
  iintro %p ⟨S, -⟩
  ipersist S
  imodintro
  iapply HΦ
  unfold yaml.words
  iexists _; iexact S

/-- A range loop over a slice the loop only reads (`RunClusterBase.lean`'s `wp_slice_for_range_ro`, with an
invariant that does not follow the position). -/
theorem yaml.wp_for_range {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x)) {{ bv, ⌜bv = executeVal⌝ ∗ P }}) -∗
    (P -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ : IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP)
    iintro %bv ⟨%hbv, HP⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    iapply HΦ $$ HP

attribute [-instance] pure_wp_slice_for_range in
theorem yaml.wp_init_resolve (srt : GoSlice) (mrm : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math ∗
        globalAddr _root_.Perennial.go_yaml_in.yaml.v2.resolveTable ↦ srt ∗
        srt ↦* List.replicate 256 (W8 0) ∗
        globalAddr _root_.Perennial.go_yaml_in.yaml.v2.resolveMap ↦ mrm ∗
        mrm ↦$ (∅ : GMap GoString _root_.Perennial.go_yaml_in.yaml.v2.resolveMapItem) }}
      (App (Val (@! _root_.Perennial.go_yaml_in.yaml.v2.init.«0»)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hrt, Hs, Hrm, Hm⟩
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  rw [List.length_replicate] at Hlen
  have hZ : sint.Z srt.len = 256 := by
    have h1 : 256 = (sint.Z srt.len).toNat := Hlen.1; have h2 := Hlen.2; omega
  have hb : ∀ i : Int, 0 ≤ i ∧ i < 256 → 0 ≤ i ∧ i < sint.Z srt.len := by
    intro i h; rw [hZ]; exact h
  ihave Hs : yaml.tableOwned (GF := GF) srt $$ [Hs]
  · unfold yaml.tableOwned; iexists _; iframe Hs; ipureintro; rw [List.length_replicate]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hb (sint.Z (W64 43)) (by constructor <;> word)))]
  wp_apply (yaml.wp_store_table srt _ _ (by constructor <;> word)) $$ Hs as Hs
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hb (sint.Z (W64 45)) (by constructor <;> word)))]
  wp_apply (yaml.wp_store_table srt _ _ (by constructor <;> word)) $$ Hs as Hs
  wp_apply (wp_string_for_range _ _ (fun _ => iprop((∃ cv : w32, c_ptr ↦ cv) ∗ t_ptr ↦ srt ∗
      yaml.tableOwned (GF := GF) srt))) $$ [c t Hs]
  · iframe
  · imodintro
    iintro %j %k %r %hk ⟨⟨%cv, Hc⟩, Ht, Hs⟩
    have hr := yaml.digits_lt (k, r) (List.mem_of_getElem? hk)
    simp only at hr
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hb (sint.Z (W64 (sint.Z r))) (by constructor <;> word)))]
    wp_apply (yaml.wp_store_table srt _ _ (by constructor <;> word)) $$ Hs as Hs
    iapply forRangePostcondition_do
    iframe Ht Hs
    iexists _; iexact Hc
  iintro ⟨-, Ht, Hs⟩
  wp_auto
  wp_apply (wp_string_for_range _ _ (fun _ => iprop((∃ cv : w32, c_ptr ↦ cv) ∗ t_ptr ↦ srt ∗
      yaml.tableOwned (GF := GF) srt))) $$ [c Ht Hs]
  · iframe
  · imodintro
    iintro %j %k %r %hk ⟨⟨%cv, Hc⟩, Ht, Hs⟩
    have hr := yaml.words_lt (k, r) (List.mem_of_getElem? hk)
    simp only at hr
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hb (sint.Z (W64 (sint.Z r))) (by constructor <;> word)))]
    wp_apply (yaml.wp_store_table srt _ _ (by constructor <;> word)) $$ Hs as Hs
    iapply forRangePostcondition_do
    iframe Ht Hs
    iexists _; iexact Hc
  iintro ⟨-, Ht, Hs⟩
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hb (sint.Z (W64 46)) (by constructor <;> word)))]
  wp_apply (yaml.wp_store_table srt _ _ (by constructor <;> word)) $$ Hs as Hs
  -- the words of each value
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w0 #S0
  wp_auto
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w1 #S1
  wp_auto
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w2 #S2
  wp_auto
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w3 #S3
  wp_auto
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w4 #S4
  wp_auto
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w5 #S5
  wp_auto
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w6 #S6
  wp_auto
  wp_apply math.wp_NaN
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w7 #S7
  wp_auto
  wp_apply math.wp_Inf as %f8 -
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w8 #S8
  wp_auto
  wp_apply math.wp_Inf as %f9 -
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w9 #S9
  wp_auto
  wp_apply math.wp_Inf as %f10 -
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w10 #S10
  wp_auto
  wp_apply (yaml.wp_words _); isplitr; (· ipureintro; rfl); iintro %w11 #S11
  wp_auto
  wp_apply (wp_slice_literal (V := _root_.Perennial.go_yaml_in.yaml.v2.«struct#edaee21e») (l := _)); isplitr
  · ipureintro; rfl
  iintro %pl ⟨Hl, -⟩
  wp_auto
  wp_apply (yaml.wp_for_range (V := _root_.Perennial.go_yaml_in.yaml.v2.«struct#edaee21e») _ _ _ _ _
    (iprop((∃ it, item_ptr ↦ it) ∗ m_ptr ↦ mrm ∗ (∃ mm, mrm ↦$ mm)))) $$ [$Hl] [item m Hm]
  · iframe
  · imodintro
    iintro %i %x %hx ⟨⟨%it, item⟩, m, ⟨%mm, Hm⟩⟩
    ihave #Hw : yaml.words (GF := GF) x.l' $$ []
    · have hm := List.mem_of_getElem? hx
      simp at hm
      simp only [show sint.nat 1#64 = 1 from rfl, show sint.nat 2#64 = 2 from rfl, show sint.nat 3#64 = 3 from rfl, show sint.nat 4#64 = 4 from rfl,
        show sint.nat 5#64 = 5 from rfl, show sint.nat 6#64 = 6 from rfl, show sint.nat 7#64 = 7 from rfl, show sint.nat 8#64 = 8 from rfl,
        show sint.nat 9#64 = 9 from rfl, show sint.nat 10#64 = 10 from rfl, show sint.nat 11#64 = 11 from rfl, List.set_cons_zero, List.set_cons_succ,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> iframe #
    unfold yaml.words
    icases Hw with ⟨%ws, #Hw⟩
    wp_auto
    wp_apply (yaml.wp_for_range (V := GoString) _ _ _ _ _
      (iprop((∃ sv, s_ptr ↦ sv) ∗ item_ptr ↦ x ∗ m_ptr ↦ mrm ∗ (∃ mm, mrm ↦$ mm)))) $$ [$Hw] [s item m Hm]
    · iframe
    · imodintro
      iintro %j %w %hw ⟨⟨%sv, s⟩, item, m, ⟨%mm, Hm⟩⟩
      wp_auto
      wp_apply wp_mapInsert $$ Hm as Hm
      iframe
      ipureintro; rfl
    iintro ⟨-, item, m, Hm⟩
    iframe
    ipureintro; rfl
  iintro -
  wp_auto
  iapply HΦ
  ipureintro; trivial

end proof

end EtcdGrove
end Perennial
