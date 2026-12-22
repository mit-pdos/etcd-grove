/-
`String` on what `json.Marshal` writes for a string (`jsonQuote s`): `s` back when it is valid UTF-8
(`String.spec_quote`), from `String`'s spec over any bytes and `QuoteRT.lean`, as `DecPlain.lean`'s
`String.spec_plain` for plain strings.
-/
module

public import Net.Spec.models_lab.jsoncodec.String
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.QuoteRT

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

section quote
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- `String` on `jsonQuote s` at `i`, `s` valid UTF-8. -/
abbrev String.specQuote : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (s rest : List w8)
    (hs : EtcdGrove.utf8Valid s) (hb : bs.drop (uint.nat i) = jsonQuote s ++ rest),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.String)) (Val #b)) (Val #i))
  {{ RET (PairV (PairV #s #(W64 0))
        #(W64 ((uint.nat i + (jsonQuote s).length : Nat) : Int))); b ↦*{dq} bs }}

theorem String.spec_quote (h : String.spec (GF := GF) (hG := hG)) :
    String.specQuote (GF := GF) (hG := hG) := by
  intro b dq bs i s rest hs hb
  have hq : jsonQuote s = W8 34 :: (quoteFrom s 0 ++ [W8 34]) := by unfold jsonQuote; simp
  have hlen : uint.nat i + (jsonQuote s).length ≤ bs.length := by
    have := congrArg List.length hb
    have h2 : 2 ≤ (jsonQuote s).length := by rw [hq]; simp
    rw [List.length_drop, List.length_append] at this; omega
  have h2 : 2 ≤ (jsonQuote s).length := by rw [hq]; simp
  have h0 : bs[uint.nat i]? = some (W8 34) := by
    have := congrArg (fun l => l[0]?) hb; simp only [List.getElem?_drop] at this
    simpa [hq] using this
  have hsk : JsonScan.skipEnd bs (uint.nat i) = uint.nat i := skipEnd_ns' bs _ _ h0 (by decide)
  have hbs : bs = bs.take (uint.nat i) ++ jsonQuote s ++ rest := by
    rw [List.append_assoc, ← hb, List.take_append_drop]
  have ht : (bs.take (uint.nat i)).length = uint.nat i := by rw [List.length_take]; omega
  obtain ⟨h1, h3⟩ := unq_jsonQuote s (bs.take (uint.nat i)) rest
  rw [← hbs, ht] at h1 h3
  have := h b dq bs i (W8 34) (by omega) (by rw [hsk]; exact h0) (fun hne => absurd rfl hne)
  rw [if_pos rfl, hsk, h1, h3, quoteDec_utf8_0 s hs,
    show uint.nat i + (jsonQuote s).length - 1 + 1 = uint.nat i + (jsonQuote s).length by omega] at this
  exact this

end quote

end models_lab.jsoncodec
end Perennial
