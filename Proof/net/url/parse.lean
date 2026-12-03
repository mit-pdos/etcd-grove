/-
The proof of `parse.spec` (`Spec/net/url/parse.lean`).
-/
module

public import Spec.net.url.parse
public import Spec.net.url.stringContainsCTLByte
public import Spec.net.url.getScheme
public import Spec.net.url.parseAuthority
public import Spec.net.url.URL__setPath
public import Spec.strings.ToLower
public import Proof.net.url.ParseLemmas
public import Perennial.Spec.strings.HasPrefix
public import Perennial.Spec.strings.HasSuffix
public import Perennial.Spec.strings.Count
public import Perennial.Spec.strings.Cut
public import Perennial.Spec.strings.Contains
public import Perennial.Spec.strings.Index
public import Perennial.Spec.errors.New

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

set_option hygiene false in
/-- `url.setPath(rest)` and the return, once the URL is the record `R` with user `UL` (`hW`: the
model's result is `withPath R RST`). -/
local macro "parse_tail" R:term:max UL:term:max RST:term:max : tactic => `(tactic| (
  ihave Hu : «$r0_ptr» ↦ URLRec.val $R $UL $$ [Scheme Opaque User Host Path Fragment RawQuery
    RawPath RawFragment ForceQuery OmitHost]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef, URLRec.val]
    iframe
  wp_apply (wp_setPath «$r0_ptr» _ $RST) $$ [Hu] as %e Hpost
  · iexact Hu
  cases hsp : setRawF $RST mPath with
  | none =>
    try dsimp only
    icases Hpost with ⟨%He, -⟩
    obtain ⟨ei, rfl⟩ : ∃ ei, e = .ok ei := by
      cases e with
      | nil => exact absurd rfl He
      | ok ei => exact ⟨ei, rfl⟩
    try dsimp only
    wp_auto
    iapply HΦ
    rw [hW]
    simp only [withPath, hsp]
    ipureintro
    simp
  | some dr =>
    obtain ⟨d, rp⟩ := dr
    try dsimp only
    icases Hpost with ⟨%He, Hu⟩
    subst He
    try dsimp only
    wp_auto
    iapply HΦ
    rw [hW]
    simp only [withPath, hsp]
    isplitr
    · ipureintro; first | rfl | trivial
    iexists $UL
    simp only [URLRec.val]
    iframe
    try (simp [userAt]; done)
    try (simp only [userAt]; itrivial)))

theorem parse.wp_proof
    (wp_stringContainsCTLByte : stringContainsCTLByte.spec (GF := GF) (hG := hG))
    (wp_getScheme : getScheme.spec (GF := GF) (hG := hG))
    (wp_ToLower : EtcdGrove.strings.ToLower.spec (GF := GF) (hG := hG))
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_HasSuffix : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG))
    (wp_Count : _root_.Perennial.strings.Count.spec (GF := GF) (hG := hG))
    (wp_Cut : _root_.Perennial.strings.Cut.spec (GF := GF) (hG := hG))
    (wp_Contains : _root_.Perennial.strings.Contains.spec (GF := GF) (hG := hG))
    (wp_Index : _root_.Perennial.strings.Index.spec (GF := GF) (hG := hG))
    (wp_New : errors.New.spec (GF := GF) (hG := hG))
    (wp_parseAuthority : parseAuthority.spec (GF := GF) (hG := hG))
    (wp_setPath : URL.setPath.spec (GF := GF) (hG := hG)) :
    parse.spec (GF := GF) (hG := hG) := by
  intro raw hex
  wp_start
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_stringContainsCTLByte as %hlen
  cases hctl : containsCTL raw
  · wp_auto
    -- `rawURL == "" && viaRequest`: false
    wp_bind (if: _ then _ else _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ "viaRequest" ∷ viaRequest_ptr ↦ false)))
      $$ [viaRequest]
    · by_cases hr : raw = []
      · rw [decide_eq_true hr]
        wp_auto
        iframe
        ipureintro; rfl
      · rw [decide_eq_false hr]
        wp_auto
        iframe
        ipureintro; rfl
    iintro %v ⟨%Hv, Hvr⟩
    subst Hv
    iNamed Hvr
    wp_auto
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    by_cases hstar : raw = go!"*"
    · rw [decide_eq_true hstar]
      wp_auto
      iapply HΦ
      subst hstar
      have hF : parseF go!"*" = .ok { path := go!"*" } := by simp [parseF, hctl]
      rw [hF]
      isplitr
      · ipureintro; rfl
      iexists null
      isplitl
      · iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef, URLRec.val]
        iframe
      · simp [userAt]
        itrivial
    rw [decide_eq_false hstar]
    wp_auto
    wp_apply wp_getScheme as %sch %rest0 %e %Hgs
    cases hgs : getSchemeF raw with
    | none =>
      simp only [hgs] at Hgs
      obtain ⟨ei, rfl⟩ : ∃ ei, e = .ok ei := by
        cases e with
        | nil => exact absurd rfl Hgs
        | ok ei => exact ⟨ei, rfl⟩
      try dsimp only
      wp_auto
      iapply HΦ
      have hF : parseF raw = .err := by unfold parseF; simp [hctl, hstar, hgs]
      rw [hF]
      ipureintro
      simp
    | some sp =>
    obtain ⟨sch0, r0⟩ := sp
    simp only [hgs] at Hgs
    obtain ⟨rfl, rfl, rfl⟩ := Hgs
    have hP0 : parseF raw = parseRest (lowerAscii sch) (queryOf rest0) := by
      unfold parseF; simp [hctl, hstar, hgs]
    have hrl := getSchemeF_rest_length raw sch rest0 hgs
    try dsimp only
    wp_auto
    wp_apply wp_ToLower as %lsch %Hr
    have hsch : lsch = lowerAscii sch := toLower_scheme sch lsch (getSchemeF_scheme raw sch rest0 hgs) Hr
    subst hsch
    simp only [show (zero_val URL : URL) = URL.mk [] [] null [] [] [] [] [] [] false false from rfl]
    wp_bind (if: _ then _ else _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (rst rq : GoString) (fq : Bool),
        ⌜queryOf rest0 = (rst, rq, fq)⌝ ∗ "rest" ∷ rest_ptr ↦ rst ∗
        "RawQuery" ∷ «$r0_ptr».[URL, go!"RawQuery"] ↦ rq ∗
        "ForceQuery" ∷ «$r0_ptr».[URL, go!"ForceQuery"] ↦ fq ∗ "url" ∷ url_ptr ↦ «$r0_ptr»)))
        $$ [rest RawQuery ForceQuery url]
    · wp_apply wp_HasSuffix
      have hcb : strings.count rest0 go!"?" < 2 ^ 63 := by
        have : strings.count rest0 go!"?" ≤ rest0.length := count_single_le rest0 _
        omega
      by_cases hs : go!"?" <:+ rest0
      · rw [decide_eq_true hs]
        wp_auto
        wp_apply wp_Count
        by_cases hc1 : strings.count rest0 go!"?" = 1
        · -- `ForceQuery`
          rw [decide_eq_true (show W64 (strings.count rest0 go!"?" : Int) = W64 1 by rw [hc1]; rfl)]
          wp_auto
          wp_apply wp_string_len as %_
          have hne : rest0 ≠ [] := by rintro rfl; simp at hs
          have hpos : 1 ≤ rest0.length := List.length_pos_iff.2 hne
          rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧
              sint.Z (W64 0) ≤ sint.Z (W64 (rest0.length : Int) - W64 1) ∧
              sint.Z (W64 (rest0.length : Int) - W64 1) ≤ (rest0.length : Int) by
              refine ⟨?_, ?_, ?_⟩ <;> word)]
          have hdl : List.take (sint.nat (W64 (rest0.length : Int) - W64 1) - 0)
              (List.drop 0 rest0) = rest0.dropLast := by
            rw [show sint.nat (W64 (rest0.length : Int) - W64 1) = rest0.length - 1 by word,
              List.dropLast_eq_take]
            simp
          rw [hdl]
          wp_auto
          isplitr
          · ipureintro; rfl
          iexists rest0.dropLast, [], true
          iframe
          ipureintro
          unfold queryOf; rw [if_pos ⟨hs, hc1⟩]
        · rw [decide_eq_false (show ¬ W64 (strings.count rest0 go!"?" : Int) = W64 1 by
            intro h; apply hc1; have := congrArg sint.Z h; word)]
          wp_auto
          wp_apply wp_Cut
          isplitr
          · ipureintro; rfl
          iexists _, _, false
          iframe
          ipureintro
          unfold queryOf; rw [if_neg (fun h => hc1 h.2)]
      · rw [decide_eq_false hs]
        wp_auto
        wp_apply wp_Cut
        isplitr
        · ipureintro; rfl
        iexists _, _, false
        iframe
        ipureintro
        unfold queryOf; rw [if_neg (fun h => hs h.1)]
    iintro %v ⟨%Hv, %rst, %rq, %fq, %hQ, Hq⟩
    subst Hv
    iNamed Hq
    have hP : parseF raw = parseRest (lowerAscii sch) (rst, rq, fq) := by rw [hP0, hQ]
    clear hP0
    have hrl2 : rst.length ≤ rest0.length := by
      unfold queryOf at hQ
      split at hQ
      · simp only [Prod.mk.injEq] at hQ; rw [← hQ.1]; simp
      · simp only [Prod.mk.injEq] at hQ; rw [← hQ.1]
        unfold internal.stringslite.cut; dsimp only; split <;> simp [Nat.min_le_right]
    wp_auto
    wp_apply wp_HasPrefix
    by_cases hp1 : go!"/" <+: rst
    · rw [decide_eq_true hp1]
      wp_auto
      wp_bind (if: _ then _ else #false)
      iapply (wp_wand (Φ := fun v => iprop(
          ⌜v = #(decide ((lowerAscii sch ≠ [] ∨ ¬ go!"///" <+: rst) ∧ go!"//" <+: rst))⌝ ∗
          "rest" ∷ rest_ptr ↦ rst ∗ "url" ∷ url_ptr ↦ «$r0_ptr» ∗
          "Scheme" ∷ «$r0_ptr».[URL, go!"Scheme"] ↦ lowerAscii sch ∗
          "viaRequest" ∷ viaRequest_ptr ↦ false))) $$ [rest url Scheme viaRequest]
      · by_cases hsn : lowerAscii sch = []
        · rw [decide_eq_true hsn]
          wp_auto
          wp_apply wp_HasPrefix
          by_cases h3 : go!"///" <+: rst
          · rw [decide_eq_true h3]
            wp_auto
            iframe
            ipureintro
            simp [hsn, h3]
          · rw [decide_eq_false h3]
            wp_auto
            wp_apply wp_HasPrefix
            iframe
            ipureintro
            simp [hsn, h3]
        · rw [decide_eq_false hsn]
          wp_auto
          wp_apply wp_HasPrefix
          iframe
          ipureintro
          simp [hsn]
      iintro %v ⟨%Hv, Hc⟩
      subst Hv
      iNamed Hc
      by_cases hauth : (lowerAscii sch ≠ [] ∨ ¬ go!"///" <+: rst) ∧ go!"//" <+: rst
      · rw [decide_eq_true hauth]
        wp_auto
        wp_apply wp_string_len as %_
        have hl2 : 2 ≤ rst.length := by have := hauth.2.length_le; simpa using this
        rw [ite_eq_left (show 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) ≤ sint.Z (W64 (rst.length : Int)) ∧
            sint.Z (W64 (rst.length : Int)) ≤ (rst.length : Int) by refine ⟨?_, ?_, ?_⟩ <;> word),
          List.take_of_length_le (by simp only [List.length_drop]; word)]
        wp_auto
        wp_apply wp_Index as %_
        have hjb := internal.bytealg.index_bounds (rst.drop 2) go!"/"
        have hjZ : sint.Z (W64 (internal.bytealg.index (rst.drop 2) go!"/")) =
            internal.bytealg.index (rst.drop 2) go!"/" := by
          simp only [List.length_drop, List.length_cons, List.length_nil] at hjb; word
        wp_bind (if: _ then _ else _)
        iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
            "authority" ∷ authority_ptr ↦ (if 0 ≤ internal.bytealg.index (rst.drop 2) go!"/" then
              (rst.drop 2).take (internal.bytealg.index (rst.drop 2) go!"/").toNat else rst.drop 2) ∗
            "rest" ∷ rest_ptr ↦ (if 0 ≤ internal.bytealg.index (rst.drop 2) go!"/" then
              (rst.drop 2).drop (internal.bytealg.index (rst.drop 2) go!"/").toNat else [])))) $$
          [authority rest i]
        · rw [hjZ, show sint.Z (W64 0) = 0 from rfl]
          by_cases hj : 0 ≤ internal.bytealg.index (rst.drop 2) go!"/"
          · rw [decide_eq_true hj]
            wp_auto
            have hjn : sint.nat (W64 (internal.bytealg.index (rst.drop 2) go!"/")) =
                (internal.bytealg.index (rst.drop 2) go!"/").toNat := by
              simp only [List.length_drop, List.length_cons, List.length_nil] at hjb; word
            have hjl := hjb.2 hj
            simp only [List.length_drop, List.length_cons, List.length_nil] at hjl
            rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧
                sint.Z (W64 0) ≤ sint.Z (W64 (internal.bytealg.index (rst.drop 2) go!"/")) ∧
                sint.Z (W64 (internal.bytealg.index (rst.drop 2) go!"/")) ≤ ((rst.drop 2).length : Int) by
                simp only [List.length_drop]; refine ⟨?_, ?_, ?_⟩ <;> word)]
            wp_auto
            wp_apply wp_string_len as %_
            rw [ite_eq_left (show 0 ≤ sint.Z (W64 (internal.bytealg.index (rst.drop 2) go!"/")) ∧
                sint.Z (W64 (internal.bytealg.index (rst.drop 2) go!"/")) ≤
                  sint.Z (W64 ((rst.drop 2).length : Int)) ∧
                sint.Z (W64 ((rst.drop 2).length : Int)) ≤ ((rst.drop 2).length : Int) by
                simp only [List.length_drop] at *; refine ⟨?_, ?_, ?_⟩ <;> word)]
            rw [hjn, List.take_of_length_le (l := List.drop (internal.bytealg.index (rst.drop 2) go!"/").toNat (rst.drop 2))
              (by simp only [List.length_drop]; word)]
            simp only [Nat.sub_zero, List.drop_zero]
            wp_auto
            rw [if_pos hj, if_pos hj]
            iframe
            ipureintro; rfl
          · rw [decide_eq_false hj]
            wp_auto
            rw [if_neg hj, if_neg hj]
            iframe
            ipureintro; rfl
        iintro %v ⟨%Hv, Hc⟩
        subst Hv
        iNamed Hc
        have hPA : parseF raw = (parseAuthorityF (lowerAscii sch) (if 0 ≤ internal.bytealg.index (rst.drop 2) go!"/" then (rst.drop 2).take (internal.bytealg.index (rst.drop 2) go!"/").toNat else rst.drop 2)).bind
            (fun uh => withPath { scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, user := uh.1, host := uh.2 } (if 0 ≤ internal.bytealg.index (rst.drop 2) go!"/" then (rst.drop 2).drop (internal.bytealg.index (rst.drop 2) go!"/").toNat else [])) := by
          rw [hP]; unfold parseRest; dsimp only
          rw [if_neg (fun h => h.1 hp1), if_neg (fun h => h.1 hp1), if_pos hauth]
        have hAl : (if 0 ≤ internal.bytealg.index (rst.drop 2) go!"/" then (rst.drop 2).take (internal.bytealg.index (rst.drop 2) go!"/").toNat else rst.drop 2).length < 2 ^ 63 := by
          split <;> simp only [List.length_take, List.length_drop] <;> omega
        generalize (if 0 ≤ internal.bytealg.index (rst.drop 2) go!"/" then (rst.drop 2).take (internal.bytealg.index (rst.drop 2) go!"/").toNat else rst.drop 2) = AA at hPA hAl ⊢
        generalize (if 0 ≤ internal.bytealg.index (rst.drop 2) go!"/" then (rst.drop 2).drop (internal.bytealg.index (rst.drop 2) go!"/").toNat else []) = RR at hPA ⊢
        have hexA : (parseAuthorityF (lowerAscii sch) AA).isExcluded = false := by
          rw [hPA] at hex
          cases h : parseAuthorityF (lowerAscii sch) AA
          · rfl
          · rfl
          · rw [h] at hex; simp [URes.bind, URes.isExcluded] at hex
        wp_auto
        wp_apply (wp_parseAuthority (lowerAscii sch) AA hexA hAl) as %ul %h %e Hpa
        cases hA : parseAuthorityF (lowerAscii sch) AA with
        | excluded => rw [hA] at hexA; exact Bool.noConfusion hexA
        | err =>
          try dsimp only
          icases Hpa with %He
          obtain ⟨ei, rfl⟩ : ∃ ei, e = .ok ei := by
            cases e with
            | nil => exact absurd rfl He
            | ok ei => exact ⟨ei, rfl⟩
          try dsimp only
          wp_auto
          iapply HΦ
          rw [hPA, hA]
          simp only [URes.bind]
          ipureintro
          simp
        | ok uh =>
          try dsimp only
          icases Hpa with ⟨⟨%Hh, %He⟩, Huser⟩
          subst Hh He
          try dsimp only
          wp_auto
          have hW : parseF raw = withPath { scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, user := uh.1, host := uh.2 } RR := by rw [hPA, hA]; rfl
          parse_tail ({ scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, user := uh.1, host := uh.2 } : URLRec) ul RR
      · rw [decide_eq_false hauth]
        wp_auto
        by_cases hsn : lowerAscii sch = []
        · rw [decide_eq_true hsn]
          wp_auto
          have hW : parseF raw = withPath { scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, omitHost := false } rst := by
            rw [hP]; unfold parseRest; dsimp only
            rw [if_neg (fun h => h.1 hp1), if_neg (fun h => h.1 hp1), if_neg hauth]
            simp [hsn, hp1]
          parse_tail ({ scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, omitHost := false } : URLRec) null rst
        · rw [decide_eq_false hsn]
          wp_auto
          wp_apply wp_HasPrefix
          rw [decide_eq_true hp1]
          wp_auto
          have hW : parseF raw = withPath { scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, omitHost := true } rst := by
            rw [hP]; unfold parseRest; dsimp only
            rw [if_neg (fun h => h.1 hp1), if_neg (fun h => h.1 hp1), if_neg hauth]
            simp [hsn, hp1]
          parse_tail ({ scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, omitHost := true } : URLRec) null rst
    · rw [decide_eq_false hp1]
      wp_auto
      by_cases hsn : lowerAscii sch = []
      · rw [decide_eq_true hsn]
        wp_auto
        wp_apply wp_Cut
        wp_apply wp_Contains
        by_cases hcol : go!":" <:+: (internal.stringslite.cut rst go!"/").1
        · rw [decide_eq_true hcol]
          wp_auto
          wp_apply wp_New as %e ⟨%_, _⟩
          iapply HΦ
          have hF : parseF raw = .err := by
            rw [hP]; unfold parseRest; simp [hp1, hsn, hcol]
          rw [hF]
          ipureintro
          simp
        · rw [decide_eq_false hcol]
          wp_auto
          rw [decide_eq_true hsn]
          wp_auto
          have h3 : ¬ go!"///" <+: rst := fun h => hp1 (List.IsPrefix.trans (by decide) h)
          have h2 : ¬ go!"//" <+: rst := fun h => hp1 (List.IsPrefix.trans (by decide) h)
          wp_apply wp_HasPrefix
          rw [decide_eq_false h3]
          wp_auto
          wp_apply wp_HasPrefix
          rw [decide_eq_false h2]
          wp_auto
          rw [decide_eq_true hsn]
          wp_auto
          have hW : parseF raw = withPath { scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, omitHost := false } rst := by
            rw [hP]; unfold parseRest; simp [hp1, hsn, hcol, h2]
          parse_tail ({ scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, omitHost := false } : URLRec) null rst
      · -- opaque
        rw [decide_eq_false hsn]
        wp_auto
        iapply HΦ
        have hF : parseF raw = .ok { scheme := lowerAscii sch, rawQuery := rq, forceQuery := fq, opaque' := rst } := by
          rw [hP]; unfold parseRest; simp [hp1, hsn]
        rw [hF]
        isplitr
        · ipureintro; rfl
        iexists null
        isplitl
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef, URLRec.val]
          iframe
        · simp [userAt]
          itrivial
  · -- a control byte
    have hF : parseF raw = .err := by simp [parseF, hctl]
    wp_auto
    wp_apply wp_New as %e ⟨%_, _⟩
    iapply HΦ
    rw [hF]
    ipureintro
    simp

end proof

end net.url
end Perennial
