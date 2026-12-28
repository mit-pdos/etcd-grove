/-
Proof of `Spec/github_com/Masterminds/semver/v3/StrictNewVersion.lean` over the real code (2026-12-22; until then
the trust-boundary axiom `semver.StrictNewVersion.implOk`), over the specs of `strings.SplitN`, `strings.Contains`
and `strconv.ParseUint` (Perennial's), `containsOnly`, `validateMetadata` and `validatePrerelease`.
-/
module

public import Spec.github_com.Masterminds.semver.v3.StrictNewVersion
public import Spec.github_com.Masterminds.semver.v3.containsOnly
public import Spec.github_com.Masterminds.semver.v3.validateMetadata
public import Spec.github_com.Masterminds.semver.v3.validatePrerelease
public import Perennial.Spec.strings.SplitN
public import Perennial.Spec.strings.Contains
public import Perennial.Spec.strconv.ParseUint
public import Proof.github_com.Masterminds.semver.v3.StrictLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

/-- `strconv.ParseUint(p, 10, 64)` of digits: `numP p` and no error, or an error where `numP p` is `none`. -/
private theorem semver.wp_parsePart
    (wp_ParseUint : _root_.Perennial.strconv.ParseUint.spec (GF := GF) (hG := hG))
    (p : GoString) (hp : p.all semver.isNumB = true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv }}
      (App (App (App (Val (@! _root_.Perennial.strconv.ParseUint)) (Val #p)) (Val #(W64 10))) (Val #(W64 64)))
    {{ (v : w64) (err : GoInterface), RET (PairV #v #err);
        ⌜(semver.numP p = some v ∧ err = GoInterface.nil) ∨
          (semver.numP p = none ∧ err ≠ GoInterface.nil)⌝ }} := by
  iintro %Φ #Hsc HΦ
  wp_apply (wp_ParseUint p (W64 10) (W64 64) (by word) (by word) (by word) (by word)) as %v %n Ho
  iapply HΦ
  have hnum := semver.parseUint_num hp
  cases hpo : internal.strconv.parseUint p 10 64
  · icases Ho with %h
    rw [hpo] at hnum
    ipureintro
    rcases hnum with ⟨n, hn, hv⟩ | ⟨hno, -⟩
    · cases hn; left; exact ⟨by rw [hv, h.1], h.2⟩
    · exact absurd rfl (hno _)
  all_goals
    icases Ho with ⟨-, Ho⟩
    iunfold _root_.Perennial.strconv.numErrorOf at Ho
    icases Ho with ⟨%l, %e, %he, -, -⟩
    rw [hpo] at hnum
    ipureintro
    rcases hnum with ⟨n, hn, -⟩ | ⟨-, hv⟩
    · cases hn
    · right; exact ⟨hv, by rw [he]; intro h; cases h⟩

theorem semver.StrictNewVersion.wp_proof
    (wp_SplitN : _root_.Perennial.strings.SplitN.spec (GF := GF) (hG := hG))
    (wp_Contains : _root_.Perennial.strings.Contains.spec (GF := GF) (hG := hG))
    (wp_ParseUint : _root_.Perennial.strconv.ParseUint.spec (GF := GF) (hG := hG))
    (wp_containsOnly : semver.containsOnly.spec (GF := GF) (hG := hG))
    (wp_validateMetadata : semver.validateMetadata.spec (GF := GF) (hG := hG))
    (wp_validatePrerelease : semver.validatePrerelease.spec (GF := GF) (hG := hG)) :
    semver.StrictNewVersion.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as -
  iapply wp_fupd
  ihave #Hss : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Hf : github_com.Masterminds.semver.v3.semverInit (GF := GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hf with ⟨⟨%eS, #HeS⟩, ⟨%eE, #HeE⟩, ⟨%eC, #HeC⟩, ⟨%eZ, #HeZ⟩, -, -, ⟨%eL, #HeL⟩⟩
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hslen
  wp_if_destruct
  · -- the empty string
    have h0 : s = [] := List.eq_nil_of_length_eq_zero (by revert Hif; word)
    subst h0
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨semver.parseStrict_nil, rfl, by simp⟩
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
  wp_if_destruct
  · -- longer than `MaxVersionLen`
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨semver.parseStrict_long (by revert Hif; word), rfl, by simp⟩
  have hlen : s.length ≤ 256 := by revert Hif; word
  wp_apply (wp_SplitN s go!"." (W64 3) (fun _ _ => by omega)) as %sl ⟨Hsl, -, -⟩
  rw [show sint.Z (W64 3) = 3 from rfl]
  ihave %Hln := ownSlice_len $$ Hsl
  rcases semver.splitN_three (W8 46) s with ⟨A, B, C, hA, hB, hs, hsp⟩ | ⟨hlt, hno⟩
  rotate_left
  · -- fewer than three parts
    have hne : sl.len ≠ W64 3 := by
      intro h; rw [h] at Hln
      have : sint.nat (W64 3) = 3 := rfl
      have h1 : (strings.splitN s go!"." 3).length < 3 := hlt
      omega
    rw [decide_eq_false hne]
    wp_auto
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨semver.parseStrict_two hno, rfl, by simp⟩
  rw [show strings.splitN s go!"." 3 = [A, B, C] from hsp] at Hln
  rw [show strings.splitN s go!"." 3 = [A, B, C] from hsp]
  have h3 : sl.len = W64 3 := by
    have := Hln.1; simp only [List.length_cons, List.length_nil] at this; word
  rw [decide_eq_true h3]
  wp_auto
  have hcut := semver.parseStrict_cut hA hB (hs ▸ hlen)
  rw [← hs] at hcut
  have h2 : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) < sint.Z sl.len := by rw [h3]; decide
  rw [ite_eq_left h2]
  wp_apply (wp_load_slice_index sl (sint.Z (W64 2)) [A, B, C] (DFrac.own 1) C h2.1) $$ [Hsl] as Hsl
  · iframe; ipureintro; rfl
  have hCl : C.length ≤ 256 := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_cons] at this; omega
  have hDl := semver.upTo_length_le (W8 43) C
  -- the build metadata
  wp_join (Q := fun v => iprop(
      ("Hsl" ∷ sl ↦* [A, B, semver.upTo (W8 43) C] ∗
        "Hsv" ∷ «$r0_ptr» ↦ (⟨W64 0, W64 0, W64 0, [], semver.metaOf C, s⟩ : github_com.Masterminds.semver.v3.Version) ∗
        "sv" ∷ sv_ptr ↦ «$r0_ptr» ∗ "parts" ∷ parts_ptr ↦ sl ∗
        "Hr0" ∷ «$res0_ptr» ↦ (null : Loc) ∗ "Hr1" ∷ «$res1_ptr» ↦ GoInterface.nil ∗
        "%Hm" ∷ ⌜v = executeVal ∧ (W8 43 ∈ C → semver.identsOk (semver.metaOf C) = true)⌝) ∨
      (∃ e : GoInterface, "Hr0" ∷ «$res0_ptr» ↦ (null : Loc) ∗ "Hr1" ∷ «$res1_ptr» ↦ e ∗
        "%Hret" ∷ ⌜v = returnVal #() ∧ e ≠ GoInterface.nil ∧ ¬ semver.cutOk A B C⌝))) at next
    with [-HΦ] as H
  · wp_apply (wp_Contains C go!"+")
    by_cases hp : W8 43 ∈ C
    · rw [decide_eq_true (show go!"+" <:+: C from semver.singleton_infix.2 hp)]
      wp_auto
      try rw [ite_eq_left h2]
      wp_apply (wp_load_slice_index sl (sint.Z (W64 2)) [A, B, C] (DFrac.own 1) (C) h2.1) $$ [Hsl] as Hsl
      · iframe; ipureintro; rfl
      wp_apply (wp_SplitN (C) go!"+" (W64 2) (fun _ _ => by omega)) as %sx ⟨Hsx, -, -⟩
      rw [show sint.Z (W64 2) = 2 from rfl, show strings.splitN (C) go!"+" 2 = _ from semver.splitN_two hp]
      ihave %Hxn := ownSlice_len $$ Hsx
      simp only [List.length_cons, List.length_nil] at Hxn
      try rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sx.len by word)]
      wp_apply (wp_load_slice_index sx (sint.Z (W64 1)) _ (DFrac.own 1) (semver.after (W8 43) C) (by decide)) $$ [Hsx] as Hsx
      · iframe; ipureintro; rfl
      try wp_auto
      try rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sx.len by word)]
      wp_apply (wp_load_slice_index sx (sint.Z (W64 0)) _ (DFrac.own 1) _ (by decide)) $$ [Hsx] as Hsx
      · iframe; ipureintro; rfl
      try rw [ite_eq_left h2]
      wp_apply (wp_store_slice_index sl (sint.Z (W64 2)) [A, B, C] _) $$ [Hsl] as Hsl
      · iframe; ipureintro
        show 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) < (3 : Int)
        decide
      try wp_auto
      wp_apply wp_validateMetadata as %err %Herr
      cases err with
      | nil =>
        try wp_auto
        ileft
        rw [show semver.metaOf C = semver.after (W8 43) C from ite_eq_left hp]
        iframe
        ipureintro
        exact ⟨rfl, fun _ => Herr.1 rfl⟩
      | ok e =>
        try wp_auto
        iright
        iexists _
        iframe
        ipureintro
        exact ⟨rfl, by (intro h; cases h), fun hc => by cases Herr.2 (by have := hc.1 hp; rwa [show semver.metaOf C = semver.after (W8 43) C from ite_eq_left hp] at this)⟩
    · rw [decide_eq_false (show ¬ go!"+" <:+: C from fun h => hp (semver.singleton_infix.1 h))]
      wp_auto
      ileft
      rw [show semver.metaOf C = [] from ite_eq_right hp, show semver.upTo (W8 43) C = C from semver.upTo_noSep hp]
      iframe
      ipureintro
      exact ⟨rfl, fun h => absurd h hp⟩
  icases H with (H | H)
  rotate_left
  · icases H with ⟨%e, Hr0, Hr1, %hv, %he, %hnc⟩
    subst hv
    wp_auto
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨hcut.2 hnc, rfl, he⟩
  icases H with ⟨Hsl, Hsv, sv, parts, Hr0, Hr1, %hv, %hmeta⟩
  subst hv
  wp_auto
  rw [ite_eq_left h2]
  wp_apply (wp_load_slice_index sl (sint.Z (W64 2)) [A, B, semver.upTo (W8 43) C] (DFrac.own 1) _ h2.1) $$ [Hsl] as Hsl
  · iframe; ipureintro; rfl
  -- the prerelease
  wp_join (Q := fun v => iprop(
      ("Hsl" ∷ sl ↦* [A, B, semver.patchOf C] ∗
        "Hsv" ∷ «$r0_ptr» ↦ (⟨W64 0, W64 0, W64 0, semver.preOf C, semver.metaOf C, s⟩ : github_com.Masterminds.semver.v3.Version) ∗
        "sv" ∷ sv_ptr ↦ «$r0_ptr» ∗ "parts" ∷ parts_ptr ↦ sl ∗
        "Hr0" ∷ «$res0_ptr» ↦ (null : Loc) ∗ "Hr1" ∷ «$res1_ptr» ↦ GoInterface.nil ∗
        "%Hm" ∷ ⌜v = executeVal ∧ (W8 45 ∈ semver.upTo (W8 43) C →
          semver.identsOk (semver.preOf C) = true ∧ semver.preZerosOk (semver.preOf C) = true)⌝) ∨
      (∃ e : GoInterface, "Hr0" ∷ «$res0_ptr» ↦ (null : Loc) ∗ "Hr1" ∷ «$res1_ptr» ↦ e ∗
        "%Hret" ∷ ⌜v = returnVal #() ∧ e ≠ GoInterface.nil ∧ ¬ semver.cutOk A B C⌝))) at next
    with [-HΦ] as H
  · wp_apply (wp_Contains (semver.upTo (W8 43) C) go!"-")
    by_cases hp : W8 45 ∈ semver.upTo (W8 43) C
    · rw [decide_eq_true (show go!"-" <:+: semver.upTo (W8 43) C from semver.singleton_infix.2 hp)]
      wp_auto
      try rw [ite_eq_left h2]
      wp_apply (wp_load_slice_index sl (sint.Z (W64 2)) [A, B, semver.upTo (W8 43) C] (DFrac.own 1) (semver.upTo (W8 43) C) h2.1) $$ [Hsl] as Hsl
      · iframe; ipureintro; rfl
      wp_apply (wp_SplitN (semver.upTo (W8 43) C) go!"-" (W64 2) (fun _ _ => by omega)) as %sx ⟨Hsx, -, -⟩
      rw [show sint.Z (W64 2) = 2 from rfl, show strings.splitN (semver.upTo (W8 43) C) go!"-" 2 = _ from semver.splitN_two hp]
      ihave %Hxn := ownSlice_len $$ Hsx
      simp only [List.length_cons, List.length_nil] at Hxn
      try rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sx.len by word)]
      wp_apply (wp_load_slice_index sx (sint.Z (W64 1)) _ (DFrac.own 1) (semver.after (W8 45) (semver.upTo (W8 43) C)) (by decide)) $$ [Hsx] as Hsx
      · iframe; ipureintro; rfl
      try wp_auto
      try rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sx.len by word)]
      wp_apply (wp_load_slice_index sx (sint.Z (W64 0)) _ (DFrac.own 1) _ (by decide)) $$ [Hsx] as Hsx
      · iframe; ipureintro; rfl
      try rw [ite_eq_left h2]
      wp_apply (wp_store_slice_index sl (sint.Z (W64 2)) [A, B, semver.upTo (W8 43) C] _) $$ [Hsl] as Hsl
      · iframe; ipureintro
        show 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) < (3 : Int)
        decide
      try wp_auto
      wp_apply wp_validatePrerelease as %err %Herr
      cases err with
      | nil =>
        try wp_auto
        ileft
        rw [show semver.preOf C = semver.after (W8 45) (semver.upTo (W8 43) C) from ite_eq_left hp]
        iframe
        ipureintro
        exact ⟨rfl, fun _ => Herr.1 rfl⟩
      | ok e =>
        try wp_auto
        iright
        iexists _
        iframe
        ipureintro
        exact ⟨rfl, by (intro h; cases h), fun hc => by cases Herr.2 (by have := hc.2.1 hp; rwa [show semver.preOf C = semver.after (W8 45) (semver.upTo (W8 43) C) from ite_eq_left hp] at this)⟩
    · rw [decide_eq_false (show ¬ go!"-" <:+: semver.upTo (W8 43) C from fun h => hp (semver.singleton_infix.1 h))]
      wp_auto
      ileft
      rw [show semver.preOf C = [] from ite_eq_right hp,
        show semver.patchOf C = semver.upTo (W8 43) C from semver.upTo_noSep hp]
      iframe
      ipureintro
      exact ⟨rfl, fun h => absurd h hp⟩
  icases H with (H | H)
  rotate_left
  · icases H with ⟨%e, Hr0, Hr1, %hv, %he, %hnc⟩
    subst hv
    wp_auto
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨hcut.2 hnc, rfl, he⟩
  icases H with ⟨Hsl, Hsv, sv, parts, Hr0, Hr1, %hv, %hpre⟩
  subst hv
  wp_auto
  -- the three number segments
  ihave HI : (∃ (i : w64) (p : GoString),
      "i" ∷ i_ptr ↦ i ∗ "p" ∷ p_ptr ↦ p ∗ "Hsl" ∷ sl ↦* [A, B, semver.patchOf C] ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len ∧
        ∀ g ∈ [A, B, semver.patchOf C].take (sint.nat i), g.all semver.isNumB = true ∧ ¬ semver.zeroLed g⌝ :
      IProp GF) $$ [i p Hsl]
  · iexists (W64 0), _
    iframe
    ipureintro; exact ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  have Hlen : [A, B, semver.patchOf C].length = sint.nat sl.len := Hln.1
  have hcutL : semver.cutOk A B C → ∀ g ∈ [A, B, semver.patchOf C], g.all semver.isNumB = true ∧ ¬ semver.zeroLed g :=
    fun hc => hc.2.2.1
  generalize hL : [A, B, semver.patchOf C] = L at Hlen hcutL ⊢
  wp_for HI
  obtain ⟨Hi0, Hil, Hok⟩ := Hi
  wp_if_destruct
  · replace Hif : sint.Z i < sint.Z sl.len := by simpa using Hif
    list_elem L (sint.nat i) as g
    have hgm : g ∈ L := List.mem_of_getElem? Hg_lookup
    rw [ite_eq_left ⟨Hi0, Hif⟩]
    wp_apply wp_load_slice_index sl (sint.Z i) L (DFrac.own 1) g Hi0 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hg_lookup
    have Hz1 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z sl.len := by word
    have Hn1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    have hstep : (g.all semver.isNumB = true ∧ ¬ semver.zeroLed g) → ∀ g' ∈ L.take (sint.nat (i + W64 1)),
        g'.all semver.isNumB = true ∧ ¬ semver.zeroLed g' := by
      intro hg g' hg'
      rw [Hn1, List.take_add_one, Hg_lookup] at hg'
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hg'
      rcases hg' with hg' | rfl
      · exact Hok _ hg'
      · exact hg
    rw [show (github_com.Masterminds.semver.v3.num : val) = #semver.numChars from rfl]
    wp_apply (wp_containsOnly g semver.numChars semver.numChars_ascii (by decide))
    simp only [semver.all_numChars]
    by_cases Hnum : g.all semver.isNumB = true
    rotate_left
    · rw [decide_eq_false Hnum]
      wp_auto
      wp_for_post
      imodintro
      iapply HΦ
      iright; ipureintro; exact ⟨hcut.2 (fun hc => Hnum (hcutL hc g hgm).1), rfl, by simp⟩
    rw [decide_eq_true Hnum]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hgl
    by_cases h1 : 1 < g.length
    · rw [decide_eq_true (show sint.Z (W64 1) < sint.Z (W64 g.length) by word)]
      wp_auto
      obtain ⟨c, hc⟩ : ∃ c, g[0]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hz : semver.zeroLed g ↔ c = W8 48 := by
        unfold semver.zeroLed
        rw [List.head?_eq_getElem?, hc, Option.some.injEq]
        exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
      simp only [hc]
      wp_auto
      by_cases hc0 : c = W8 48
      · rw [decide_eq_true hc0]
        wp_auto
        wp_for_post
        imodintro
        iapply HΦ
        iright; ipureintro; exact ⟨hcut.2 (fun hc => (hcutL hc g hgm).2 (hz.2 hc0)), rfl, by simp⟩
      · rw [decide_eq_false hc0]
        wp_auto
        wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro
        exact ⟨Hz1.1, Hz1.2, hstep ⟨Hnum, fun h => hc0 (hz.1 h)⟩⟩
    · rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z (W64 g.length) by word)]
      wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      exact ⟨Hz1.1, Hz1.2, hstep ⟨Hnum, fun h => h1 h.1⟩⟩
  replace Hif : ¬ sint.Z i < sint.Z sl.len := by simpa using Hif
  have hge : L.length ≤ sint.nat i := by rw [Hlen]; word
  rw [List.take_of_length_le hge] at Hok
  clear hcutL
  subst hL
  try wp_auto
  -- segment 0
  try rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [h3]; decide)]
  wp_apply (wp_load_slice_index sl (sint.Z (W64 0)) [A, B, semver.patchOf C] (DFrac.own 1) A (by decide)) $$ [Hsl] as Hsl
  · iframe; ipureintro; rfl
  wp_apply (semver.wp_parsePart wp_ParseUint A (Hok _ (by simp)).1) as %v0 %e0 %H0
  rcases H0 with ⟨hAn, rfl⟩ | ⟨hAn, hne⟩
  rotate_left
  · cases e0 with
    | nil => exact absurd rfl hne
    | ok e =>
    try wp_auto
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨hcut.2 (fun hc => by have := hc.2.2.2.1; rw [hAn] at this; cases this), rfl, by simp⟩
  try wp_auto
  -- segment 1
  try rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sl.len by rw [h3]; decide)]
  wp_apply (wp_load_slice_index sl (sint.Z (W64 1)) [A, B, semver.patchOf C] (DFrac.own 1) B (by decide)) $$ [Hsl] as Hsl
  · iframe; ipureintro; rfl
  wp_apply (semver.wp_parsePart wp_ParseUint B (Hok _ (by simp)).1) as %v1 %e1 %H1
  rcases H1 with ⟨hBn, rfl⟩ | ⟨hBn, hne⟩
  rotate_left
  · cases e1 with
    | nil => exact absurd rfl hne
    | ok e =>
    try wp_auto
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨hcut.2 (fun hc => by have := hc.2.2.2.2.1; rw [hBn] at this; cases this), rfl, by simp⟩
  try wp_auto
  -- segment 2
  try rw [ite_eq_left (show 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) < sint.Z sl.len by rw [h3]; decide)]
  wp_apply (wp_load_slice_index sl (sint.Z (W64 2)) [A, B, semver.patchOf C] (DFrac.own 1) (semver.patchOf C) (by decide)) $$ [Hsl] as Hsl
  · iframe; ipureintro; rfl
  wp_apply (semver.wp_parsePart wp_ParseUint (semver.patchOf C) (Hok _ (by simp)).1) as %v2 %e2 %H2
  rcases H2 with ⟨hPn, rfl⟩ | ⟨hPn, hne⟩
  rotate_left
  · cases e2 with
    | nil => exact absurd rfl hne
    | ok e =>
    try wp_auto
    imodintro
    iapply HΦ
    iright; ipureintro; exact ⟨hcut.2 (fun hc => by have := hc.2.2.2.2.2; rw [hPn] at this; cases this), rfl, by simp⟩
  try wp_auto
  have hc : semver.cutOk A B C :=
    ⟨hmeta, hpre, Hok, by rw [hAn]; rfl, by rw [hBn]; rfl, by rw [hPn]; rfl⟩
  have hx := hcut.1 hc
  rw [hAn, hBn, hPn] at hx
  icases typedPointsto_not_null_dup _ _ _ $$ Hsv with ⟨Hsv, %Hnn⟩
  ipersist Hsv
  imodintro
  iapply HΦ
  ileft
  isplitr
  · ipureintro; exact ⟨Hnn, rfl⟩
  iexists _
  iframe Hsv
  ipureintro
  exact hx

end proof

end EtcdGrove
end Perennial
