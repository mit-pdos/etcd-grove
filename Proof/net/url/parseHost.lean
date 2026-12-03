/-
The proof of `parseHost.spec` (`Spec/net/url/parseHost.lean`).
-/
module

public import Spec.net.url.parseHost
public import Spec.net.url.validOptionalPort
public import Spec.net.url.unescape
public import Perennial.Spec.strings.LastIndex
public import Perennial.Spec.strings.Index
public import Perennial.Spec.errors.New
public import Perennial.Spec.fmt.Errorf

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
/-- `unescape(host, encodeHost)` and the return, once `hP` gives the model's result. -/
local macro "ph_tail" : tactic => `(tactic| (
  wp_apply wp_unescape host mHost (by decide)
  cases hu : unescapeF host mHost with
  | error e =>
    simp only [unescRes, hu]
    cases e <;> (
      simp only [unescErrV, interface.mkOk]
      wp_auto
      iapply HΦ
      ipureintro
      rw [hP, hostTail, hu]
      simp)
  | ok t =>
    simp only [unescRes, hu]
    wp_auto
    iapply HΦ
    ipureintro
    rw [hP, hostTail, hu]
    simp))

set_option hygiene false in
/-- `colonPort := host[j:]`, `validOptionalPort(colonPort)` and the rest, once `hPort` gives the
model's result in terms of the port's validity. -/
local macro "ph_port" j:term : tactic => `(tactic| (
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
  have hjn : sint.nat (W64 $j) = ($j).toNat := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 $j) ∧ sint.Z (W64 $j) ≤ sint.Z (W64 (host.length : Int)) ∧
      sint.Z (W64 (host.length : Int)) ≤ (host.length : Int) by refine ⟨?_, ?_, ?_⟩ <;> word),
    hjn, List.take_of_length_le (by simp only [List.length_drop]; word)]
  wp_auto
  wp_apply wp_validOptionalPort
  cases hv : validOptionalPortF (host.drop ($j).toNat)
  · wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl', -⟩
    wp_apply (wp_Errorf _ _ _ (DFrac.own 1)) $$ [Hsl'] as %ei _
    · iframe
      iapply (_root_.Perennial.fmt.argsOk_of_argsWf
        (_root_.Perennial.fmt.ArgsWf.cons_string _ _ _root_.Perennial.fmt.ArgsWf.nil))
    wp_auto
    iapply HΦ
    ipureintro
    rw [hPort, hv]
    simp
  · have hP : parseHostF scheme host =
        hostTail host := by
      rw [hPort, hv]; rfl
    wp_auto
    ph_tail))

/-- A separator that occurs in `s` occurs last somewhere. -/
private theorem lastIndexFrom_nonneg (s sep : GoString) (k : Nat) (hk : sep <+: s.drop k) :
    ∀ j, k ≤ j → 0 ≤ strings.lastIndexFrom s sep j
  | 0, h => by
    have : k = 0 := by omega
    subst this; simp only [List.drop_zero] at hk; simp [strings.lastIndexFrom, hk]
  | j + 1, h => by
    unfold strings.lastIndexFrom
    split
    · omega
    · rename_i hn
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact absurd hk hn
      · exact lastIndexFrom_nonneg s sep k hk j (by omega)

theorem parseHost.wp_proof
    (wp_LastIndex : _root_.Perennial.strings.LastIndex.spec (GF := GF) (hG := hG))
    (wp_Index : _root_.Perennial.strings.Index.spec (GF := GF) (hG := hG))
    (wp_New : errors.New.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_validOptionalPort : validOptionalPort.spec (GF := GF) (hG := hG))
    (wp_unescape : unescape.spec (GF := GF) (hG := hG)) :
    parseHost.spec (GF := GF) (hG := hG) := by
  intro scheme host hex hlen
  wp_start
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_LastIndex
  have hob := lastIndex_bounds host go!"["
  have hobZ : sint.Z (W64 (strings.lastIndex host go!"[")) = strings.lastIndex host go!"[" := by
    word
  rw [hobZ, show sint.Z (W64 0) = 0 from rfl]
  by_cases h1 : 0 < strings.lastIndex host go!"["
  · -- an `[` after the first byte
    rw [decide_eq_true h1]
    have hF : parseHostF scheme host = .err := by
      unfold parseHostF; simp only [h1, ↓reduceIte]
    wp_apply wp_New as %e ⟨%_, _⟩
    iapply HΦ
    ipureintro
    rw [hF]; simp
  rw [decide_eq_false h1]
  wp_auto
  wp_if_destruct
  · -- an IP literal: excluded
    exfalso
    have h0 : strings.lastIndex host go!"[" = 0 := by rw [← hobZ]; word
    have hF : parseHostF scheme host = .excluded := by
      unfold parseHostF; rw [h0]; simp
    rw [hF] at hex; exact Bool.noConfusion hex
  have hm1 : strings.lastIndex host go!"[" = -1 := by
    have : strings.lastIndex host go!"[" ≠ 0 := by intro h; apply Hif; rw [h]
    omega
  wp_apply wp_Index as %Hil
  have hib := internal.bytealg.index_bounds host go!":"
  have hiZ : sint.Z (W64 (internal.bytealg.index host go!":")) =
      internal.bytealg.index host go!":" := by
    simp only [List.length_cons, List.length_nil] at hib; word
  by_cases hi : internal.bytealg.index host go!":" = -1
  · -- no colon
    have hP : parseHostF scheme host =
        hostTail host := by
      unfold parseHostF; simp [hm1, hi, URes.bind]
    rw [hi]
    wp_auto
    ph_tail
  have hi0 : 0 ≤ internal.bytealg.index host go!":" := by omega
  have hiL : internal.bytealg.index host go!":" < host.length := by
    have := hib.2 hi0; simp only [List.length_cons, List.length_nil] at this; omega
  rw [decide_eq_false (show ¬ W64 (internal.bytealg.index host go!":") = W64 (-1) by
    intro h; apply hi; rw [← hiZ, h]; rfl)]
  wp_auto
  wp_apply wp_LastIndex
  have hlb := lastIndex_bounds host go!":"
  have hlc0 : 0 ≤ strings.lastIndex host go!":" := by
    rcases internal.bytealg.index_cases host go!":" with ⟨k, hk, hp, -⟩ | ⟨h, -⟩
    · exact lastIndexFrom_nonneg host _ k hp host.length (by omega)
    · exact absurd h hi
  have hlZ : sint.Z (W64 (strings.lastIndex host go!":")) = strings.lastIndex host go!":" := by
    word
  by_cases hl : strings.lastIndex host go!":" = internal.bytealg.index host go!":"
  · rw [decide_eq_true (show W64 (strings.lastIndex host go!":") =
      W64 (internal.bytealg.index host go!":") by rw [hl])]
    wp_auto
    have hPort : parseHostF scheme host =
        (if validOptionalPortF (host.drop (internal.bytealg.index host go!":").toNat) then
          hostTail host else .err) := by
      unfold parseHostF
      cases hv : validOptionalPortF (host.drop (internal.bytealg.index host go!":").toNat) <;>
        simp [hm1, hi, hl, hv, URes.bind]
    ph_port (internal.bytealg.index host go!":")
  rw [decide_eq_false (show ¬ W64 (strings.lastIndex host go!":") =
      W64 (internal.bytealg.index host go!":") by
    intro h; apply hl; rw [← hlZ, h, hiZ])]
  wp_auto
  by_cases hs : strictScheme scheme = true
  · exfalso
    have hF : parseHostF scheme host = .excluded := by
      unfold parseHostF; simp [hm1, hi, hl, hs, URes.bind]
    rw [hF] at hex; exact Bool.noConfusion hex
  have hs1 : ¬ scheme = go!"http" := by
    intro h; apply hs; simp [strictScheme, h]
  have hs2 : ¬ scheme = go!"https" := by
    intro h; apply hs; simp [strictScheme, h]
  rw [decide_eq_false hs1]
  wp_auto
  rw [decide_eq_false hs2]
  wp_auto
  have hPort : parseHostF scheme host =
      (if validOptionalPortF (host.drop (strings.lastIndex host go!":").toNat) then
        hostTail host else .err) := by
    unfold parseHostF
    cases hv : validOptionalPortF (host.drop (strings.lastIndex host go!":").toNat) <;>
      simp [hm1, hi, hl, hs, hv, URes.bind]
  ph_port (strings.lastIndex host go!":")

end proof

end net.url
end Perennial
