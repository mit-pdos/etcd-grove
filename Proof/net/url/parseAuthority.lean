/-
The proof of `parseAuthority.spec` (`Spec/net/url/parseAuthority.lean`).
-/
module

public import Spec.net.url.parseAuthority
public import Spec.net.url.parseHost
public import Spec.net.url.validUserinfo
public import Spec.net.url.unescape
public import Spec.net.url.User
public import Spec.net.url.UserPassword
public import Perennial.Spec.strings.LastIndex
public import Perennial.Spec.strings.Contains
public import Perennial.Spec.strings.Cut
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

theorem parseAuthority.wp_proof
    (wp_LastIndex : _root_.Perennial.strings.LastIndex.spec (GF := GF) (hG := hG))
    (wp_Contains : _root_.Perennial.strings.Contains.spec (GF := GF) (hG := hG))
    (wp_Cut : _root_.Perennial.strings.Cut.spec (GF := GF) (hG := hG))
    (wp_New : errors.New.spec (GF := GF) (hG := hG))
    (wp_parseHost : parseHost.spec (GF := GF) (hG := hG))
    (wp_validUserinfo : validUserinfo.spec (GF := GF) (hG := hG))
    (wp_unescape : unescape.spec (GF := GF) (hG := hG))
    (wp_User : User.spec (GF := GF) (hG := hG))
    (wp_UserPassword : UserPassword.spec (GF := GF) (hG := hG)) :
    parseAuthority.spec (GF := GF) (hG := hG) := by
  intro scheme authority hex hlen
  wp_start
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_LastIndex
  have hb := lastIndex_bounds authority go!"@"
  have hZ : sint.Z (W64 (strings.lastIndex authority go!"@")) = strings.lastIndex authority go!"@" := by
    word
  rw [hZ, show sint.Z (W64 0) = 0 from rfl]
  by_cases hi : strings.lastIndex authority go!"@" < 0
  · rw [decide_eq_true hi]
    wp_auto
    have hP : parseAuthorityF scheme authority =
        (parseHostF scheme authority).bind (fun host => .ok (none, host)) := by
      unfold parseAuthorityF; simp [hi]
    have hex' : (parseHostF scheme authority).isExcluded = false := by
      rw [hP] at hex; cases h : parseHostF scheme authority <;> simp_all [URes.bind, URes.isExcluded]
    wp_apply (wp_parseHost scheme authority hex' hlen) as %h %e %Hh
    cases hH : parseHostF scheme authority with
    | ok t =>
      simp only [hH] at Hh
      obtain ⟨rfl, rfl⟩ := Hh
      try dsimp only
      wp_auto
      rw [hZ, show sint.Z (W64 0) = 0 from rfl, decide_eq_true hi]
      wp_auto
      iapply HΦ
      rw [hP, hH]
      simp [URes.bind, userAt]
      isplit <;> itrivial
    | err =>
      simp only [hH] at Hh
      obtain ⟨ei, rfl⟩ : ∃ ei, e = .ok ei := by
        cases e with
        | nil => exact absurd rfl Hh
        | ok ei => exact ⟨ei, rfl⟩
      try dsimp only
      wp_auto
      iapply HΦ
      rw [hP, hH]
      simp [URes.bind]
      itrivial
    | excluded => rw [hH] at hex'; exact Bool.noConfusion hex'
  -- an `@` at `i`: the user before it, the host after it
  have hi0 : 0 ≤ strings.lastIndex authority go!"@" := by omega
  have hfound := lastIndex_found authority go!"@" hi0
  have hiL : (strings.lastIndex authority go!"@").toNat < authority.length := by
    have := hfound.length_le; simp at this; omega
  have hin : sint.nat (W64 (strings.lastIndex authority go!"@")) =
      (strings.lastIndex authority go!"@").toNat := by word
  rw [decide_eq_false hi]
  wp_auto
  wp_apply wp_string_len as %_
  have hn1 : sint.nat (W64 (strings.lastIndex authority go!"@") + W64 1) =
      (strings.lastIndex authority go!"@").toNat + 1 := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 (strings.lastIndex authority go!"@") + W64 1) ∧
      sint.Z (W64 (strings.lastIndex authority go!"@") + W64 1) ≤
        sint.Z (W64 (authority.length : Int)) ∧
      sint.Z (W64 (authority.length : Int)) ≤ (authority.length : Int) by
      refine ⟨?_, ?_, ?_⟩ <;> word),
    hn1, List.take_of_length_le (by simp only [List.length_drop]; word)]
  have hP : parseAuthorityF scheme authority =
      (parseHostF scheme (authority.drop ((strings.lastIndex authority go!"@").toNat + 1))).bind
        (fun host => userPart (authority.take (strings.lastIndex authority go!"@").toNat) host) := by
    unfold parseAuthorityF; simp [hi, userPart]
  have hex' : (parseHostF scheme
      (authority.drop ((strings.lastIndex authority go!"@").toNat + 1))).isExcluded = false := by
    rw [hP] at hex
    cases h : parseHostF scheme (authority.drop ((strings.lastIndex authority go!"@").toNat + 1)) <;>
      simp_all [URes.bind, URes.isExcluded]
  wp_apply (wp_parseHost scheme _ hex' (by simp only [List.length_drop]; omega)) as %h %e %Hh
  cases hH : parseHostF scheme (authority.drop ((strings.lastIndex authority go!"@").toNat + 1)) with
  | excluded => rw [hH] at hex'; exact Bool.noConfusion hex'
  | err =>
    simp only [hH] at Hh
    obtain ⟨ei, rfl⟩ : ∃ ei, e = .ok ei := by
      cases e with
      | nil => exact absurd rfl Hh
      | ok ei => exact ⟨ei, rfl⟩
    try dsimp only
    wp_auto
    iapply HΦ
    rw [hP, hH]
    simp [URes.bind]
    itrivial
  | ok t =>
  simp only [hH] at Hh
  obtain ⟨rfl, rfl⟩ := Hh
  try dsimp only
  wp_auto
  rw [hZ, show sint.Z (W64 0) = 0 from rfl, decide_eq_false hi]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (strings.lastIndex authority go!"@")) ∧
      sint.Z (W64 (strings.lastIndex authority go!"@")) ≤ (authority.length : Int) by
      refine ⟨?_, ?_, ?_⟩ <;> word), hin]
  simp only [Nat.sub_zero, List.drop_zero]
  wp_auto
  generalize hui : authority.take (strings.lastIndex authority go!"@").toNat = ui at hP
  have hP2 : parseAuthorityF scheme authority = userPart ui h := by rw [hP, hH]; rfl
  clear hP
  wp_apply wp_validUserinfo
  cases hv : validUserinfoF ui
  · -- an invalid user
    wp_auto
    wp_apply wp_New as %e ⟨%_, _⟩
    iapply HΦ
    rw [hP2]
    simp [userPart, hv]
    itrivial
  wp_auto
  wp_apply wp_Contains
  by_cases hc : go!":" <:+: ui
  · -- `user:password`
    rw [decide_eq_true hc]
    wp_auto
    wp_apply wp_Cut
    wp_apply wp_unescape _ mUserPassword (by decide)
    cases hu1 : unescapeF (internal.stringslite.cut ui go!":").1 mUserPassword with
    | error e1 =>
      simp only [unescRes, hu1]
      cases e1 <;> (
        simp only [unescErrV, interface.mkOk]
        try dsimp only
        wp_auto
        iapply HΦ
        rw [hP2]
        simp only [userPart, hv, hc]
        rw [hu1]
        simp
        itrivial)
    | ok u =>
      simp only [unescRes, hu1]
      try dsimp only
      wp_auto
      wp_apply wp_unescape _ mUserPassword (by decide)
      cases hu2 : unescapeF (internal.stringslite.cut ui go!":").2.1 mUserPassword with
      | error e2 =>
        simp only [unescRes, hu2]
        cases e2 <;> (
          simp only [unescErrV, interface.mkOk]
          try dsimp only
          wp_auto
          iapply HΦ
          rw [hP2]
          simp only [userPart, hv, hc]
          rw [hu1, hu2]
          simp
          itrivial)
      | ok p =>
        simp only [unescRes, hu2]
        try dsimp only
        wp_auto
        wp_apply wp_UserPassword as %ul Hul
        iapply HΦ
        rw [hP2]
        simp only [userPart, hv, hc]
        rw [hu1, hu2]
        simp [userAt]
        iframe
  · -- a user without a password
    rw [decide_eq_false hc]
    wp_auto
    wp_apply wp_unescape _ mUserPassword (by decide)
    cases hu1 : unescapeF ui mUserPassword with
    | error e1 =>
      simp only [unescRes, hu1]
      cases e1 <;> (
        simp only [unescErrV, interface.mkOk]
        try dsimp only
        wp_auto
        iapply HΦ
        rw [hP2]
        simp only [userPart, hv, hc]
        rw [hu1]
        simp
        itrivial)
    | ok u =>
      simp only [unescRes, hu1]
      try dsimp only
      wp_auto
      wp_apply wp_User as %ul Hul
      iapply HΦ
      rw [hP2]
      simp only [userPart, hv, hc]
      rw [hu1]
      simp [userAt]
      iframe

end proof

end net.url
end Perennial
