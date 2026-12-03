/-
The proof of `Spec/google_golang_org/grpc/decodeTimeout.lean`: the length checks, the unit
(`timeoutUnitToDuration`), the digits (`strconv.ParseUint`), the hour clamp. The errors are
`fmt.Errorf`'s, or `ParseUint`'s `*NumError`, whose `Error()` returns (`NumError.Error`, over the
`errors.New` error it wraps).
-/
module

public import Spec.google_golang_org.grpc.decodeTimeout
public import Spec.google_golang_org.grpc.timeoutUnitToDuration
public import Spec.fmt.Errorf
public import Perennial.Spec.strconv.ParseUint
public import Perennial.Spec.strconv.NumError__Error

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

/-- **A `*NumError` over an `errors.New` error is `fmtErrorOk`**: no `Format` method, `Error() string`,
and its `Error()` returns (`NumError.Error`, over the wrapped error's). -/
private theorem grpc.fmtErrorOk_numError
    (wp_Error : _root_.Perennial.strconv.NumError.Error.spec (GF := GF) (hG := hG))
    (l x : Loc) (fn s msg : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.strconv ∗
      l ↦□ _root_.Perennial.strconv.NumError.mk fn s
        (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) ∗
      (□ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
          go!"Error" #x)) (Val #())) {{ Φ }}) ⊢
    fmtErrorOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.strconv.NumError.ty) #l) := by
  have hms : methodSet (go.GoType.PointerType _root_.Perennial.strconv.NumError.ty) !! go!"Error" = _ ∧
      methodSet (go.GoType.PointerType _root_.Perennial.strconv.NumError.ty) !! go!"Unwrap" = _ ∧
      methodSet (go.GoType.PointerType _root_.Perennial.strconv.NumError.ty) !! go!"Is" = _ ∧
      methodSet (go.GoType.PointerType _root_.Perennial.strconv.NumError.ty) !! go!"As" = _ ∧
      methodSet (go.GoType.PointerType _root_.Perennial.strconv.NumError.ty) !! go!"Format" = _ :=
    _root_.Perennial.strconv.numError_methodSet
  obtain ⟨hE, -, -, -, hF⟩ := hms
  show _ ⊢ fmtErrorOk (GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.strconv.NumError.ty, #l⟩)
  unfold fmtErrorOk
  iintro ⟨#Hpkg, #Hl, #HE⟩
  isplitr
  · ipureintro; exact ⟨hF, hE⟩
  rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
  iintro !> %Φ HΦ
  iapply (wp_Error l (_root_.Perennial.strconv.NumError.mk fn s
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x))
    DfracDiscarded ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ rfl)
  · iframe #
    iunfold _root_.Perennial.strconv.errorReturns
    iintro %Ψ HΨ
    iapply HE
    inext
    iapply HΨ
  · inext
    iintro %str -
    iapply HΦ

/-- `ParseUint`'s loop stays within its maximum. -/
private theorem parseDigits_le (base maxVal : Nat) : ∀ (s : GoString) (n m : Nat), n ≤ maxVal →
    internal.strconv.parseDigits base maxVal s n = .ok m → m ≤ maxVal
  | [], n, m, hn, h => by
    simp only [internal.strconv.parseDigits, internal.strconv.ParseRes.ok.injEq] at h
    omega
  | c :: cs, n, m, hn, h => by
    simp only [internal.strconv.parseDigits] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact parseDigits_le base maxVal cs _ m (by omega) h

/-- What `ParseUint(_, 10, 64)` returns fits in 64 bits. -/
private theorem parseUint_lt {s : GoString} {m : Nat}
    (h : internal.strconv.parseUint s 10 64 = .ok m) : m < 2 ^ 64 := by
  unfold internal.strconv.parseUint at h
  split at h
  · cases h
  · have := parseDigits_le 10 _ s 0 m (Nat.zero_le _) h
    rw [show internal.strconv.effBitSize 64 = 64 from rfl] at this
    omega

theorem grpc.decodeTimeout.wp_proof
    (wp_timeoutUnitToDuration : grpc.timeoutUnitToDuration.spec (GF := GF) (hG := hG))
    (wp_ParseUint : _root_.Perennial.strconv.ParseUint.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Error : _root_.Perennial.strconv.NumError.Error.spec (GF := GF) (hG := hG)) :
    grpc.decodeTimeout.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hpkg
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave Hi := _root_.Perennial.strconv.isInit_access $$ Hsc
  icases Hi with ⟨#HErrRange, #HErrSyntax, -⟩
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  try wp_auto
  wp_if_destruct
  · have hn : grpcHdr.timeoutOf s = none := by
      unfold grpcHdr.timeoutOf
      simp only [show s.length < 2 ∨ 9 < s.length from Or.inl (by word), ↓reduceIte]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply (wp_Errorf _ _ _ (DFrac.own 1)) $$ [Hsl] as %ei ⟨-, #HiS, %Hty, -⟩
    · iframe
      iapply (_root_.Perennial.fmt.argsOk_of_argsWf
        (_root_.Perennial.fmt.ArgsWf.cons_string _ _ _root_.Perennial.fmt.ArgsWf.nil))
    try wp_auto
    iapply HΦ
    rw [hn]
    isplitr
    · ipureintro; simp
    · iapply fmtErrorOkOrNil_of
      iapply fmtErrorOk_of_errorf ei Hty $$ HiS
  wp_if_destruct
  · have hn : grpcHdr.timeoutOf s = none := by
      unfold grpcHdr.timeoutOf
      simp only [show s.length < 2 ∨ 9 < s.length from Or.inr (by word), ↓reduceIte]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply (wp_Errorf _ _ _ (DFrac.own 1)) $$ [Hsl] as %ei ⟨-, #HiS, %Hty, -⟩
    · iframe
      iapply (_root_.Perennial.fmt.argsOk_of_argsWf
        (_root_.Perennial.fmt.ArgsWf.cons_string _ _ _root_.Perennial.fmt.ArgsWf.nil))
    try wp_auto
    iapply HΦ
    rw [hn]
    isplitr
    · ipureintro; simp
    · iapply fmtErrorOkOrNil_of
      iapply fmtErrorOk_of_errorf ei Hty $$ HiS
  have h2 : 2 ≤ s.length := by word
  have h9 : s.length ≤ 9 := by word
  have hidx : (if 0 ≤ sint.Z (W64 (s.length : Int) - W64 1) then
      s[sint.nat (W64 (s.length : Int) - W64 1)]? else none) = some (s.getLastD (W8 0)) := by
    simp only [show 0 ≤ sint.Z (W64 (s.length : Int) - W64 1) by word, ↓reduceIte]
    have : sint.nat (W64 (s.length : Int) - W64 1) = s.length - 1 := by word
    rw [this, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hidx]
  wp_auto
  wp_apply wp_timeoutUnitToDuration
  try wp_auto
  cases hu : grpcHdr.timeoutUnitDur (s.getLastD (W8 0)) with
  | none =>
    have hn : grpcHdr.timeoutOf s = none := by
      unfold grpcHdr.timeoutOf
      simp only [show ¬(s.length < 2 ∨ 9 < s.length) by omega, ↓reduceIte, hu]
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply (wp_Errorf _ _ _ (DFrac.own 1)) $$ [Hsl] as %ei ⟨-, #HiS, %Hty, -⟩
    · iframe
      iapply (_root_.Perennial.fmt.argsOk_of_argsWf
        (_root_.Perennial.fmt.ArgsWf.cons_string _ _ _root_.Perennial.fmt.ArgsWf.nil))
    try wp_auto
    iapply HΦ
    rw [hn]
    isplitr
    · ipureintro; simp
    · iapply fmtErrorOkOrNil_of
      iapply fmtErrorOk_of_errorf ei Hty $$ HiS
  | some dd =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    have hsl : sint.nat (W64 (s.length : Int) - W64 1) - 0 = s.length - 1 := by word
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (s.length : Int) - W64 1) ∧
        sint.Z (W64 (s.length : Int) - W64 1) ≤ (s.length : Int) by word, hsl,
      List.drop_zero]
    wp_apply (wp_ParseUint (s.take (s.length - 1)) (W64 10) (W64 64) (by decide) (by decide)
      (by decide) (by decide))
    iintro %x %err Hpost
    rw [show sint.nat (W64 10) = 10 from rfl, show sint.nat (W64 64) = 64 from rfl]
    cases hp : internal.strconv.parseUint (s.take (s.length - 1)) 10 64 with
    | ok n =>
      simp only
      icases Hpost with %Hpost
      obtain ⟨rfl, rfl⟩ := Hpost
      have hn64 := parseUint_lt hp
      wp_auto
      have hval : grpcHdr.timeoutOf s = some (if dd = W64 3600000000000 ∧ 2562047 < n then
          W64 9223372036854775807 else dd * W64 n) := by
        unfold grpcHdr.timeoutOf
        simp only [show ¬(s.length < 2 ∨ 9 < s.length) by omega, ↓reduceIte, hu, hp]
      rw [hval]
      by_cases hh : dd = W64 3600000000000
      · subst hh
        wp_auto
        wp_if_destruct
        · have hc : 2562047 < n := by word
          try wp_auto
          iapply HΦ
          isplitr
          · ipureintro; simp [hc]
          · iapply fmtErrorOkOrNil_nil
        · have hc : ¬ 2562047 < n := by word
          try wp_auto
          iapply HΦ
          isplitr
          · ipureintro; simp [hc]
          · iapply fmtErrorOkOrNil_nil
      · simp only [hh, decide_false]
        wp_auto
        iapply HΦ
        isplitr
        · ipureintro; simp
        · iapply fmtErrorOkOrNil_nil
    | errSyntax =>
      have hn : grpcHdr.timeoutOf s = none := by
        unfold grpcHdr.timeoutOf
        simp only [show ¬(s.length < 2 ∨ 9 < s.length) by omega, ↓reduceIte, hu, hp]
      simp only
      icases Hpost with ⟨-, Hn⟩
      iunfold _root_.Perennial.strconv.numErrorOf at Hn
      icases Hn with ⟨%l, %e, %Herr, Hle, #HX⟩
      iunfold _root_.Perennial.errors.newVar at HErrSyntax
      icases HErrSyntax with ⟨%xe, #HXg, -, #HXE⟩
      icombine HX HXg gives %he
      subst Herr he
      ipersist Hle
      wp_auto
      iapply HΦ
      rw [hn]
      isplitr
      · ipureintro; simp
      · iapply fmtErrorOkOrNil_of
        iapply (grpc.fmtErrorOk_numError wp_Error l xe _ _ _)
        iframe #
    | errRange =>
      have hn : grpcHdr.timeoutOf s = none := by
        unfold grpcHdr.timeoutOf
        simp only [show ¬(s.length < 2 ∨ 9 < s.length) by omega, ↓reduceIte, hu, hp]
      simp only
      icases Hpost with ⟨-, Hn⟩
      iunfold _root_.Perennial.strconv.numErrorOf at Hn
      icases Hn with ⟨%l, %e, %Herr, Hle, #HX⟩
      iunfold _root_.Perennial.errors.newVar at HErrRange
      icases HErrRange with ⟨%xe, #HXg, -, #HXE⟩
      icombine HX HXg gives %he
      subst Herr he
      ipersist Hle
      wp_auto
      iapply HΦ
      rw [hn]
      isplitr
      · ipureintro; simp
      · iapply fmtErrorOkOrNil_of
        iapply (grpc.fmtErrorOk_numError wp_Error l xe _ _ _)
        iframe #

end proof

end EtcdGrove
end Perennial
