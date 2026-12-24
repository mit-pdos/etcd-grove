/-
**Proved** (2026-12-23, #102; a trust-boundary axiom before, with the same statement): `(*Event).Msg(msg)`, with the event's token,
returns; the token is gone (the field `EventSpecs.Event_Msg` of `Spec.lean`). On a `nil` event it returns at once. Otherwise
(`msg`, `write`) there is no hook and no `done` (`eventTok`), it appends the message, `}` and a line break to the event's buffer,
hands the buffer to the writer, a `levelWriterAdapter` around `ioutil.Discard`'s `discard{}` (its `Write` reads nothing and returns no
error, so `ErrorHandler` is not reached), and gives the event back to `eventPool` unless its buffer is over 64 KiB (`putEvent`).
-/
module

public import Rabia.Proof.github_com.rs.zerolog.EventTok
public import Rabia.Proof.github_com.rs.zerolog.internal.json.AppendString
public import Perennial.Spec.sync.Pool__Put

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : github_com.rs.zerolog.Assumptions]

namespace github_com.rs.zerolog

/-- `discard{}` has no `WriteLevel`, so `New(nil)` wraps it. -/
private theorem newLevelWriter_discard :
    newLevelWriter (interface.mkOk _root_.Perennial.io.discard.ty #_root_.Perennial.io.discard.mk) =
      interface.mkOk levelWriterAdapter.ty
        #({ Writer' := interface.mkOk _root_.Perennial.io.discard.ty #_root_.Perennial.io.discard.mk } : levelWriterAdapter) := by
  have h : go.typeSetContains _root_.Perennial.io.discard.ty LevelWriter.ty = false := by go_type_set
  unfold newLevelWriter interface.mkOk
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `putEvent(e)` (`event.go:27`): the event goes to the pool, or is dropped. -/
private theorem putEvent.wp_proof (wp_Put : sync.Pool.Put.spec (GF := GF) (hG := hG))
    (e : Loc) (v : Event) (bs : List w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.rs.zerolog ∗ e ↦ v ∗ v.buf' ↦* bs ∗ ownSliceCap w8 v.buf' (DFrac.own 1) }}
      (App (Val (@! putEvent)) (Val #e))
    {{ RET #(); True }} := by
  wp_start as ⟨He, Hb, Hcap⟩
  ihave #Hi := zerologInit_access $$ Hpkg
  unfold zerologInit
  icases Hi with ⟨-, -, -, -, ⟨%ep, %pf, #HEP, -, #Hpool⟩, -⟩
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  · wp_apply wp_Put ep pf iprop(True) eventElem _ $$ [He Hb Hcap]
    · iframe Hpool
      unfold eventElem
      iexists e, v, bs
      iframe He Hb Hcap
      ipureintro; rfl
    try wp_auto
    iapply HΦ; itrivial

/-- `e.write()` (`event.go:67`) for an event of the token: no error. -/
private theorem Event.write.wp_proof (wp_Put : sync.Pool.Put.spec (GF := GF) (hG := hG))
    (e : Loc) (v : Event) (bs : List w8)
    (hw : v.w' = newLevelWriter (interface.mkOk _root_.Perennial.io.discard.ty #_root_.Perennial.io.discard.mk))
    (hl : v.level' ∈ fiveLevels) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.rs.zerolog ∗ e ↦ v ∗ v.buf' ↦* bs ∗ ownSliceCap w8 v.buf' (DFrac.own 1) }}
      (App (Val (e @!! go.GoType.PointerType Event.ty @!! go!"write")) (Val #()))
    {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨He, Hb, Hcap⟩
  icases typedPointsto_not_null_dup _ _ _ $$ He with ⟨He, %Hnn⟩
  ihave #Hi := zerologInit_access $$ Hpkg
  unfold zerologInit
  icases Hi with ⟨-, -, -, #Henc, -⟩
  unfold Disabled
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  have h7 : decide (v.level' = W8 7) = false := by
    have hall : ∀ x ∈ fiveLevels, x ≠ W8 7 := by
      unfold fiveLevels; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide
    exact decide_eq_false (hall _ hl)
  rw [h7]
  wp_auto
  repeat (first | wp_method_call | wp_call | wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %s1 ⟨Hs1, -⟩
  try wp_auto
  wp_apply wp_slice_append (V := w8) (t := go.byte) _ _ _ _ _ $$ [$Hb $Hcap $Hs1] as %d1 ⟨Hb, Hcap, -⟩
  try wp_auto
  repeat (first | wp_method_call | wp_call | wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %s2 ⟨Hs2, -⟩
  try wp_auto
  wp_apply wp_slice_append (V := w8) (t := go.byte) _ _ _ _ _ $$ [$Hb $Hcap $Hs2] as %d2 ⟨Hb, Hcap, -⟩
  try wp_auto
  rw [hw, newLevelWriter_discard]
  wp_auto
  repeat (first | wp_method_call | wp_call | wp_auto)
  wp_apply (putEvent.wp_proof wp_Put) $$ [$He $Hb $Hcap]
  try wp_auto
  iapply HΦ; itrivial

theorem Event.Msg.wp_proof
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG))
    (wp_Put : sync.Pool.Put.spec (GF := GF) (hG := hG)) :
    Event.Msg.spec (GF := GF) eventTok := by
  intro e msg
  wp_start as Htok
  ihave #Hi := zerologInit_access $$ Hpkg
  unfold eventTok
  icases Htok with (%Hnull | ⟨%v, %bs, %w, He, Hb, Hcap, %Hne, #HD, %Hv⟩)
  · subst Hnull
    wp_auto
    iapply HΦ
    itrivial
  · icases typedPointsto_not_null_dup _ _ _ $$ He with ⟨He, %Hnn⟩
    unfold zerologInit
    icases Hi with ⟨-, -, -, #Henc, -, #HDis, #HMsg⟩
    ihave %Hw := typedPointsto_agree_wand _ _ _ _ _ $$ HD HDis
    subst Hw
    obtain ⟨hw, hdone, hch, -, hl⟩ := Hv
    wp_auto
    rw [decide_eq_false Hnn]
    wp_auto
    wp_method_call
    wp_call
    unfold Event.msg.impl
    wp_call
    wp_bind (App (Val wrapDefer) _)
    wp_apply wp_with_defer as %defer defer
    try wp_auto
    rw [hch]
    -- no hook
    ihave HI : iprop("i" ∷ i_ptr ↦ W64 0) $$ [i]
    · iexact i
    wp_for HI
    try wp_auto
    -- the message
    wp_join iprop(∃ (d : GoSlice) (cs : List w8), "e" ∷ e_ptr ↦ e ∗ "msg" ∷ msg_ptr ↦ msg ∗ "He" ∷ e ↦ { v with buf' := d } ∗ "Hb" ∷ d ↦* cs ∗
        "Hcap" ∷ ownSliceCap w8 d (DFrac.own 1)) with [e msg He Hb Hcap] as ⟨%d, %cs, e, msg, He, Hb, Hcap⟩
    · try wp_auto
      wp_apply (internal.json.Encoder.AppendKey.wp_proof wp_DecodeRuneInString) $$ [$Hb $Hcap] as %d1 ⟨%q1, Hb, Hcap⟩
      · exact Hne
      try wp_auto
      wp_apply (internal.json.Encoder.AppendString.wp_proof wp_DecodeRuneInString) $$ [$Hb $Hcap] as %d2 ⟨%q2, Hb, Hcap, -⟩
      try wp_auto
      isplitr
      · ipureintro; rfl
      iexists d2, _; iframe
    try wp_auto
    rw [hdone]
    try wp_auto
    wp_apply (Event.write.wp_proof wp_Put e { v with buf' := d, done' := func.nil } cs hw hl) $$ [$He $Hb $Hcap]
    try wp_auto
    iapply HΦ; itrivial

end github_com.rs.zerolog

end proof

end Perennial
