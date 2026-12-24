/-
The proofs of `Spec/fmt/ErrorfErr.lean`, and `errReadable` as an instance of `ErrWraps`.
-/
module

public import Spec.fmt.ErrorfErr
public import Spec.fmt.ErrorfErrsNot
public import Proof.fmt.ErrorfArgs
public import Spec.fmt.ErrorfPlain
public import Perennial.Proof.fmt
public import Proof.fmt.OutLemmas
public import Proof.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions] [errs_sem : _root_.Perennial.errors.Assumptions]

instance errWraps_errReadable : ErrWraps (errReadable (GF := GF) (hG := hG)) errReadable where
  inj := fun _ => .rfl
  wraps := errReadable_wrapsTo

omit errs_sem in
theorem fmt.ErrorfWrap.wp_proofErr (E Er : GoInterface → IProp GF) (hfmt : ∀ e, E e ⊢ fmtErrorOk e)
    [∀ e, Persistent (E e)] [hW : ErrWraps E Er] :
    fmt.ErrorfWrap.specErr E Er (GF := GF) (hG := hG) := by
  intro pre args_sl inner hpre h35
  iintro %Φ ⟨#Hpkg, Hsl, #Hin⟩ HΦ
  have hds := fmt.fmtDirectives_pre_w pre hpre
  have hwf : fmt.errArgsWf [inner] (pre ++ go!"%w") [GoInterface.ok inner] := by
    refine fmt.errArgsWf_intro ?_ hds ⟨Or.inr ⟨List.mem_singleton_self _, by decide, rfl⟩, trivial⟩
    intro h
    rcases List.mem_append.1 h with h | h
    · exact h35 h
    · exact absurd h (by decide)
  have hw : fmt.wrapsErr (pre ++ go!"%w") [GoInterface.ok inner] inner := ⟨_, 0, hds, rfl, rfl⟩
  ihave #HinF := hfmt _ $$ Hin
  ihave #HinO := errOk_of_fmtErrorOk inner $$ HinF
  wp_apply (fmt.wp_Errorf_wrap1 _ args_sl _ [inner] inner hwf hw (List.mem_singleton_self _)) $$ [Hsl]
    as %l ⟨#Hok, #Hc⟩
  · iframe Hsl; iframe #
  iapply HΦ
  iapply hW.wraps _ (GoInterface.ok inner)
  iframe Hok Hin
  unfold fmt.wrapsTo
  iexists l
  iframe Hc
  ipureintro; rfl

theorem fmt.Errorf.wp_proofErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hPlain : fmt.ErrorfPlain.spec (GF := GF) (hG := hG)) :
    fmt.Errorf.specErr Er (GF := GF) (hG := hG) := by
  intro format args_sl xs dq hd
  iintro %Φ Hpre HΦ
  wp_apply (hPlain format args_sl xs dq hd) $$ Hpre as %x ⟨Hsl, %msg, -, -, #HE⟩
  iapply HΦ $$ %(⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) [Hsl]
  iframe Hsl
  iapply hA.readable
  iapply errReadable_errorString x
  iapply errorString_fmtErrorOk x msg
  iexact HE

end proof

end EtcdGrove
end Perennial
