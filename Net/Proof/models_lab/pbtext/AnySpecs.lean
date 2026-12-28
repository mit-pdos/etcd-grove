/-
The writers' specs with the output's length forgotten (`ownEncoder` in place of `ownEncoderN`), each from its
spec: for the messages whose text's length no caller needs.
-/
module

public import Net.Proof.models_lab.pbtext.WireLemmas
public import Net.Spec.models_lab.pbtext.Encoder__WriteName
public import Net.Spec.models_lab.pbtext.Encoder__WriteInt
public import Net.Spec.models_lab.pbtext.Encoder__WriteUint
public import Net.Spec.models_lab.pbtext.Encoder__WriteBool
public import Net.Spec.models_lab.pbtext.Encoder__WriteString
public import Net.Spec.models_lab.pbtext.Encoder__WriteLiteral
public import Net.Spec.models_lab.pbtext.Encoder__StartMessage
public import Net.Spec.models_lab.pbtext.Encoder__EndMessage
public import Net.Spec.models_lab.pbtext.Encoder__WriteUnknown
public import Net.Spec.models_lab.pbtext.Encoder__String

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove

namespace models_lab.pbtext

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem Encoder.WriteName.any (h : Encoder.WriteName.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteName")) (Val #s))
    {{ RET #(); ownEncoder e }} := by
  intro e s
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n s) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.WriteString.any (h : Encoder.WriteString.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteString")) (Val #s))
    {{ RET #(); ownEncoder e }} := by
  intro e s
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n s) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.WriteLiteral.any (h : Encoder.WriteLiteral.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteLiteral")) (Val #s))
    {{ RET #(); ownEncoder e }} := by
  intro e s
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n s) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.WriteInt.any (h : Encoder.WriteInt.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) (v : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteInt")) (Val #v))
    {{ RET #(); ownEncoder e }} := by
  intro e v
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n v) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.WriteUint.any (h : Encoder.WriteUint.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) (v : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteUint")) (Val #v))
    {{ RET #(); ownEncoder e }} := by
  intro e v
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n v) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.WriteBool.any (h : Encoder.WriteBool.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) (b : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteBool")) (Val #b))
    {{ RET #(); ownEncoder e }} := by
  intro e b
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n b) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.StartMessage.any (h : Encoder.StartMessage.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) ,
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"StartMessage")) (Val #()))
    {{ RET #(); ownEncoder e }} := by
  intro e 
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n ) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.EndMessage.any (h : Encoder.EndMessage.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) ,
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"EndMessage")) (Val #()))
    {{ RET #(); ownEncoder e }} := by
  intro e 
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n ) $$ [$Hp $He] as He
  iapply HΦ
  iapply ownEncoder_intro $$ He

theorem Encoder.WriteUnknown.any (h : Encoder.WriteUnknown.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8), WFields 10001 bs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e ∗ b ↦*{dq} bs }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteUnknown")) (Val #b))
    {{ RET #(); ownEncoder e ∗ b ↦*{dq} bs }} := by
  intro e b dq bs hb
  iintro %Φ ⟨#Hp, He, Hb⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n b dq bs hb) $$ [$Hp $He $Hb] as ⟨He, Hb⟩
  iapply HΦ
  isplitl [He]
  · iapply ownEncoder_intro $$ He
  iexact Hb

theorem Encoder.String.any (h : Encoder.String.spec (GF := GF) (hG := hG)) :
    ∀ (e : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoder e }}
      (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"String")) (Val #()))
    {{ (s : GoString), RET #s; ownEncoder e }} := by
  intro e
  iintro %Φ ⟨#Hp, He⟩ HΦ
  iunfold ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h e n) $$ [$Hp $He] as %s ⟨-, He⟩
  iapply HΦ
  iapply ownEncoder_intro $$ He

end laws

end models_lab.pbtext
end Perennial
