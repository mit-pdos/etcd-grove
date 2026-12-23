/- The final comparison and mismatch return of v3Manager.copyAndVerifyDB. -/
module

public import Proof.fmt.ErrorfPlainB
public import Proof.errors.ErrorStringOk
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]

abbrev byteArg (s : GoSlice) : GoInterface := interface.mkOk (go.SliceType go.byte) #s

/-- Both byte slices may be lent to fmt, even when the two interface
arguments are the same value. Their read-only views then agree. -/
private theorem lendPair (a b : GoSlice) (xs ys : List w8) :
    (a ↦*□ xs : IProp GF) ∗ b ↦*□ ys ⊢
      ∃ B : GoInterface → Option _root_.Perennial.fmt.Lent,
        _root_.Perennial.fmt.bytesOwn DFrac.discard B [byteArg a, byteArg b] ∗
        ⌜∀ x ∈ [byteArg a, byteArg b], (B x).isSome = true⌝ := by
  classical
  iintro ⟨#Ha, #Hb⟩
  let B : GoInterface → Option _root_.Perennial.fmt.Lent :=
    fun x => if x = byteArg a then some (.bytes xs) else fmt.lend1 (byteArg b) ys x
  have ha : B (byteArg a) = some (.bytes xs) := by simp [B]
  ihave %he : ⌜byteArg b = byteArg a → ys = xs⌝ $$ []
  · iintro %h
    simp only [byteArg, interface.mkOk, GoInterface.ok.injEq] at h
    injection h with _ h
    cases go.intoVal_inj h
    iapply ownSlice_agree $$ Hb Ha
  have hb : B (byteArg b) = some (.bytes ys) := by
    by_cases h : byteArg b = byteArg a
    · rw [h, ha, he h]
    · simp [B, h]
  iexists B
  isplitl
  · unfold _root_.Perennial.fmt.bytesOwn
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iapply (_root_.Perennial.fmt.bytesArgOwn_some ha).2
      iexists ⟨go.SliceType go.byte, #a⟩, a
      iframe Ha
      ipureintro; exact ⟨rfl, rfl, rfl⟩
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iapply (_root_.Perennial.fmt.bytesArgOwn_some hb).2
      iexists ⟨go.SliceType go.byte, #b⟩, b
      iframe Hb
      ipureintro; exact ⟨rfl, rfl, rfl⟩
    iapply BigSepL.bigSepL_nil.2; iempintro
  ipureintro
  simp [ha, hb]

/-- Format copyAndVerifyDB's mismatch error. Neither the truth of the
comparison nor an inequality between the two byte lists is needed. -/
theorem wp_mismatch [_root_.Perennial.fmt.Assumptions]
    (args a b : GoSlice) (xs ys : List w8) (dqa dqb : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args ↦* [byteArg a, byteArg b] ∗
       a ↦*{dqa} xs ∗ b ↦*{dqb} ys }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf))
        (Val #(go!"expected sha256 %v, got %v"))) (Val #args))
    {{ (err : GoInterface), RET #err; ⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err }} := by
  iintro %Φ ⟨#Hfmt, Hargs, Ha, Hb⟩ HΦ
  ipersist Ha
  ipersist Hb
  ihave ⟨%B, Hlend, %hall⟩ := lendPair a b xs ys $$ [$Ha $Hb]
  wp_apply (fmt.ErrorfPlainB.wp_proof B DFrac.discard _ _ [byteArg a, byteArg b] (.own 1)
    ⟨_, rfl, by decide⟩) $$ [$Hfmt $Hargs $Hlend] as %x ⟨-, -, %msg, -, -, #HM⟩
  · iapply fmt.argsOkB_allLent (by rfl) hall
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h
  iapply errorString_fmtErrorOk x msg $$ HM

/-- The only fact needed from the opaque DeepEqual body is that this call
returns a boolean. The read-only views can also be lent to fmt below. -/
abbrev compare32 (impl : val) : Prop :=
  ∀ (a b : GoSlice) (xs ys : List w8), xs.length = 32 → ys.length = 32 →
    {{ (a ↦*□ xs : IProp GF) ∗ b ↦*□ ys }}
      (App (App (Val impl) (Val #(byteArg a))) (Val #(byteArg b)))
    {{ (v : Bool), RET #v; True }}

/-- Freeze the slices read from the source and returned by Sum. The
mismatch branch can use both of them regardless of the returned bit. -/
theorem wp_compare [_root_.Perennial.reflect.Assumptions]
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (a b : GoSlice) (xs ys : List w8) (dq : DFrac) (hx : xs.length = 32) (hy : ys.length = 32) :
    {{ (a ↦* xs : IProp GF) ∗ b ↦*{dq} ys }}
      (App (App (Val (@! _root_.Perennial.reflect.DeepEqual))
        (Val #(byteArg a))) (Val #(byteArg b)))
    {{ (v : Bool), RET #v; a ↦*□ xs ∗ b ↦*□ ys }} := by
  iintro %Φ ⟨Ha, Hb⟩ HΦ
  ipersist Ha
  ipersist Hb
  rw [func_unfold]
  iapply (hcmp a b xs ys hx hy) $$ [$Ha $Hb]
  inext
  iintro %v -
  iapply HΦ
  iframe Ha Hb

end Perennial.EtcdGrove.restore
