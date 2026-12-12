/- Lean-first (no Rocq counterpart).

**Errors whose message the server can send** (`putError` calls `err.Error()`): `errMsg err`, nil or
a value with an `Error() string` method (`fmt.stringMethodSpec`) and no `Format` method: the second
case of `fmt.argOk`, so `errMsg` gives `errOk`. `errOk` alone does not give `Error`'s spec (its
`ArgWf` case is a value of basic kind, which an `error` never holds, but nothing says so). The
errors `handleConn` encodes are `notFound`'s and the local vnodes' (`fmt.Errorf`'s, `errorfErr_errMsg`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.NetErr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : github_com.armon.go_chord.Assumptions]

/-- `err` is nil, or has an `Error() string` method (and no `Format`), whose spec is
`fmt.stringMethodSpec` (persistent). -/
def errMsg : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => iprop(fmt.stringMethodSpec ii go!"Error" ∗
      ⌜methodSet ii.ty !! go!"Format" = none ∧ methodSet ii.ty !! go!"Error" = some fmt.noArgStringSig⌝)

instance errMsg_persistent (e : GoInterface) : Persistent (errMsg (GF := GF) e) := by
  cases e <;> unfold errMsg <;> infer_instance

theorem errMsg_nil : ⊢ errMsg (GF := GF) interface.nil := by
  unfold errMsg; itrivial

/-- An error with a message is one `fmt` can format. -/
theorem errMsg_errOk (e : GoInterface) : errMsg (GF := GF) e ⊢ errOk e := by
  cases e with
  | nil => iintro -; iapply errOk_nil
  | ok ii =>
    unfold errMsg errOk
    simp only [fmt.argOk]
    iintro ⟨#H, %Hm⟩
    iright; ileft
    iframe H
    ipureintro; exact Hm

/-- **An `fmt.Errorf` error** has a message. -/
theorem errorfErr_errMsg (format : GoString) (xs : List GoInterface) (s : GoString)
    (err : GoInterfaceOk) :
    fmt.errorfErr (GF := GF) format xs s err ⊢ errMsg (GF := GF) (interface.ok err) := by
  unfold fmt.errorfErr
  iintro ⟨%Hp, #HE, -⟩
  unfold errMsg
  isplitl
  · rw [fmt.stringMethodSpec_unfold]
    imodintro
    iintro %Φ HΦ
    iapply HE
    inext
    iapply HΦ
  · ipureintro
    exact ⟨Hp.2.1, Hp.2.2.1⟩

end laws

end github_com.armon.go_chord

end Perennial
