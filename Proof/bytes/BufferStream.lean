/-
A `*bytes.Buffer` as the writer under a `*bufio.Writer` (`io.streamWriterOk`): it accepts every byte and returns no error.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.io.StreamWriterOk
public import Perennial.Spec.bytes.Buffer__Write

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.bytes.Assumptions]

/-- **The buffer at `l` as a writer**: its state is the bytes written so far; it never fails. -/
theorem bytes.Buffer.streamWriterOk (wp_Write : _root_.Perennial.bytes.Buffer.Write.spec (GF := GF) (hG := hG)) (l : Loc) :
    ⊢ io.streamWriterOk (GF := GF) ⟨go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty, #l⟩ (_root_.Perennial.bytes.ownBuffer l)
      (fun _ => iprop(True)) (fun _ => iprop(False)) := by
  unfold io.streamWriterOk io.prefixClosed
  isplitr
  · iintro !> %x %y -
    ipureintro; trivial
  iintro !> %out %p %dq %xs %Φ !> ⟨HJ, -, Hp⟩ HΦ
  iapply wp_Write l out p dq xs $$ [$HJ $Hp]
  inext
  iintro ⟨HJ, Hp⟩
  iapply HΦ
  iexists xs.length
  rw [List.take_length]
  iframe Hp HJ
  isplitr
  · ipureintro; exact ⟨rfl, Nat.le_refl _, fun _ => rfl⟩
  · unfold io.werrAt
    ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
