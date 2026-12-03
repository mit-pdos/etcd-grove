/-
The proof of `grpc.serverTransportStream.Read`
(`Spec/google_golang_org/grpc/serverTransportStream__Read.lean`): the check of the pending message,
then the slice literal of one `SliceBuffer`, or `io.ErrUnexpectedEOF` (`io`'s initializer: an
`errors.New` error, not nil).
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__Read

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.serverTransportStream.Read.wp_proof :
    grpc.serverTransportStream.Read.spec (GF := GF) (hG := hG) := by
  intro s n pm hp
  wp_start as ⟨Hpend, Hhp⟩
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hio := _root_.Perennial.io.isInit_access $$ Pio
  icases Hio with ⟨-, -, -, -, -, #HUE, -⟩
  iunfold _root_.Perennial.errors.newVar at HUE
  icases HUE with ⟨%x, #Hue, -, -⟩
  wp_auto
  cases hp with
  | false =>
    wp_auto
    iapply HΦ
    iright
    iframe
    iframe Hue
    ipureintro
    exact ⟨by simp, rfl, by simp [interface.mkOk]⟩
  | true =>
    icases typedPointsto_not_null_dup _ _ _ $$ Hpend with ⟨Hpend, %Hnn⟩
    iStructNamedPrefix Hpend "Hp"
    wp_auto
    by_cases hn : pm.data'.len = n
    · rw [decide_eq_true hn]
      wp_auto
      ihave Hpend := typedPointsto_combine _ pm (DFrac.own 1) Hnn $$ [Hphdr Hpdata Hperr]
      · simp only [TypedPointsto.typedPointstoDef]
        iframe
      wp_auto
      wp_bind (App (Val (GoInstruction (CompositeLiteral google_golang_org.grpc.mem.BufferSlice.ty)))
        (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
        [GoInterface.ok (interface.mk google_golang_org.grpc.mem.SliceBuffer.ty #pm.data')]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %bsl ⟨Hbsl, -⟩
      wp_auto
      iapply HΦ
      ileft
      iframe
      ipureintro
      exact ⟨trivial, hn, rfl⟩
    · rw [decide_eq_false hn]
      wp_auto
      ihave Hpend := typedPointsto_combine _ pm (DFrac.own 1) Hnn $$ [Hphdr Hpdata Hperr]
      · simp only [TypedPointsto.typedPointstoDef]
        iframe
      iapply HΦ
      iright
      iframe
      iframe Hue
      ipureintro
      exact ⟨fun h => hn h.2, rfl, by simp [interface.mkOk]⟩

end proof

end EtcdGrove
end Perennial
