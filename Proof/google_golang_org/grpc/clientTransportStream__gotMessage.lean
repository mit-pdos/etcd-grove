/-
The proof of `grpc.clientTransportStream.gotMessage`
(`Spec/google_golang_org/grpc/clientTransportStream__gotMessage.lean`): the end check, then the copy of
the header array's slice (as `serverTransportStream.ReadMessageHeader`'s message arm).
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__gotMessage
public import Proof.google_golang_org.grpc.InvGrpcRead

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
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.clientTransportStream.gotMessage.wp_proof :
    grpc.clientTransportStream.gotMessage.spec (GF := GF) (hG := hG) := by
  intro s m hs h0 pm hp
  wp_start as ⟨Hpend, Hhp, Hh, %hlen⟩
  wp_auto
  cases hem : m.err' with
  | ok ei =>
    dsimp only
    wp_auto
    iapply HΦ
    iright
    iframe
    ipureintro; simp_all
  | nil =>
    dsimp only
    wp_auto
    icases typedPointsto_not_null_dup _ _ _ $$ m with ⟨m, %Hmnn⟩
    iStructNamedPrefix m "m"
    ihave Hmh := grpcArray_slice0 _ 5 _ (by decide) $$ mhdr
    ihave %Hl5 := ownSlice_len _ _ _ $$ Hmh
    wp_apply (wp_slice_copy (V := w8) hs h0 _ m.hdr'.arr (DFrac.own 1)) $$ [$Hh $Hmh]
      as %n ⟨-, Hh, Hmh⟩
    ihave mhdr := grpcSlice0_array _ 5 m.hdr'.arr ⟨by decide, by decide⟩ $$ Hmh
    ihave m := typedPointsto_combine _ m (DFrac.own 1) Hmnn $$ [mhdr mdata merr]
    · simp only [TypedPointsto.typedPointstoDef]
      iframe
    have hl5 : m.hdr'.arr.length = 5 := by
      rw [Hl5.1]; rfl
    have hhd : m.hdr'.arr.take h0.length ++ h0.drop m.hdr'.arr.length = m.hdr'.arr := by
      rw [hlen, hl5, List.drop_of_length_le (by omega), List.append_nil,
        List.take_of_length_le (by omega)]
    rw [hhd]
    wp_auto
    iapply HΦ
    ileft
    iframe
    ipureintro; refine ⟨?_, ?_⟩ <;> trivial

end proof

end EtcdGrove
end Perennial
