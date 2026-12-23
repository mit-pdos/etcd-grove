/-
The proof of `grpc.clientTransportStream.readFailed`
(`Spec/google_golang_org/grpc/clientTransportStream__readFailed.lean`): `fmt.Sprintf`'s message,
`transportFailure`'s status (a code other than `OK`), its `Err()` (`status.Status.Err.wp_proofRo`: a fresh
`*status.Error` holding it), then `closeStream`'s spec at the nil metadata, without a cancel.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__readFailed
public import Spec.google_golang_org.grpc.clientTransportStream__closeStream
public import Spec.google_golang_org.grpc.transportFailure
public import Proof.fmt.SprintfPure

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
variable [ist_sem : google_golang_org.grpc.internal.status.Assumptions]

theorem grpc.clientTransportStream.readFailed.wp_proof
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_transportFailure : grpc.transportFailure.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.clientTransportStream.closeStream.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.readFailed.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I err
  wp_start as ⟨#Hs, Harg, HU⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hmd := cliMdOk_nil (GF := GF)
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) [_]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  (try wp_auto)
  wp_apply (wp_Sprintf go!"error reading from server: %v"
      [.lit go!"error reading from server: ", .dir none _root_.Perennial.fmt.verb_v] _ [_]
      [.method fun _ => True] _ (by fmt_encode) (by fmt_fits)) $$ [$Hsl Harg] as %msg -
  · iapply BigSepL2.bigSepL2_cons.2
    isplitl
    · iexact Harg
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
  (try wp_auto)
  wp_apply wp_transportFailure msg as %st ⟨%c, #Hst, %hc⟩
  have hc0 : c ≠ W32 0 := fun h => hc (by subst h; rfl)
  (try wp_auto)
  wp_apply status.Status.Err.wp_proofRo st c msg hc0 $$ Hst as %e ⟨%ei, %he, #Hg⟩
  subst he
  (try wp_auto)
  wp_apply wp_closeStream s cs Svc Pc fs κ ent γ E I (GoInterface.ok ei) false st map.nil ∅ $$ [HU]
  · iframe #
    isplitr
    · ileft; ipureintro; rfl
    iintro %σ %hσ HE -
    rw [GMap.map_size_empty]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    imod HU $$ %σ %st %c %msg %ei %hσ %hc Hg HE with ⟨HE, HI⟩
    imodintro
    iframe HE
    iright; iexact HI
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
