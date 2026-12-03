/-
The proof of `grpc.serverTransport.writeHeaderBlock`
(`Spec/google_golang_org/grpc/serverTransport__writeHeaderBlock.lean`): `headerListTooLarge` decides
the frame (`srvBlockFrame`), `appendHeaderBlock`/`appendOversizedBlock` build its bytes from a nil
slice, and `write` writes it with the caller's update for it.
-/
module

public import Spec.google_golang_org.grpc.serverTransport__writeHeaderBlock
public import Spec.google_golang_org.grpc.headerListTooLarge
public import Spec.google_golang_org.grpc.appendHeaderBlock
public import Spec.google_golang_org.grpc.appendOversizedBlock
public import Spec.google_golang_org.grpc.serverTransport__write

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

theorem grpc.serverTransport.writeHeaderBlock.wp_proof
    (wp_headerListTooLarge : grpc.headerListTooLarge.spec (GF := GF) (hG := hG))
    (wp_appendHeaderBlock : grpc.appendHeaderBlock.spec (GF := GF) (hG := hG))
    (wp_appendOversizedBlock : grpc.appendOversizedBlock.spec (GF := GF) (hG := hG))
    (wp_write : grpc.serverTransport.write.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.writeHeaderBlock.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ kind s hs dq Q hk
  wp_start as ⟨#Ht, Hs, HU⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_headerListTooLarge $$ [$Hs] as %r ⟨Hs, %hr⟩
  cases r with
  | true =>
    have hno : ¬ headerListOk (hfPairs hs) := fun h => by simp_all
    have hf : srvBlockFrame kind (hfPairs hs) (.oversized kind) := .inr ⟨hno, rfl⟩
    (try wp_auto)
    wp_apply wp_appendOversizedBlock slice.nil [] kind $$ [] as %b ⟨Hb, -⟩
    · isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    (try wp_auto)
    wp_apply wp_write t Svc Ps sc γ b (DFrac.own 1) (.oversized kind) (Q (.oversized kind))
        $$ [Hb HU] as %err ⟨-, HQ, %herr⟩
    · iframe Ht
      isplitl [Hb]
      · simp only [List.nil_append]
        iexact Hb
      isplitr
      · ipureintro; exact (srvBlockFrame_ok hk hf).1
      iapply HU $$ %(.oversized kind) %hf
    (try wp_auto)
    iapply HΦ
    iframe Hs
    isplitl [HQ]
    · iexists .oversized kind
      iframe HQ
      ipureintro; exact hf
    ipureintro; exact herr
  | false =>
    have hok : headerListOk (hfPairs hs) := hr.1 rfl
    obtain ⟨f, hf⟩ : ∃ f, srvBlockFrame kind (hfPairs hs) f := by
      rcases hk with rfl | rfl
      · exact ⟨_, .inl ⟨hok, .inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨_, .inl ⟨hok, .inr ⟨rfl, rfl⟩⟩⟩
    obtain ⟨hwf, hbytes⟩ := srvBlockFrame_ok hk hf
    (try wp_auto)
    wp_apply wp_appendHeaderBlock slice.nil [] kind s hs dq hok $$ [Hs] as %b ⟨Hb, -, Hs⟩
    · iframe Hs
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    (try wp_auto)
    wp_apply wp_write t Svc Ps sc γ b (DFrac.own 1) f (Q f) $$ [Hb HU] as %err ⟨-, HQ, %herr⟩
    · iframe Ht
      isplitl [Hb]
      · rw [hbytes hok]
        simp only [List.nil_append]
        iexact Hb
      isplitr
      · ipureintro; exact hwf
      iapply HU $$ %f %hf
    (try wp_auto)
    iapply HΦ
    iframe Hs
    isplitl [HQ]
    · iexists f
      iframe HQ
      ipureintro; exact hf
    ipureintro; exact herr

end proof

end EtcdGrove
end Perennial
