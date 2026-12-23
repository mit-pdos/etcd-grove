/-
The proof of `grpc.clientTransportStream.headerListTooLarge`
(`Spec/google_golang_org/grpc/clientTransportStream__headerListTooLarge.lean`): `modelChooseN`'s
index; `readFailed`'s spec at `errHeaderListTooLarge` (grpc's package fact: an `*errorString`) or at
a fresh `errors.New`, whose `Error()` `fmt` formats; or `status.New`'s status, its `Err()`, and
`closeStream`'s spec with a cancel.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__headerListTooLarge
public import Spec.google_golang_org.grpc.clientTransportStream__readFailed
public import Spec.google_golang_org.grpc.clientTransportStream__closeStream
public import Spec.google_golang_org.grpc.modelChooseN
public import Spec.google_golang_org.grpc.status.New
public import Proof.errors.NewVar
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
variable [err_sem : _root_.Perennial.errors.Assumptions]

theorem grpc.clientTransportStream.headerListTooLarge.wp_proof
    (wp_choose : grpc.modelChooseN.spec (GF := GF) (hG := hG))
    (wp_New : status.New.spec (GF := GF) (hG := hG))
    (wp_readFailed : grpc.clientTransportStream.readFailed.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.clientTransportStream.closeStream.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.headerListTooLarge.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I
  wp_start as ⟨#Hs, #Hrst, HU⟩
  -- `*errorString`'s methods `fmt` looks for: `Error`, no `Format`
  have hF : methodSet (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) !! go!"Format" = none := by
    have h := go.method_set_is (t := go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Format"
    simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at h
    exact h
  have hE : methodSet (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) !! go!"Error" =
      some _root_.Perennial.fmt.noArgStringSig := by
    have h := go.method_set_is (t := go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error"
    simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at h
    rw [h]; rfl
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨%xh, #Hh, #Hhm⟩, -⟩
  (try wp_auto)
  wp_apply wp_choose as %i %Hc
  obtain ⟨Hc1, -⟩ := Hc
  have hi := Hc1 (by decide)
  by_cases h0 : i = W64 0
  · -- `readFailed(errHeaderListTooLarge)`
    rw [decide_eq_true h0]
    (try wp_auto)
    ihave #Hsm : _root_.Perennial.fmt.stringMethodSpec (GF := GF)
        ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #xh⟩ go!"Error" $$ []
    · rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
      iintro !> %Φ' HΦ'
      iapply Hhm
      inext; iapply HΦ'
    ihave #Harg := fmt.isArg_error _ hF hE $$ Hsm
    wp_apply wp_readFailed s cs Svc Pc fs κ ent γ E I _ $$ [HU]
    · iframe #
      iexact HU
    (try wp_auto)
    iapply HΦ; itrivial
  rw [decide_eq_false h0]
  (try wp_auto)
  by_cases h1 : i = W64 1
  · -- `Internal`'s status, with a cancel
    rw [decide_eq_true h1]
    (try wp_auto)
    wp_apply wp_New (W32 13) _ as %st #Hst
    (try wp_auto)
    wp_apply status.Status.Err.wp_proofRo st (W32 13) _ (by decide) $$ Hst as %e ⟨%ei, %he, #Hg⟩
    subst he
    (try wp_auto)
    ihave #Hmd := cliMdOk_nil (GF := GF)
    wp_apply wp_closeStream s cs Svc Pc fs κ ent γ E I (GoInterface.ok ei) true st map.nil ∅ $$ [HU]
    · iframe #
      iintro %σ' %hσ HE -
      rw [GMap.map_size_empty]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have h13 : (#(W32 13) : val) ≠ google_golang_org.grpc.codes.OK :=
        fun h => absurd (go.intoVal_inj h) (by decide)
      imod HU $$ %σ' %st %(W32 13) %_ %ei %hσ %h13 Hg HE with ⟨HE, HI⟩
      imodintro
      iframe HE
      iright; iexact HI
    (try wp_auto)
    iapply HΦ; itrivial
  · -- `readFailed(errors.New(...))`
    rw [decide_eq_false h1]
    (try wp_auto)
    wp_apply _root_.Perennial.errors.wp_New_errorString as %xe ⟨#-, #Hem⟩
    ihave #Hsm : _root_.Perennial.fmt.stringMethodSpec (GF := GF)
        ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #xe⟩ go!"Error" $$ []
    · rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
      iintro !> %Φ' HΦ'
      iapply Hem
      inext; iapply HΦ'
    ihave #Harg := fmt.isArg_error _ hF hE $$ Hsm
    (try wp_auto)
    wp_apply wp_readFailed s cs Svc Pc fs κ ent γ E I _ $$ [HU]
    · iframe #
      iexact HU
    (try wp_auto)
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
