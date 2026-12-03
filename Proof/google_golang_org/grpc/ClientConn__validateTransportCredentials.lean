/-
The proof of `(*ClientConn).validateTransportCredentials` (`Spec/google_golang_org/grpc/ClientConn__validateTransportCredentials.lean`).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__validateTransportCredentials

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [insecure_sem : google_golang_org.grpc.credentials.insecure.Assumptions]

theorem grpc.ClientConn.validateTransportCredentials.wp_proof :
    grpc.ClientConn.validateTransportCredentials.spec (GF := GF) (hG := hG) := by
  intro cc d pcs
  wp_start as ⟨Hd, %Hcr, #Hpcs, #Hoks⟩
  obtain ⟨Hbn, Htc⟩ := Hcr
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, ⟨%e1, %e2, %e3, %e4, #He1, #He2, #He3, #He4⟩, -⟩
  wp_auto
  irename «$res0» => Hres
  generalize «$res0_ptr» = rp at *
  rcases Htc with htc | ⟨v, hvp, htc⟩
  · -- no transport credentials: `errNoTransportSecurity`
    rw [htc]
    wp_auto
    (try rw [Hbn])
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    constructor
    · intro h
      simp [interface.mkOk] at h
    · intro h; exact absurd rfl h
  · -- grpc's insecure ones
    repeat (first | rw [htc] | rw [Hbn] | wp_auto)
    wp_method_call
    unfold google_golang_org.grpc.credentials.insecure.insecureTC.Info.impl
    wp_auto
    ihave %Hpl := ownSlice_len _ _ _ $$ Hpcs
    obtain ⟨Hpl1, Hpl2⟩ := Hpl
    ihave IH : (∃ (k : Nat) (cv : GoInterface), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "cd" ∷ cd_ptr ↦ cv ∗
        "res" ∷ rp ↦ GoInterface.nil ∗ "%Hk" ∷ ⌜k ≤ pcs.length⌝ : IProp GF) $$ [i cd Hres]
    · iexists 0, _
      simp only [named]
      iframe
      ipureintro; omega
    wp_for IH
    have hlen : sint.Z d.copts'.PerRPCCredentials'.len = (pcs.length : Int) := by
      rw [Hpl1]; word
    have hkZ : sint.Z (W64 (k : Int)) = (k : Int) := by word
    rw [hlen, hkZ]
    by_cases hlt : (k : Int) < pcs.length
    · simp only [hlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      rw [hkZ, hlen, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hlt⟩)]
      obtain ⟨pc, hpc⟩ : ∃ pc, pcs[k]? = some pc :=
        ⟨pcs[k]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      wp_apply (wp_load_slice_index (V := GoInterface) d.copts'.PerRPCCredentials' (k : Int) pcs
        DFrac.discard pc (by omega)) $$ [$Hpcs] as -
      · ipureintro; simpa using hpc
      ihave Hpk := BigSepL.bigSepL_lookup (Φ := fun _ pc => pcRtsOk (GF := GF) pc) hpc $$ Hoks
      iunfold pcRtsOk at Hpk
      icases Hpk with ⟨%ip, %Hip, #Hrts⟩
      subst Hip
      wp_auto
      wp_apply Hrts
      iintro %b
      wp_if_destruct
      · try wp_auto
        wp_for_post
        iframe
        iexists k + 1, GoInterface.ok ip
        simp only [named]
        rw [show W64 ((k + 1 : Nat) : Int) = W64 (k : Int) + W64 1 by word]
        iframe
        ipureintro; omega
      · -- it requires transport security: `errTransportCredentialsMissing`
        try wp_auto
        iapply wp_for_post_return
        wp_auto
        iapply HΦ
        iframe
        ipureintro
        constructor
        · intro h
          simp [interface.mkOk] at h
        · intro _ hp
          subst hp
          simp at hlt
          omega
    · simp only [hlt, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      iframe
      ipureintro
      constructor
      · intro _ h
        simp [interface.mkOk] at h
      · intro _ _; rfl

end proof

end EtcdGrove
end Perennial
