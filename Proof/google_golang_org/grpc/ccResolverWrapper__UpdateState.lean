/-
The proof of `grpc.ccResolverWrapper.UpdateState`
(`Spec/google_golang_org/grpc/ccResolverWrapper__UpdateState.lean`).
-/
module

public import Spec.google_golang_org.grpc.ccResolverWrapper__UpdateState
public import Spec.google_golang_org.grpc.ccResolverWrapper__update
public import Perennial.Spec.errors.New

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [π : NetProtoGS]

theorem grpc.ccResolverWrapper.UpdateState.wp_proof
    (wp_update : grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG)) :
    grpc.ccResolverWrapper.UpdateState.spec (GF := GF) (hG := hG) := by
  intro ccr cc addrs st
  wp_start as ⟨Hccr, #Hdok, #Hst⟩
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  iunfold grpcStateOk at Hst
  icases Hst with ⟨%ads, %es, #Hads, %Hin, #Hes, #Heps, #Hsc⟩
  wp_auto
  iStructNamedPrefix s "s"
  iunfold grpcScOk at Hsc
  icases Hsc with (%Hnil | ⟨%sc, %js, #Hp, #Hscv, %Hjs⟩)
  all_goals first
    | (rw [Hnil]; wp_auto)
    | (icases typedPointsto_not_null_dup _ _ _ $$ Hp with ⟨-, %Hpnn⟩
       wp_if_destruct
       · exact absurd Hif Hpnn
       iStructNamedPrefix Hp "p"
       wp_auto)
  all_goals
    ihave Hnil0 := ownSlice_nil (V := google_golang_org.grpc.resolver.Address) (GF := GF) (DFrac.own 1)
    ihave Hcap0 := ownSliceCap_nil (V := google_golang_org.grpc.resolver.Address) (GF := GF)
    wp_apply wp_slice_append slice.nil [] st.Addresses' ads DFrac.discard $$ [$Hnil0 $Hcap0 $Hads] as %sl0 ⟨Hsl0, Hcap0, -⟩
    try wp_auto
    ihave %Hles := ownSlice_len _ _ _ $$ Hes
    ihave IH : iprop(∃ (n : w64) (ev : google_golang_org.grpc.resolver.Endpoint) (slc : GoSlice)
        (acc : List google_golang_org.grpc.resolver.Address),
        "i" ∷ i_ptr ↦ n ∗ "ep" ∷ ep_ptr ↦ ev ∗ "addrs" ∷ addrs_ptr ↦ slc ∗ "Hsl0" ∷ slc ↦* acc ∗
        "Hcap0" ∷ ownSliceCap google_golang_org.grpc.resolver.Address slc (DFrac.own 1) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ es.length ∧ ∀ a ∈ acc, grpcAddrIn addrs a⌝)
        $$ [i ep addrs Hsl0 Hcap0]
    · iexists W64 0, _, sl0, ([] ++ ads)
      simp only [named]
      iframe
      ipureintro
      exact ⟨by decide, by simp, by simpa using Hin⟩
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.nat n < es.length := by word
      obtain ⟨e, He⟩ : ∃ e, es[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z st.Endpoints'.len := ⟨Hn.1, by word⟩
      rw [ite_eq_left Hbnd]
      wp_apply wp_load_slice_index st.Endpoints' (sint.Z n) _ DFrac.discard e Hn.1 $$ [$Hes] as -
      · ipureintro; rw [show (sint.Z n).toNat = sint.nat n by rfl]; exact He
      ihave Hep := BigSepL.bigSepL_lookup He $$ Heps
      icases Hep with ⟨%ads', #Hea, %Hea_in⟩
      try wp_auto
      wp_apply wp_slice_append slc acc e.Addresses' ads' DFrac.discard $$ [$Hsl0 $Hcap0 $Hea] as %sl' ⟨Hsl0, Hcap0, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists n + W64 1, e, sl', acc ++ ads'
      simp only [named]
      iframe
      ipureintro
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      rw [hn1]
      refine ⟨by word, by omega, ?_⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact Hn.2.2 a ha
      · exact Hea_in a ha
    · wp_if_destruct
      · wp_apply wp_New as %e ⟨%_, #_⟩
        try wp_auto
        wp_apply wp_update $$ [$Hccr $Hdok $Hsl0] as Hsl0
        · ipureintro; exact Hn.2.2
        try wp_auto
        iapply HΦ; itrivial
      · try wp_auto
        wp_apply wp_update $$ [$Hccr $Hdok $Hsl0] as Hsl0
        · ipureintro; exact Hn.2.2
        try wp_auto
        iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
