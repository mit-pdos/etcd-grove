/- The probe handler ignores Encode's error. A failure before Write returns
the untouched writer. The protocol allows the server's default 200. -/
module

public import Spec.github_com.xiang90.probing.NewHandler
public import Spec.github_com.xiang90.probing.HealthEnc
public import Spec.encoding.json.Codec.Encoder__Encode_resp
public import Spec.encoding.json.Codec.NewEncoder
public import Spec.time.NowLoc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode
section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]
variable [encoding.json.EncoderRep GF]

local notation "healthTy" => github_com.xiang90.probing.Health.ty

private abbrev probeCodec : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(∀ o, Ψ o)
    dec := fun _ _ _ => iprop(False) }

theorem probing.NewHandler.wp_proof
    (wp_Now : time.Now.specLoc (GF := GF) (hG := hG))
    (wp_NewEncoder : encoding.json.NewEncoder.spec (GF := GF) (hG := hG))
    (wp_Encode : encoding.json.Encoder.Encode_resp.specReady (GF := GF) (hG := hG))
    (wp_method : probing.Health.JSONModelMarshal.spec (GF := GF) (hG := hG)) :
    probing.NewHandler.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_alloc l as Hl
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact http.handlerRegOk_ptr _ _
  iintro !> %H %a %Rs %pats %pat #Hresp %Hhdr
  iunfold http.handlerFor
  iexists ⟨go.PointerType github_com.xiang90.probing.httpHealth.ty, #l⟩
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd - %Hr - - - Hw Hhd - HRs
  have hroute : http.route pats R.path = some pat := by
    have h := Hr.2
    unfold http.muxRoute at h
    split at h
    · cases h
    · exact h
  wp_method_call
  wp_auto
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  wp_apply wp_Now $$ [] as %t ⟨%loc, #Hloc, %ht⟩
  wp_apply wp_NewEncoder (GoInterface.ok wi) $$ [] as %enc Henc
  have h1 : go.typeSetContains healthTy encoding.json.modelMarshalerPtr.ty = false := by go_type_set
  have h2 : go.typeSetContains healthTy encoding.json.modelMarshaler.ty = true := by go_type_set
  have ready : http.respHdrs (GF := GF) (GoInterface.ok wi) [] ⊢
      http.hdrsReady H (GoInterface.ok wi) a R none := by
    iintro Hhd
    simp only [http.hdrsReady]
    iexists []; iframe Hhd
    ipureintro; exact ⟨Hhdr R hroute, http.respHdrsOk_nil⟩
  wp_apply (wp_Encode probeCodec (fun _ _ => (W64 0, W64 0)) enc _ H wi a R γk none []
      (fun _ => iprop(True)) _ ready) $$ [Hw Hhd Henc] as %err Hret
  · iframe #
    isplitr
    · simp only [encoding.json.marshalVia, interface.mkOk, h1, h2, Bool.false_eq_true,
        ↓reduceIte, encoding.json.marshalAt]
      unfold probeCodec; dsimp only
      iintro %Ψ %Φ' Hk Hpost
      wp_apply (wp_method ⟨true, t⟩ loc ht) $$ [$Hloc] as %s %e Hout
      icases Hout with (⟨%he, %bs, Hs, Hcap⟩ | %he)
      · subst e
        icases Hpost with ⟨Hok, -⟩
        iapply Hok $$ Hs Hcap
        iapply Hk
      · icases Hpost with ⟨-, Hfail⟩
        iapply Hfail $$ %s %e %he
        iapply Hk
    iframe Henc Hw Hhd
    isplitr
    · unfold probeCodec; dsimp only; iintro %o; itrivial
    iintro %bs -
    isplitr
    · imodintro; simp only [Option.getD_none, List.nil_append]; iapply Hresp; ipureintro; exact ⟨Hr.1, hroute⟩
    itrivial
  iframe HRs
  iunfold http.handlerDone
  icases Hret with (⟨-, Hw, Hhd, -⟩ | ⟨%bs, %k, -, Hw, -⟩)
  · iright; iright; iframe Hw Hhd
    isplitr
    · ipureintro; exact isPanic_intoVal _
    isplitr
    · ipureintro; exact Hhdr R hroute
    imodintro; iapply Hresp; ipureintro; exact ⟨Hr.1, hroute⟩
  · ileft; iexists _, _; iexact Hw

end proof
end EtcdGrove
end Perennial
