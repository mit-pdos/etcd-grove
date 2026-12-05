/-
**`etcdserverpb.AuthenticateRequest` meets `PbMarshalFailOk`** (#37, 2026-12-04; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only when `Name` and `Password` are valid UTF-8 (`appendOk` = `authenticateReqStrOk`, its
`marshals`; from `AuthenticateRequest.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant
`true`. The witness is `authenticateReqFresh`, the one `pbAuthenticateReqC_codecOk` uses, and the two size clauses are proved
as there (`wrapperspb.StringValue`'s instance, with two strings).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelIsInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthenticateRequest`'s generated marshal refuses a content that does not marshal** (see the file
header): `appendOk c` = `authenticateReqStrOk c`, the witness `authenticateReqFresh`. -/
theorem pbAuthenticateReqC_marshalFailOk
    (wp_Size : AuthenticateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : AuthenticateRequest.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : AuthenticateRequest.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbAuthenticateReqC (GF := GF)) pbAuthenticateReqO := by
  unfold PbMarshalFailOk
  simp only [pbAuthenticateReqC_ty, pbAuthenticateReqC_roC, pbAuthenticateReqC_size]
  refine ⟨fun (c : AuthenticateReqC) => authenticateReqStrOk c, authenticateReqFresh,
    fun c ha => ha, fun l c => authenticateReqFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthenticateReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn (Or.inl rfl)
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthenticateReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true), frozen and fresh: the fields of the frozen message, at `□`
  · intro l (c : AuthenticateReqC) b bs _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold authenticateReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authenticateReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hbuf, Hkp, %Herr⟩
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true), owned and fresh: its struct split into its fields, then put back
  · intro l (c : AuthenticateReqC) b bs _
    dsimp only [pbAuthenticateReqO]
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authenticateReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authenticateReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, us, S⟩
    simp only at hX1 hX2 Hsc
    subst hX1 hX2 Hsc
    iStructNamed Hl
    ihave Hf : authenticateReqFields (GF := GF) l (DFrac.own 1) c $$ [Name Password]
    · unfold authenticateReqFields; iframe
    wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, Hbuf, Hkp, %Herr⟩
    iapply HΦ
    iunfold authenticateReqFields at Hf
    icases Hf with ⟨Name, Password⟩
    isplitr [Hbuf Hkp]
    · unfold authenticateReqOwnAt authenticateReqOwnV
      iexists (etcdserverpb.AuthenticateRequest.mk st c.name c.password us (cacheStore (authenticateReqSize c)))
      isplitl [state Name Password HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, Huf⟩
      ipureintro; rfl
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : AuthenticateReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : AuthenticateReqC)
    dsimp only [pbAuthenticateReqO]
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
