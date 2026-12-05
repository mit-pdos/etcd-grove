/-
**`membershippb.ClusterVersionSetRequest` meets `PbMarshalFailOk`** (#37, 2026-12-04; `PbMarshalFailOk.lean`, the amended
text): its generated `PbModelAppend` returns `nil` only for a valid UTF-8 `Ver` (`appendOk`, from
`ClusterVersionSetRequest.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The
witness is `clusterVersionSetReqFresh`, the one `pbClusterVersionSetReqC_codecOk` uses, and the two size clauses are proved as there.
`appendOk` is its `marshals` (`utf8Valid c.ver`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterVersionSetRequest
public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelIsInit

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
/-- **`membershippb.ClusterVersionSetRequest`'s generated marshal refuses a content that does not marshal** (see the
file header): `appendOk c` = `Ver` valid UTF-8, the witness `clusterVersionSetReqFresh`. -/
theorem pbClusterVersionSetReqC_marshalFailOk
    (wp_Size : ClusterVersionSetRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : ClusterVersionSetRequest.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : ClusterVersionSetRequest.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbClusterVersionSetReqC (GF := GF)) pbClusterVersionSetReqO := by
  unfold PbMarshalFailOk
  simp only [pbClusterVersionSetReqC_ty, pbClusterVersionSetReqC_roC, pbClusterVersionSetReqC_size]
  refine ⟨fun (c : ClusterVersionSetReqC) => models_lab.pbcodec.utf8Valid c.ver = true, clusterVersionSetReqFresh,
    fun c ha => (pbClusterVersionSetReqC_marshals c).2 ha, fun l c => clusterVersionSetReqFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : ClusterVersionSetReqC)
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
  · intro l (c : ClusterVersionSetReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true), frozen and fresh: the fields of the frozen message, at `□`
  · intro l (c : ClusterVersionSetReqC) b bs _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold clusterVersionSetReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold clusterVersionSetReqCells at Hc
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
  · intro l (c : ClusterVersionSetReqC) b bs _
    dsimp only [pbClusterVersionSetReqO]
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold clusterVersionSetReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold clusterVersionSetReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : clusterVersionSetReqFields (GF := GF) l (DFrac.own 1) c $$ [Ver]
    · unfold clusterVersionSetReqFields; iframe
    wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, Hbuf, Hkp, %Herr⟩
    iapply HΦ
    iunfold clusterVersionSetReqFields at Hf
    icases Hf with Ver
    isplitr [Hbuf Hkp]
    · unfold clusterVersionSetReqOwnAt clusterVersionSetReqOwnV
      iexists (membershippb.ClusterVersionSetRequest.mk st c.ver us (cacheStore (clusterVersionSetReqSize c)))
      isplitl [state Ver HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; rfl
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : ClusterVersionSetReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : ClusterVersionSetReqC)
    dsimp only [pbClusterVersionSetReqO]
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
