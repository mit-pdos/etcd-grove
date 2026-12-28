/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__PbModelTextFields.lean`: the member's cases.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelTextFields
public import Net.Proof.models_lab.pbtext.WireLemmas
public import Net.Spec.models_lab.pbtext.Encoder__WriteName
public import Net.Spec.models_lab.pbtext.Encoder__StartMessage
public import Net.Spec.models_lab.pbtext.Encoder__EndMessage
public import Net.Spec.models_lab.pbtext.Encoder__WriteUnknown
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelTextFields
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelTextFields
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelTextFields

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem RequestOp.PbModelTextFields.wp_proof
    (wp_WriteName : models_lab.pbtext.Encoder.WriteName.spec (GF := GF) (hG := hG))
    (wp_StartMessage : models_lab.pbtext.Encoder.StartMessage.spec (GF := GF) (hG := hG))
    (wp_EndMessage : models_lab.pbtext.Encoder.EndMessage.spec (GF := GF) (hG := hG))
    (wp_WriteUnknown : models_lab.pbtext.Encoder.WriteUnknown.spec (GF := GF) (hG := hG))
    (wp_RangeRequest : RangeRequest.PbModelTextFields.spec (GF := GF) (hG := hG))
    (wp_PutRequest : PutRequest.PbModelTextFields.spec (GF := GF) (hG := hG))
    (wp_DeleteRangeRequest : DeleteRangeRequest.PbModelTextFields.spec (GF := GF) (hG := hG)) :
    RequestOp.PbModelTextFields.spec (GF := GF) (hG := hG) := by
  intro T _ wp_T l e n k
  -- the two members whose length is not said
  have hPut : ∀ (l e : Loc) (n : Nat),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ PutRequest.textRo l ∗ models_lab.pbtext.ownEncoderN e n }}
        (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelTextFields")) (Val #e))
      {{ (m : Nat), RET #(); models_lab.pbtext.ownEncoderN e m }} := by
    intro l e n
    iintro %Φ ⟨#Hp, #Hl, He⟩ HΦ
    ihave He := models_lab.pbtext.ownEncoder_intro e n $$ He
    wp_apply wp_PutRequest $$ [$Hp $Hl $He] as He
    iunfold models_lab.pbtext.ownEncoder at He
    icases He with ⟨%m, He⟩
    iapply HΦ $$ He
  have hT : ∀ (l e : Loc) (n : Nat),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ T l ∗ models_lab.pbtext.ownEncoderN e n }}
        (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelTextFields")) (Val #e))
      {{ (m : Nat), RET #(); models_lab.pbtext.ownEncoderN e m }} := by
    intro l e n
    iintro %Φ ⟨#Hp, Hl, He⟩ HΦ
    ihave He := models_lab.pbtext.ownEncoder_intro e n $$ He
    wp_apply wp_T $$ [$Hp $Hl $He] as He
    iunfold models_lab.pbtext.ownEncoder at He
    icases He with ⟨%m, He⟩
    iapply HΦ $$ He
  wp_start as ⟨#Hro, He⟩
  iunfold RequestOp.textRoWith at Hro
  icases Hro with ⟨%Hl, %kq, %uf, ⟨%u, #F1, #HO⟩, #HU, %Huf, %Hk⟩
  iunfold EtcdPb.pbUfRo at HU
  icases HU with ⟨%us, #HUc, #HUs⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  iunfold RequestOp.unionRo at HO
  icases HO with (%hu | ⟨%w, %q, %hu, #W, %c, #Q, %Hq⟩ | ⟨%w, %q, %hu, #W, #Q, %Hq⟩ | ⟨%w, %q, %hu, #W, %c, #Q, %Hq⟩ | ⟨%w, %q, %hu, #W, #Q, %Hq⟩)
  all_goals
    subst hu
    repeat any_goals first
      | (wp_apply wp_WriteName $$ [$He] as He)
      | (wp_apply wp_StartMessage $$ [$He] as He)
      | (wp_apply wp_EndMessage $$ [$He] as He)
      | (wp_apply wp_RangeRequest $$ [$Hpkg $Q $He] as He)
      | (wp_apply hPut $$ [$Hpkg $Q $He] as %m He)
      | (wp_apply wp_DeleteRangeRequest $$ [$Hpkg $Q $He] as He)
      | (wp_apply hT $$ [$Hpkg $Q $He] as %m He)
      | (wp_apply (wp_WriteUnknown e _ us DFrac.discard uf Huf) $$ [$He $HUs] as ⟨He, -⟩)
      | wp_auto
      | wp_if_destruct
  all_goals
    iapply HΦ
    isplitl [He]
    · iexact He
    ipureintro
    intro b hb
    obtain ⟨x, hx, hle⟩ := Hk b hb
    first
      | omega
      | (have := Hq x hx; simp only [List.length_cons, List.length_nil]; omega)
      | (rw [Hq] at hx; cases hx)

end proof

end EtcdGrove
end Perennial
