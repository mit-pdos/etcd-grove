/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchCreateRequest__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`watchCreateReqDecodeC_uf`), so the decoded message is the owned one (`watchCreateReqDecSt_own`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem WatchCreateRequest.PbModelUnmarshal.wp_proof
    (wp_Decode : WatchCreateRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    WatchCreateRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold watchCreateReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  ihave %Hlen0 := ownSlice_len _ _ _ $$ Hb
  wp_auto
  ihave Hst : watchCreateReqDecSt (GF := GF) l watchCreateReqEmpty $$ [Hl]
  · unfold watchCreateReqDecSt
    iexists _
    iframe Hl
    simp only [watchCreateReqEmpty]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l watchCreateReqEmpty b dq bs (W64 10000)
    (by simp only [watchCreateReqFLen, watchCreateReqEmpty, List.length_nil, Nat.zero_add]; rw [Hlen0.1]; word)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : watchCreateReqDecodeInto watchCreateReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show watchCreateReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply watchCreateReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire watchCreateReqSchema c'.uf := watchCreateReqDecodeC_uf hd
    wp_auto
    iapply HΦ
    rw [show watchCreateReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply watchCreateReqDecSt_own l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial
