/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/Event__PbModelUnmarshal.lean` (#37 S4.3 batch G; `PutResponse`'s, the enum `Type` added): the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`eventDecodeC_valid`), so the decoded message, its sub-messages frozen (`eventDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelDecode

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

theorem mvccpb.Event.PbModelUnmarshal.wp_proof
    (wp_Decode : mvccpb.Event.PbModelDecode.spec (GF := GF) (hG := hG)) :
    mvccpb.Event.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold eventAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : eventDecSt (GF := GF) l eventEmpty $$ [Hl]
  · unfold eventDecSt
    iexists _
    iframe Hl
    simp only [eventEmpty, optKvDec, optKvDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l eventEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : eventDecodeInto eventEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show eventDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply eventDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : eventUfValid c' := eventDecodeC_valid hd
    imod (eventDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show eventDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial
