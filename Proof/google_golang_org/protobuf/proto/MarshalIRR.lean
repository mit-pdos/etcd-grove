/-
`proto.Marshal` of an `*etcdserverpb.InternalRaftRequest`: `proto.MarshalIRR.spec` from what the translated codec gives
(`proto.MarshalIRR.coreSpec`, `MarshalIRRCore.lean`: the error is a `*pbcodec.Error` with the model's invalid-UTF-8 message;
proved in `MarshalIRRCodec.lean`, passed by the `Link` as `proto.MarshalIRR.core_law_holds`) and `pbcodec`'s translated `Error`
(`models_lab.pbcodec.Error.Error.spec`). The error arm's facts of the error's tree are of that one leaf (etcd-grove#94 pinE,
2026-12-16). An axiom until then, and over the axiom `proto.MarshalIRR.coreOk` until 2026-12-23 (#91).
-/
module

public import Proof.google_golang_org.protobuf.proto.MarshalIRRCore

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem proto.MarshalIRR.wp_proof [_root_.Perennial.errors.Assumptions]
    (hcore : proto.MarshalIRR.coreSpec (GF := GF) (hG := hG))
    (wp_Error : models_lab.pbcodec.Error.Error.spec (GF := GF) (hG := hG)) :
    proto.MarshalIRR.spec (GF := GF) (hG := hG) := by
  intro p c rq hr hrq hdepth hsz
  iintro %Φ ⟨Hp, Hctx, Hc⟩ HΦ
  iapply (hcore p c rq hr hrq hdepth hsz) $$ [$Hp $Hctx $Hc]
  inext
  iintro %d %err Hor
  iapply HΦ
  icases Hor with (Hok | ⟨%Hu, %l, %Herr, #Hl, #Hc, #Hd⟩)
  · ileft; iexact Hok
  iright
  subst Herr
  obtain ⟨hleaf, hplain⟩ := proto.pbcodecError_leaf l
  -- `Error()` returns `"proto: " ++ proto.utf8ErrMsg`, on every call
  ihave #HE : (iprop(□ ∀ Φ : val → IProp GF,
      ▷ Φ #((go!"proto: " : GoString) ++ proto.utf8ErrMsg) -∗
      WP (App (Val #(methods (go.GoType.PointerType models_lab.pbcodec.Error.ty) go!"Error" #l))
        (Val #())) {{ Φ }}) : IProp GF) $$ []
  · iintro !> %Φ HΦ'
    iapply wp_Error l _ $$ Hl
    inext
    iintro -
    iexact HΦ'
  ihave #Hm : errMsgOk (GF := GF) ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #l⟩ $$ []
  · iunfold errMsgOk
    iexists _
    iexact HE
  isplitr
  · ipureintro
    refine ⟨fun h => ?_, Hu⟩
    simp [interface.mkOk] at h
  isplitr
  · iapply applyErrIs_leaf _ hleaf $$ Hm
  isplitr
  · iapply proto.notCtxTree_ptrLeaf _ hleaf hplain
    isplitr
    · iexact Hm
    isplitr
    · iexact Hc
    · iexact Hd
  isplitr
  · ipureintro
    right
    refine ⟨_, l, rfl, ?_⟩
    unfold models_lab.pbcodec.Error.ty _root_.Perennial.errors.errorString.ty
    nofun
  · iunfold v3rpc.errMsgP
    iexists ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #l⟩
    isplitr
    · ipureintro; rfl
    iintro %Φ !> - HΦ'
    iapply HE
    inext
    iapply HΦ'
    ipureintro
    right
    exact ⟨go!" " ++ proto.utf8ErrMsg, by simp⟩

end proof

end EtcdGrove
end Perennial
