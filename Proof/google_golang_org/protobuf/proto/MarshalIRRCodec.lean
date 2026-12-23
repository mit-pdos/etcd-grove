/-
**`proto.MarshalIRR.coreSpec` proved** (#91, landing B, 2026-12-23) from the translated codec (the protobuf model's `Marshal` and
the generated methods). The statement is `MarshalIRRCore.lean`'s; until 2026-12-23 it was the axiom `proto.MarshalIRR.coreOk`,
without the premises `irrSize c < 2 ^ 48` and `isPkgInit context`.

Two arms, with nothing between them: a request with a string that is not valid UTF-8 (`irrRefused`) returns the error
(`proto.MarshalPbErr.spec`), and any other marshals, its transaction being within the depth premise
(`irrStrOk_of_not_refused`; `proto.MarshalPb.spec`). The success arm's facts of the bytes are `apply.irrEnc_post`.
Closed in `MarshalIRRCodecLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.MarshalIRRCore
public import Proof.google_golang_org.protobuf.proto.PbUtf8ErrCtx
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalPbErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrMarshalC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [_root_.Perennial.context.Assumptions]

/-- **A marshalling request's bytes** (the success arm): `proto.Marshal` of a frozen request that marshals, encoded below
`2^48` bytes. -/
theorem proto.MarshalIRR.wp_ok (wp_Marshal : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hcod : PbCodecOk (pbIrrC (GF := GF))) (p : Loc) (c : IrrC) (hr : apply.irrRepr c) (hm : irrStrOk c)
    (hs : irrSize c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ irrRoC p c }}
      (App (Val (@! google_golang_org.protobuf.proto.Marshal))
        (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #p)))
    {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
        ∃ (bs : List w8), d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
          ⌜apply.irrDecode bs = some (apply.irrOfC c) ∧ ((apply.irrOfC c).header ≠ none → bs ≠ []) ∧
            apply.irrPutsLe bs.length (apply.irrOfC c)⌝ }} := by
  iintro %Φ ⟨#Hp, #Hro⟩ HΦ
  ihave %hu := irrRoC_valid p c $$ Hro
  have hw := wp_Marshal (pbIrrC (GF := GF)) hcod p c hm hs
  simp only [pbIrrC_ty, pbIrrC_roC, pbEncC_pbIrrC] at hw
  iapply hw $$ [$Hp $Hro]
  inext
  iintro %d ⟨Hd, Hcap, -⟩
  iapply HΦ
  iexists irrEnc c
  iframe Hd Hcap
  ipureintro
  exact apply.irrEnc_post hr hu hm (by omega)

/-- See the file header. -/
theorem proto.MarshalIRR.coreOk_of_codec (wp_Marshal : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (wp_MarshalErr : proto.MarshalPbErr.spec (GF := GF) (hG := hG)) (hcod : PbCodecOk (pbIrrC (GF := GF)))
    (herr : PbMarshalErrOk (pbIrrC (GF := GF)) irrRefused) :
    proto.MarshalIRR.coreSpec (GF := GF) (hG := hG) := by
  intro p c rq hr hrq hd hs
  subst hrq
  iintro %Φ ⟨#Hp, #Hctx, #Hro⟩ HΦ
  by_cases href : irrRefused c
  · have hw := wp_MarshalErr (pbIrrC (GF := GF)) hcod irrRefused herr p c href hs
    simp only [pbIrrC_ty, pbIrrC_roC] at hw
    iapply hw $$ [$Hp $Hro]
    inext
    iintro %d %err #He
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact apply.irrRefused_not_utf8Ok href
    iunfold pbUtf8Err at He
    icases He with ⟨%l, %hl, #Hl⟩
    subst hl
    iexists l
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hl
    iapply pbUtf8Err_notCtx l $$ Hctx
  · have hm := irrStrOk_of_not_refused (apply.irrTxnDepthOk_of_model hr hd) href
    iapply (proto.MarshalIRR.wp_ok wp_Marshal hcod p c hr hm hs) $$ [$Hp $Hro]
    inext
    iintro %d Hd
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexact Hd

end proof

end EtcdGrove
end Perennial
