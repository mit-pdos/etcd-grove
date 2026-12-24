/- Preserve the mutable transaction tree for the proxy's cache processing.
These are the generated methods' ordinary contracts up to the freeze step. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnDecoderLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

abbrev TxnRequest.PbModelUnmarshal.specProxy : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ txnReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match txnReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          txnReqAny l
      | some t => ⌜err = GoInterface.nil⌝ ∗ txnReqDecSt l t }}

abbrev TxnRequest.PbModelClone.specProxy : Prop :=
  ∀ (l : Loc) (t : TxnReqC),
  {{ (⌜l = null⌝ ∨ txnReqRoC (GF := GF) l t) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l'⌝ ∗
        txnReqDecSt l' t }}

variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem TxnRequest.PbModelUnmarshal.wp_proofProxy :
    TxnRequest.PbModelUnmarshal.specProxy (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold txnReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst := txnReqDecSt_zero l $$ Hl
  wp_apply (TxnRequest.wp_PbModelDecode l txnReqEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : txnReqDecodeD (uint.nat (W64 10000)) txnReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show txnReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply txnReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    wp_auto
    iapply HΦ
    rw [show txnReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

theorem TxnRequest.PbModelClone.wp_proofProxy :
    TxnRequest.PbModelClone.specProxy (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave Hst := txnReqDecSt_zero «$r0_ptr» $$ «$r0»
  wp_apply +noauto (TxnRequest.wp_PbModelMergeFrom «$r0_ptr» txnReqEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), txnReqMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iexact Hst

end Perennial.EtcdGrove.grpcproxy
