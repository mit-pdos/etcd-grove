/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`reqOpDecodeC_valid`), so the decoded message, its sub-messages frozen (`reqOpDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh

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

theorem RequestOp.PbModelUnmarshal.wp_proof
    (wp_Decode : RequestOp.PbModelDecode.spec (GF := GF) (hG := hG)) :
    RequestOp.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold reqOpAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst := reqOpDecSt_zero l $$ Hl
  wp_apply (wp_Decode l reqOpEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : reqOpDecodeD (uint.nat (W64 10000)) reqOpEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show reqOpDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply reqOpDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : reqOpUfOk c' := reqOpDecodeC_valid hd
    imod (reqOpDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show reqOpDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial
