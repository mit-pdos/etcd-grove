/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/User__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`authUserDecodeC_valid`), so the message is the decoded object.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelDecode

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
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]

set_option goose.wp.extras true

theorem User.PbModelUnmarshal.wp_proof
    (wp_Decode : User.PbModelDecode.spec (GF := GF) (hG := hG)) :
    User.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold authUserAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : authUserDecSt (GF := GF) l authUserEmpty $$ [Hl]
  · iapply authUserDecSt_empty; iexact Hl
  wp_apply (wp_Decode l authUserEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : authUserDecodeInto authUserEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show authUserDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply authUserDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : authUserUfValid c' := (authUserDecodeC_valid hd).1
    wp_auto
    iapply HΦ
    rw [show authUserDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    unfold authUserDecC
    iframe Hst
    ipureintro; exact huf

end proof

end EtcdGrove
end Perennial
