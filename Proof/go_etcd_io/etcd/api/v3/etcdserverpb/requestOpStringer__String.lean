/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/requestOpStringer__String.lean`: by the operation's member.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.requestOpStringer__String
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RedactLemmas
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggablePutRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__String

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

/-- `NewLoggableTxnRequest(r)` allocates the stringer. -/
private theorem newTxnStringer (r : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb }}
      (App (Val (@! etcdserverpb.NewLoggableTxnRequest)) (Val #r))
    {{ (p : Loc), RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.txnRequestStringer.ty) #p);
        p ↦□ etcdserverpb.txnRequestStringer.mk r }} := by
  wp_start as -
  wp_auto
  wp_alloc p as Hp
  ipersist Hp
  wp_auto
  iapply HΦ $$ Hp

theorem requestOpStringer.String.wp_proof
    (wp_NewLoggablePutRequest : NewLoggablePutRequest.spec (GF := GF) (hG := hG))
    (wp_putString : loggablePutRequest.String.spec (GF := GF) (hG := hG))
    (wp_opString : RequestOp.String.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    requestOpStringer.String.spec (GF := GF) (hG := hG) := by
  intro R hR wp_txnString p op k
  wp_start as ⟨#Hp, #Hro, %Hk⟩
  iunfold RequestOp.redactWith at Hro
  icases Hro with ⟨%Hop, %u, #Hu, #HO⟩
  iStructNamed Hp
  wp_auto
  icases HO with (⟨%w, %q, %c, %hu, #W, #Q, %Hc⟩ | ⟨%w, %q, %c, %hu, #W, #Q, %Hc⟩ | ⟨%hu, #Q⟩)
  · subst hu
    wp_auto
    wp_apply wp_NewLoggablePutRequest $$ [$Hpkg $Q] as %l #Hl
    try wp_auto
    wp_apply wp_putString $$ [$Hpkg $Hl] as %s %Hs
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply (Sprintf_str1 wp_Sprintf go!"request_put:<%s>" go!"request_put:<" go!">" (by rfl) (by decide) (by decide)) $$ [$Hsl] as %r %Hr
    try wp_auto
    iapply HΦ
    ipureintro
    simp only [List.length_cons, List.length_nil] at Hr
    omega
  · subst hu
    wp_auto
    wp_apply newTxnStringer $$ [$Hpkg] as %l #Hl
    try wp_auto
    wp_apply (wp_txnString l q c) $$ [$Hpkg $Hl $Q] as %s %Hs
    · ipureintro; omega
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply (Sprintf_str1 wp_Sprintf go!"request_txn:<%s>" go!"request_txn:<" go!">" (by rfl) (by decide) (by decide)) $$ [$Hsl] as %r %Hr
    try wp_auto
    iapply HΦ
    ipureintro
    simp only [List.length_cons, List.length_nil] at Hr
    omega
  · rcases hu with hu | ⟨w, hu⟩ | ⟨w, hu⟩
    all_goals
      subst hu
      wp_auto
      wp_apply (wp_opString op (some k)) $$ [$Hpkg $Q] as %s %Hs
      try wp_auto
      iapply HΦ
      ipureintro
      exact Hs k rfl

end proof

end EtcdGrove
end Perennial
