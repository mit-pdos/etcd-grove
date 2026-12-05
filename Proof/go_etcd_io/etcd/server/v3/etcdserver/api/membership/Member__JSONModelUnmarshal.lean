/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/Member__JSONModelUnmarshal.lean`
(jsongen's generated code): `jsoncodec.Valid` (an error if not valid), then `jdec_Member` on the struct
split field by field (`membership.memOwnT`) with the error slot `err` (`membership.errOwn`), reassembled
after (as `ConfigChangeContext__JSONModelUnmarshal.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__JSONModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jdec_Member
public import Net.Spec.models_lab.jsoncodec.Valid

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.server.v3.etcdserver.api in
theorem membership.Member.JSONModelUnmarshal.wp_proof
    (wp_Valid : models_lab.jsoncodec.Valid.spec (GF := GF) (hG := hG))
    (wp_jdec : membership.jdec_Member.spec (GF := GF) (hG := hG)) :
    membership.Member.JSONModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro jr data dq bs p v hpu hcu hns
  obtain ⟨vid, ⟨vpu, vlrn⟩, ⟨vnm, vcu⟩⟩ := v
  simp only at hpu hcu
  subst hpu hcu
  wp_start as ⟨Hd, Hp⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  wp_auto
  wp_apply (wp_Valid data dq bs) $$ Hd as Hd
  by_cases hv : membership.memValid bs
  case neg =>
    have hv' : ¬ models_lab.jsoncodec.validL bs := hv
    erw [decide_eq_false hv']
    try wp_auto
    wp_alloc x as Hx
    try wp_auto
    iapply HΦ
    iframe Hd
    ileft
    iframe Hp
    ipureintro; exact ⟨hv, by simp [interface.mkOk]⟩
  have hv' : models_lab.jsoncodec.validL bs := hv
  erw [decide_eq_true hv']
  try wp_auto
  iStructNamed Hp
  ihave %HnnR := typedPointsto_not_null _ _ _ $$ RaftAttributes
  ihave %HnnA := typedPointsto_not_null _ _ _ $$ Attributes
  iStructNamed RaftAttributes
  iStructNamed Attributes
  wp_if_destruct
  · first | exact absurd rfl Hnn | exact absurd Hif Hnn
  try wp_auto
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp (hns hv)
  obtain ⟨k, hdm⟩ := membership.memRunT_eq hst
  wp_apply (wp_jdec data dq bs (W64 0) p err_ptr
      (membership.memSt0 (membership.memberM0 ⟨vid, ⟨slice.nil, vlrn⟩, ⟨vnm, slice.nil⟩⟩)) st k
      (by simpa using hdm))
    $$ [$Hpkg $Hd ID PeerURLs IsLearner Name ClientURLs err] as ⟨Hd, Hown, He⟩
  · isplitl [ID PeerURLs IsLearner Name ClientURLs]
    · iunfold membership.memOwnT
      iexists slice.nil, slice.nil
      simp only [membership.memberM0, membership.memSt0]
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSlice_nil
      ipureintro; simp
    · iunfold membership.errOwn
      iexists _
      iframe
      ipureintro; simp [membership.memSt0]
  iunfold membership.memOwnT at Hown
  icases Hown with ⟨%sp, %sc, HID, HPU, HLRN, HNM, HCU, Hps, Hcs, %Hnil⟩
  iunfold membership.errOwn at He
  icases He with ⟨%ev, He, %Hev⟩
  try wp_auto
  iapply HΦ
  iframe Hd
  iright
  isplitr
  · ipureintro; exact hv
  iexists st
  isplitr
  · ipureintro; exact ⟨hst, Hev⟩
  iunfold membership.memDecPostT
  iexists ⟨st.m.id, ⟨sp, st.m.isLearner⟩, ⟨st.m.name, sc⟩⟩
  iframe Hps Hcs
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe HID
    isplitl [HPU HLRN]
    · iapply typedPointsto_combine _ _ _ HnnR
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    · isplitl
      · iapply typedPointsto_combine _ _ _ HnnA
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      · itrivial
  ipureintro
  refine ⟨rfl, rfl, rfl, Hnil.1.mp, Hnil.2, fun hf hsp => ?_⟩
  have := Hnil.1.mpr hsp
  rw [hf] at this; cases this

end proof

end EtcdGrove
end Perennial
