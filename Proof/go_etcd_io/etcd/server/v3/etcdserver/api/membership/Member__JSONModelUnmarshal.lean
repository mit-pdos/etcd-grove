/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/Member__JSONModelUnmarshal.lean`
(jsongen's generated code): `jsoncodec.Valid`, then `jdec_Member` on the struct split field by field
(`membership.memOwn`), reassembled after (as `ConfigChangeContext__JSONModelUnmarshal.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__JSONModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jdec_Member
public import Net.Spec.models_lab.jsoncodec.Valid
public import Net.Proof.models_lab.jsoncodec.DecPlain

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
  intro jr data dq bs p v m hpu hcu hdec
  obtain ⟨hscan, ms, r, hnd, hobj, hfold, hrm⟩ := membership.memDecode_some hdec
  subst hrm
  obtain ⟨vid, ⟨vpu, vlrn⟩, ⟨vnm, vcu⟩⟩ := v
  simp only at hpu hcu
  subst hpu hcu
  wp_start as ⟨Hd, Hp⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  wp_auto
  wp_apply (models_lab.jsoncodec.Valid.spec_ok wp_Valid data dq bs hscan) $$ Hd as Hd
  try wp_auto
  iStructNamed Hp
  ihave %HnnR := typedPointsto_not_null _ _ _ $$ RaftAttributes
  ihave %HnnA := typedPointsto_not_null _ _ _ $$ Attributes
  iStructNamed RaftAttributes
  iStructNamed Attributes
  wp_if_destruct
  · exact absurd rfl Hnn
  try wp_auto
  wp_apply (wp_jdec data dq bs (W64 0) p _ ms ⟨membership.memberM0 ⟨vid, ⟨slice.nil, vlrn⟩, ⟨vnm, slice.nil⟩⟩, false⟩ r [] [] hnd
      (fun _ _ h => List.not_mem_nil h) hfold (by simp [hobj]))
    $$ [$Hd ID PeerURLs IsLearner Name ClientURLs] as ⟨Hd, %seen', Hown⟩
  · iunfold membership.memOwn
    iexists slice.nil, slice.nil
    simp only [membership.memberM0]
    iframe
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSlice_nil
    ipureintro; exact ⟨fun _ => trivial, fun _ => trivial⟩
  iunfold membership.memOwn at Hown
  icases Hown with ⟨%sp, %sc, HID, HPU, HLRN, HNM, HCU, Hps, Hcs, -⟩
  try wp_auto
  iapply HΦ
  iframe Hd
  iunfold membership.memDecPost
  iexists ⟨r.m.id, ⟨sp, r.m.isLearner⟩, ⟨r.m.name, sc⟩⟩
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
  ipureintro; exact ⟨rfl, rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
