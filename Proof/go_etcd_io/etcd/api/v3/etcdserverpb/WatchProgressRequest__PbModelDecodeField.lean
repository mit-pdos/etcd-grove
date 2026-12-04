/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchProgressRequest__PbModelDecodeField.lean`: every record is skipped and kept in the unknown
fields (the type has no field).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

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
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem WatchProgressRequest.PbModelDecodeField.wp_proof
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    WatchProgressRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp
  wp_start as ⟨Hst, Hb⟩
  iunfold watchProgressReqDecSt at Hst
  icases Hst with ⟨%sv, Hl, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  wp_auto
  -- every record: skipped, kept in the unknown fields
  wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
  have hU := watchProgressReqStep_unknown c N T bs
  rw [hN, hT] at Hr
  cases hsk : EtcdGrove.Wire.skipE 10001 N T bs with
  | none =>
    rw [hsk] at Hr; subst Hr
    wp_auto
    iapply HΦ
    rw [hU, hsk]
    simp only [Option.map_none]
    iframe Hb
    isplitr
    · ipureintro; trivial
    iexists c
    unfold watchProgressReqDecSt
    iexists sv
    iframe
  | some r =>
    rw [hsk] at Hr
    obtain ⟨rfl, hk⟩ := Hr
    wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
    try rw [hN]
    try rw [hT]
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
    ihave %Hbl := ownSlice_len _ _ _ $$ Hb
    have hks : sint.nat k = bs.length - r.length := by word
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
    icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
    wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
    ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
    · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
      iframe
    iapply HΦ
    rw [hU, hsk]
    simp only [Option.map_some]
    iframe Hb
    isplitr
    · ipureintro; simp [hk]
    unfold watchProgressReqDecSt
    subst N T
    iexists _
    iframe Hl
    rw [hks]
    simp only
    iframe

end proof

end EtcdGrove
end Perennial
