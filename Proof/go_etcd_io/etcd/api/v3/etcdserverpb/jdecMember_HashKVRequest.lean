/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/jdecMember_HashKVRequest.lean` (jsongen's generated
code), over `models.lab/jsoncodec`'s `Int` (its pure form `jInt`), `FoldEq`, `SkipSpace`, `ValueEnd` and
`jsonSetErr`: the exact name `revision`, then under case folding, then the skip. The field's block is
the same code at both tests, so its proof is a macro (`jm_rev`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdecMember_HashKVRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jsonSetErr
public import Net.Spec.models_lab.jsoncodec.FoldEq
public import Net.Spec.models_lab.jsoncodec.SkipSpace
public import Net.Proof.models_lab.jsoncodec.DecBase

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

-- The `Revision` block (`Int`, then `Set`: store, `TypeErr`: `jsonSetErr`).
set_option hygiene false in
local macro "jm_rev" : tactic => `(tactic| (
  cases hu : etcdserverpb.jInt bs (uint.nat i) with
  | none => rw [hu] at hd; cases hd
  | some r =>
    obtain ⟨x, s, k1⟩ := r
    rw [hu] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    try wp_auto
    wp_apply (etcdserverpb.wp_jInt wp_Int b dq bs i x s k1 hu) $$ Hb as Hb
    try wp_auto
    by_cases h0 : s = W64 0
    · rw [decide_eq_true h0]
      try wp_auto
      iapply HΦ
      simp only [if_pos h0, decide_eq_false (show ¬ s = W64 2 by rw [h0]; decide), Bool.or_false]
      iframe
    · rw [decide_eq_false h0]
      try wp_auto
      by_cases h2 : s = W64 2
      · rw [decide_eq_true h2]
        try wp_auto
        wp_apply (wp_jsonSetErr e _) $$ He as He
        try wp_auto
        iapply HΦ
        simp only [if_neg h0, decide_eq_true h2, Bool.or_true]
        iframe
      · rw [decide_eq_false h2]
        try wp_auto
        iapply HΦ
        simp only [if_neg h0, decide_eq_false h2, Bool.or_false]
        iframe))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.api.v3 in
theorem etcdserverpb.jdecMember_HashKVRequest.wp_proof
    (wp_Int : models_lab.jsoncodec.Int.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : models_lab.jsoncodec.ValueEnd.spec (GF := GF) (hG := hG))
    (wp_SkipSpace : models_lab.jsoncodec.SkipSpace.spec (GF := GF) (hG := hG))
    (wp_FoldEq : models_lab.jsoncodec.FoldEq.spec (GF := GF) (hG := hG))
    (wp_jsonSetErr : etcdserverpb.jsonSetErr.spec (GF := GF) (hG := hG)) :
    etcdserverpb.jdecMember_HashKVRequest.spec (GF := GF) (hG := hG) := by
  intro b dq bs i key p e st st' k hd
  wp_start as ⟨Hb, Hrev, He⟩
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  unfold etcdserverpb.hkvMember at hd
  wp_auto
  wp_if_destruct
  · rw [if_pos (Or.inl rfl)] at hd
    jm_rev
  have hk1 : ¬ key = go!"revision" := Hif
  wp_apply (wp_FoldEq key go!"revision") as %r1 %Hr1
  cases r1 with
  | true =>
    have hf : strings.equalFold key go!"revision" := Hr1.mp rfl
    rw [if_pos (Or.inr hf)] at hd
    try wp_auto
    jm_rev
  | false =>
  have hf1 : ¬ strings.equalFold key go!"revision" := fun h => by have := Hr1.mpr h; cases this
  try wp_auto
  rw [if_neg (fun h => h.elim hk1 hf1)] at hd
  split at hd
  case isFalse => cases hd
  rename_i hi
  cases he : dEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
  | none => rw [he] at hd; cases hd
  | some k' =>
    rw [he] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    try wp_auto
    wp_apply (wp_SkipSpace b dq bs i hi) $$ Hb as Hb
    try wp_auto
    have hsk := JsonScan.skipEnd_le bs (uint.nat i) hi
    wp_apply (wp_dEnd wp_ValueEnd b dq bs (W64 (JsonScan.skipEnd bs (uint.nat i) : Int)) _
      (by rw [show uint.nat (W64 (JsonScan.skipEnd bs (uint.nat i) : Int)) =
        JsonScan.skipEnd bs (uint.nat i) by word]; exact he)) $$ Hb as Hb
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
