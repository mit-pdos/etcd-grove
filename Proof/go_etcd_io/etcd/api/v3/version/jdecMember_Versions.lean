/-
Proof of `Spec/go_etcd_io/etcd/api/v3/version/jdecMember_Versions.lean` (jsongen's generated code), over
`models.lab/jsoncodec`'s `String` (its pure form `jStr`), `FoldEq`, `SkipSpace`, `ValueEnd` and `jsonSetErr`: the
three exact field names, then the three under case folding, then the skip. A field's block is the same code at
every test, so its proof is a macro (`jm_str`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.version.jdecMember_Versions
public import Spec.go_etcd_io.etcd.api.v3.version.jsonSetErr
public import Net.Spec.models_lab.jsoncodec.FoldEq
public import Net.Spec.models_lab.jsoncodec.SkipSpace
public import Net.Proof.models_lab.jsoncodec.DecBase

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

-- A string field's block (`String`, then `Set`: store, `TypeErr`: `jsonSetErr`).
set_option hygiene false in
local macro "jm_str" : tactic => `(tactic| (
  unfold version.verS at hd
  cases hu : version.jStr bs (uint.nat i) with
  | none => rw [hu] at hd; cases hd
  | some r =>
    obtain ⟨x, s, k1⟩ := r
    rw [hu] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    try wp_auto
    wp_apply (version.wp_jStr wp_String b dq bs i x s k1 hu) $$ Hb as Hb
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
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.api.v3 in
theorem version.jdecMember_Versions.wp_proof
    (wp_String : models_lab.jsoncodec.String.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : models_lab.jsoncodec.ValueEnd.spec (GF := GF) (hG := hG))
    (wp_SkipSpace : models_lab.jsoncodec.SkipSpace.spec (GF := GF) (hG := hG))
    (wp_FoldEq : models_lab.jsoncodec.FoldEq.spec (GF := GF) (hG := hG))
    (wp_jsonSetErr : version.jsonSetErr.spec (GF := GF) (hG := hG)) :
    version.jdecMember_Versions.spec (GF := GF) (hG := hG) := by
  intro b dq bs i key p e st st' k hd
  wp_start as ⟨Hb, Hp, He⟩
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  unfold version.verMember at hd
  wp_auto
  wp_if_destruct
  · rw [if_pos rfl] at hd
    jm_str
  have hk1 : ¬ key = go!"etcdserver" := Hif
  rw [if_neg hk1] at hd
  wp_if_destruct
  · rw [if_pos rfl] at hd
    jm_str
  have hk2 : ¬ key = go!"etcdcluster" := Hif
  rw [if_neg hk2] at hd
  wp_if_destruct
  · rw [if_pos rfl] at hd
    jm_str
  have hk3 : ¬ key = go!"storage" := Hif
  rw [if_neg hk3] at hd
  wp_apply (wp_FoldEq key go!"etcdserver") as %r1 %Hr1
  cases r1 with
  | true =>
    rw [if_pos (Hr1.mp rfl)] at hd
    try wp_auto
    jm_str
  | false =>
  rw [if_neg (fun h => by have := Hr1.mpr h; cases this)] at hd
  try wp_auto
  wp_apply (wp_FoldEq key go!"etcdcluster") as %r2 %Hr2
  cases r2 with
  | true =>
    rw [if_pos (Hr2.mp rfl)] at hd
    try wp_auto
    jm_str
  | false =>
  rw [if_neg (fun h => by have := Hr2.mpr h; cases this)] at hd
  try wp_auto
  wp_apply (wp_FoldEq key go!"storage") as %r3 %Hr3
  cases r3 with
  | true =>
    rw [if_pos (Hr3.mp rfl)] at hd
    try wp_auto
    jm_str
  | false =>
  rw [if_neg (fun h => by have := Hr3.mpr h; cases this)] at hd
  try wp_auto
  unfold etcdserverpb.skipMem at hd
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
