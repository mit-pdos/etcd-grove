/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/jdecMember_HashKVResponse.lean` (jsongen's generated
code), over `jdec_P_ResponseHeader`, `models.lab/jsoncodec`'s `Uint` and `Int` (their pure forms `jUint`,
`jInt`), `FoldEq`, `SkipSpace`, `ValueEnd` and `jsonSetErr`: the four exact names, then the four under
case folding, then the skip. A field's block is the same code at both tests, so its proof is a macro, as
`jdecMember_HashKVRequest.lean`'s.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdecMember_HashKVResponse
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdec_P_ResponseHeader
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

-- The `Hash` block (`Uint`, bound `maxUint32`).
set_option hygiene false in
local macro "jm_hash" : tactic => `(tactic| (
  unfold etcdserverpb.hrHash at hd
  cases hu : etcdserverpb.jUint bs (uint.nat i) etcdserverpb.maxU32 with
  | none => rw [hu] at hd; cases hd
  | some r =>
    obtain ⟨x, s, k1⟩ := r
    rw [hu] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    try wp_auto
    wp_apply (etcdserverpb.wp_jUint wp_Uint b dq bs i (W64 4294967295) x s k1 (by decide) (by rw [hmx]; exact hu)) $$ Hb as Hb
    try wp_auto
    by_cases h0 : s = W64 0
    · rw [decide_eq_true h0]
      try wp_auto
      iapply HΦ
      simp only [if_pos h0, decide_eq_false (show ¬ s = W64 2 by rw [h0]; decide), Bool.or_false]
      iunfold etcdserverpb.hrOwn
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
        iunfold etcdserverpb.hrOwn
        iframe
      · rw [decide_eq_false h2]
        try wp_auto
        iapply HΦ
        simp only [if_neg h0, decide_eq_false h2, Bool.or_false]
        iunfold etcdserverpb.hrOwn
        iframe))

-- The `CompactRevision` block (`Int`).
set_option hygiene false in
local macro "jm_cr" : tactic => `(tactic| (
  unfold etcdserverpb.hrCrev at hd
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
      iunfold etcdserverpb.hrOwn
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
        iunfold etcdserverpb.hrOwn
        iframe
      · rw [decide_eq_false h2]
        try wp_auto
        iapply HΦ
        simp only [if_neg h0, decide_eq_false h2, Bool.or_false]
        iunfold etcdserverpb.hrOwn
        iframe))

-- The `HashRevision` block (`Int`).
set_option hygiene false in
local macro "jm_hr" : tactic => `(tactic| (
  unfold etcdserverpb.hrHrev at hd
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
      iunfold etcdserverpb.hrOwn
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
        iunfold etcdserverpb.hrOwn
        iframe
      · rw [decide_eq_false h2]
        try wp_auto
        iapply HΦ
        simp only [if_neg h0, decide_eq_false h2, Bool.or_false]
        iunfold etcdserverpb.hrOwn
        iframe))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.api.v3 in
theorem etcdserverpb.jdecMember_HashKVResponse.wp_proof
    (wp_Uint : models_lab.jsoncodec.Uint.spec (GF := GF) (hG := hG))
    (wp_Int : models_lab.jsoncodec.Int.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : models_lab.jsoncodec.ValueEnd.spec (GF := GF) (hG := hG))
    (wp_SkipSpace : models_lab.jsoncodec.SkipSpace.spec (GF := GF) (hG := hG))
    (wp_FoldEq : models_lab.jsoncodec.FoldEq.spec (GF := GF) (hG := hG))
    (wp_jsonSetErr : etcdserverpb.jsonSetErr.spec (GF := GF) (hG := hG))
    (wp_jdecP : etcdserverpb.jdec_P_ResponseHeader.spec (GF := GF) (hG := hG)) :
    etcdserverpb.jdecMember_HashKVResponse.spec (GF := GF) (hG := hG) := by
  intro b dq bs i key p e st st' k hd
  have hmx : uint.nat (W64 4294967295) = etcdserverpb.maxU32 := by decide
  wp_start as ⟨Hb, Hown, He⟩
  iunfold etcdserverpb.hrOwn at Hown
  icases Hown with ⟨%hp, Hho, Hhd, Hhash, Hcr, Hhr⟩
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  unfold etcdserverpb.hrMember at hd
  wp_auto
  wp_if_destruct
  · rw [if_pos (by first | rfl | exact Hif)] at hd
    unfold etcdserverpb.hrHdr at hd
    cases hu : etcdserverpb.rhPDec bs (uint.nat i) st.hdr st.err with
    | none => rw [hu] at hd; cases hd
    | some r =>
      obtain ⟨⟨h', e'⟩, k1⟩ := r
      rw [hu] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      try wp_auto
      wp_apply (wp_jdecP b dq bs i (structFieldRef etcdserverpb.HashKVResponse go!"Header" p) hp e
        st.hdr h' st.err e' k1 hu) $$ [$Hb $Hho $Hhd $He] as ⟨Hb, %hp', Hho, Hhd, He⟩
      try wp_auto
      iapply HΦ
      simp only []
      iunfold etcdserverpb.hrOwn
      iframe
  have hk0 : ¬ key = go!"header" := Hif
  rw [if_neg hk0] at hd
  try wp_auto
  wp_if_destruct
  · rw [if_pos (by first | rfl | exact Hif)] at hd
    jm_hash
  have hk1 : ¬ key = go!"hash" := Hif
  rw [if_neg hk1] at hd
  try wp_auto
  wp_if_destruct
  · rw [if_pos (by first | rfl | exact Hif)] at hd
    jm_cr
  have hk2 : ¬ key = go!"compact_revision" := Hif
  rw [if_neg hk2] at hd
  try wp_auto
  wp_if_destruct
  · rw [if_pos (by first | rfl | exact Hif)] at hd
    jm_hr
  have hk3 : ¬ key = go!"hash_revision" := Hif
  rw [if_neg hk3] at hd
  try wp_auto
  wp_apply (wp_FoldEq key go!"header") as %r0 %Hr0
  cases r0 with
  | true =>
    rw [if_pos (Hr0.mp rfl)] at hd
    try wp_auto
    unfold etcdserverpb.hrHdr at hd
    cases hu : etcdserverpb.rhPDec bs (uint.nat i) st.hdr st.err with
    | none => rw [hu] at hd; cases hd
    | some r =>
      obtain ⟨⟨h', e'⟩, k1⟩ := r
      rw [hu] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      try wp_auto
      wp_apply (wp_jdecP b dq bs i (structFieldRef etcdserverpb.HashKVResponse go!"Header" p) hp e
        st.hdr h' st.err e' k1 hu) $$ [$Hb $Hho $Hhd $He] as ⟨Hb, %hp', Hho, Hhd, He⟩
      try wp_auto
      iapply HΦ
      simp only []
      iunfold etcdserverpb.hrOwn
      iframe
  | false =>
  rw [if_neg (fun h => by have := Hr0.mpr h; cases this)] at hd
  try wp_auto
  wp_apply (wp_FoldEq key go!"hash") as %r1 %Hr1
  cases r1 with
  | true =>
    rw [if_pos (Hr1.mp rfl)] at hd
    try wp_auto
    jm_hash
  | false =>
  rw [if_neg (fun h => by have := Hr1.mpr h; cases this)] at hd
  try wp_auto
  wp_apply (wp_FoldEq key go!"compact_revision") as %r2 %Hr2
  cases r2 with
  | true =>
    rw [if_pos (Hr2.mp rfl)] at hd
    try wp_auto
    jm_cr
  | false =>
  rw [if_neg (fun h => by have := Hr2.mpr h; cases this)] at hd
  try wp_auto
  wp_apply (wp_FoldEq key go!"hash_revision") as %r3 %Hr3
  cases r3 with
  | true =>
    rw [if_pos (Hr3.mp rfl)] at hd
    try wp_auto
    jm_hr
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
    iunfold etcdserverpb.hrOwn
    iframe

end proof

end EtcdGrove
end Perennial
