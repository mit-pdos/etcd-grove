/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/jdecMember_Member.lean`
(jsongen's generated code, membership's `json_model_gen.go`), over `models.lab/jsoncodec`'s decoding
helpers (their pure forms, `JsonDecMemberTSpecs.lean`), `FoldEq`, `jsonSetErr` and `jdec_S_string.2`:
the five exact field names, then the five under case folding (in the same order), then the skip. A
field's block is the same code at its exact and its folded test, so its proof is a macro (`jm_*`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jdecMember_Member
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jdec_S_string
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jsonSetErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberTSpecs
public import Net.Spec.models_lab.jsoncodec.FoldEq

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

-- A scalar field's block (`Uint`/`Bool`/`String`, then `Set`: store, `TypeErr`: `jsonSetErr`).
set_option hygiene false in
local macro "jm_scalar" wpH:term : tactic => `(tactic| (
  try wp_auto
  wp_apply ($wpH) $$ Hb as Hb
  try wp_auto
  by_cases h0 : s = W64 0
  · rw [decide_eq_true h0]
    try wp_auto
    iapply HΦ
    simp only [if_pos h0, decide_eq_false (show ¬ s = W64 2 by rw [h0]; decide), Bool.or_false]
    iframe Hb He
    iunfold membership.memOwnT
    iexists sp, sc
    iframe
    ipureintro; exact Hnil
  · rw [decide_eq_false h0]
    try wp_auto
    by_cases h2 : s = W64 2
    · rw [decide_eq_true h2]
      try wp_auto
      wp_apply (wp_jsonSetErr e _) $$ He as He
      try wp_auto
      iapply HΦ
      simp only [if_neg h0, decide_eq_true h2, Bool.or_true]
      iframe Hb He
      iunfold membership.memOwnT
      iexists sp, sc
      iframe
      ipureintro; exact Hnil
    · rw [decide_eq_false h2]
      try wp_auto
      iapply HΦ
      simp only [if_neg h0, decide_eq_false h2, Bool.or_false]
      iframe Hb He
      iunfold membership.memOwnT
      iexists sp, sc
      iframe
      ipureintro; exact Hnil))

set_option hygiene false in
local macro "jm_id" : tactic => `(tactic| (
  simp only [membership.memField] at hd
  cases hu : membership.jUint bs (uint.nat i) with
  | none => rw [hu] at hd; cases hd
  | some r =>
    obtain ⟨x, s, k1⟩ := r
    rw [hu] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    jm_scalar (membership.wp_jUint wp_Uint b dq bs i x s k1 hu)))

set_option hygiene false in
local macro "jm_learner" : tactic => `(tactic| (
  simp only [membership.memField] at hd
  cases hu : membership.jBool bs (uint.nat i) with
  | none => rw [hu] at hd; cases hd
  | some r =>
    obtain ⟨x, s, k1⟩ := r
    rw [hu] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    jm_scalar (membership.wp_jBool wp_Bool b dq bs i x s k1 hu)))

set_option hygiene false in
local macro "jm_name" : tactic => `(tactic| (
  simp only [membership.memField] at hd
  cases hu : membership.jStr bs (uint.nat i) with
  | none => rw [hu] at hd; cases hd
  | some r =>
    obtain ⟨x, s, k1⟩ := r
    rw [hu] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    jm_scalar (membership.wp_jStr wp_String b dq bs i x s k1 hu)))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.server.v3.etcdserver.api in
theorem membership.jdecMember_Member.wp_proof
    (wp_Uint : models_lab.jsoncodec.Uint.spec (GF := GF) (hG := hG))
    (wp_String : models_lab.jsoncodec.String.spec (GF := GF) (hG := hG))
    (wp_Bool : models_lab.jsoncodec.Bool.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : models_lab.jsoncodec.ValueEnd.spec (GF := GF) (hG := hG))
    (wp_SkipSpace : models_lab.jsoncodec.SkipSpace.spec (GF := GF) (hG := hG))
    (wp_FoldEq : models_lab.jsoncodec.FoldEq.spec (GF := GF) (hG := hG))
    (wp_jsonSetErr : membership.jsonSetErr.spec (GF := GF) (hG := hG))
    (wp_jdec_S_string : membership.jdec_S_string.spec (GF := GF) (hG := hG)) :
    membership.jdecMember_Member.spec (GF := GF) (hG := hG) := by
  intro b dq bs i key p e st st' k hd
  wp_start as ⟨Hb, Hown, He⟩
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  iunfold membership.memOwnT at Hown
  icases Hown with ⟨%sp, %sc, Hid, Hpu, Hlrn, Hnm, Hcu, Hps, Hcs, %Hnil⟩
  unfold membership.memMember at hd
  wp_auto
  wp_if_destruct
  · rw [show membership.memFieldOf go!"id" = some .id by
      unfold membership.memFieldOf; rw [if_pos rfl]] at hd
    dsimp only at hd
    jm_id
  have hk1 : ¬ key = go!"id" := Hif
  wp_if_destruct
  · rw [show membership.memFieldOf go!"peerURLs" = some .peer by
      unfold membership.memFieldOf; rw [if_neg (by decide), if_pos rfl]] at hd
    dsimp only at hd
    simp only [membership.memField] at hd
    cases hs : membership.decStrs bs (uint.nat i) st.peerNil with
    | none => rw [hs] at hd; cases hd
    | some r =>
      obtain ⟨res, er', k1⟩ := r
      rw [hs] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      try wp_auto
      wp_apply (wp_jdec_S_string.2 b dq bs i _ e sp st.m.peerURLs st.peerNil st.err res er' k1 hs Hnil.1.mp)
        $$ [$Hb $Hpu $Hps $He] as ⟨Hb, %s', Hpu, Hps, %Hs', %Hs'', He⟩
      try wp_auto
      iapply HΦ
      try simp only []
      iframe Hb He
      iunfold membership.memOwnT
      iexists s', sc
      iframe
      ipureintro
      refine ⟨⟨Hs', fun hn => ?_⟩, Hnil.2⟩
      match hpn : (res.apply st.m.peerURLs st.peerNil).2 with
      | true => rfl
      | false =>
        exact absurd hn (Hs'' hpn
          (fun hf hsp => by have h1 := Hnil.1.mpr hsp; rw [hf] at h1; cases h1))
  have hk2 : ¬ key = go!"peerURLs" := Hif
  wp_if_destruct
  · rw [show membership.memFieldOf go!"isLearner" = some .learner by
      unfold membership.memFieldOf; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]] at hd
    dsimp only at hd
    jm_learner
  have hk3 : ¬ key = go!"isLearner" := Hif
  wp_if_destruct
  · rw [show membership.memFieldOf go!"name" = some .name by
      unfold membership.memFieldOf
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]] at hd
    dsimp only at hd
    jm_name
  have hk4 : ¬ key = go!"name" := Hif
  wp_if_destruct
  · rw [show membership.memFieldOf go!"clientURLs" = some .client by
      unfold membership.memFieldOf
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_pos rfl]] at hd
    dsimp only at hd
    simp only [membership.memField] at hd
    cases hs : membership.decStrs bs (uint.nat i) st.clientNil with
    | none => rw [hs] at hd; cases hd
    | some r =>
      obtain ⟨res, er', k1⟩ := r
      rw [hs] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      try wp_auto
      wp_apply (wp_jdec_S_string.2 b dq bs i _ e sc st.m.clientURLs st.clientNil st.err res er' k1 hs Hnil.2)
        $$ [$Hb $Hcu $Hcs $He] as ⟨Hb, %s', Hcu, Hcs, %Hs', -, He⟩
      try wp_auto
      iapply HΦ
      try simp only []
      iframe Hb He
      iunfold membership.memOwnT
      iexists sp, s'
      iframe
      ipureintro; exact ⟨Hnil.1, Hs'⟩
  have hk5 : ¬ key = go!"clientURLs" := Hif
  have hex : ∀ (y : Option membership.MemField),
      (if key = go!"id" then some .id else if key = go!"peerURLs" then some .peer
        else if key = go!"isLearner" then some .learner else if key = go!"name" then some .name
        else if key = go!"clientURLs" then some .client else y) = y := by
    intro y; rw [if_neg hk1, if_neg hk2, if_neg hk3, if_neg hk4, if_neg hk5]
  wp_apply (wp_FoldEq key go!"id") as %r1 %Hr1
  wp_if_destruct
  rotate_left
  · have hf : strings.equalFold key go!"id" := Hr1.mp rfl
    rw [show membership.memFieldOf key = some .id by
      unfold membership.memFieldOf; rw [hex, if_pos hf]] at hd
    dsimp only at hd
    jm_id
  have hf1 : ¬ strings.equalFold key go!"id" := fun h => by simp_all
  wp_apply (wp_FoldEq key go!"peerURLs") as %r2 %Hr2
  wp_if_destruct
  rotate_left
  · have hf : strings.equalFold key go!"peerURLs" := Hr2.mp rfl
    rw [show membership.memFieldOf key = some .peer by
      unfold membership.memFieldOf; rw [hex, if_neg hf1, if_pos hf]] at hd
    dsimp only at hd
    simp only [membership.memField] at hd
    cases hs : membership.decStrs bs (uint.nat i) st.peerNil with
    | none => rw [hs] at hd; cases hd
    | some r =>
      obtain ⟨res, er', k1⟩ := r
      rw [hs] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      try wp_auto
      wp_apply (wp_jdec_S_string.2 b dq bs i _ e sp st.m.peerURLs st.peerNil st.err res er' k1 hs Hnil.1.mp)
        $$ [$Hb $Hpu $Hps $He] as ⟨Hb, %s', Hpu, Hps, %Hs', %Hs'', He⟩
      try wp_auto
      iapply HΦ
      try simp only []
      iframe Hb He
      iunfold membership.memOwnT
      iexists s', sc
      iframe
      ipureintro
      refine ⟨⟨Hs', fun hn => ?_⟩, Hnil.2⟩
      match hpn : (res.apply st.m.peerURLs st.peerNil).2 with
      | true => rfl
      | false =>
        exact absurd hn (Hs'' hpn
          (fun hf hsp => by have h1 := Hnil.1.mpr hsp; rw [hf] at h1; cases h1))
  have hf2 : ¬ strings.equalFold key go!"peerURLs" := fun h => by simp_all
  wp_apply (wp_FoldEq key go!"isLearner") as %r3 %Hr3
  wp_if_destruct
  rotate_left
  · have hf : strings.equalFold key go!"isLearner" := Hr3.mp rfl
    rw [show membership.memFieldOf key = some .learner by
      unfold membership.memFieldOf; rw [hex, if_neg hf1, if_neg hf2, if_pos hf]] at hd
    dsimp only at hd
    jm_learner
  have hf3 : ¬ strings.equalFold key go!"isLearner" := fun h => by simp_all
  wp_apply (wp_FoldEq key go!"name") as %r4 %Hr4
  wp_if_destruct
  rotate_left
  · have hf : strings.equalFold key go!"name" := Hr4.mp rfl
    rw [show membership.memFieldOf key = some .name by
      unfold membership.memFieldOf; rw [hex, if_neg hf1, if_neg hf2, if_neg hf3, if_pos hf]] at hd
    dsimp only at hd
    jm_name
  have hf4 : ¬ strings.equalFold key go!"name" := fun h => by simp_all
  wp_apply (wp_FoldEq key go!"clientURLs") as %r5 %Hr5
  wp_if_destruct
  rotate_left
  · have hf : strings.equalFold key go!"clientURLs" := Hr5.mp rfl
    rw [show membership.memFieldOf key = some .client by
      unfold membership.memFieldOf
      rw [hex, if_neg hf1, if_neg hf2, if_neg hf3, if_neg hf4, if_pos hf]] at hd
    dsimp only at hd
    simp only [membership.memField] at hd
    cases hs : membership.decStrs bs (uint.nat i) st.clientNil with
    | none => rw [hs] at hd; cases hd
    | some r =>
      obtain ⟨res, er', k1⟩ := r
      rw [hs] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      try wp_auto
      wp_apply (wp_jdec_S_string.2 b dq bs i _ e sc st.m.clientURLs st.clientNil st.err res er' k1 hs Hnil.2)
        $$ [$Hb $Hcu $Hcs $He] as ⟨Hb, %s', Hcu, Hcs, %Hs', -, He⟩
      try wp_auto
      iapply HΦ
      try simp only []
      iframe Hb He
      iunfold membership.memOwnT
      iexists sp, s'
      iframe
      ipureintro; exact ⟨Hnil.1, Hs'⟩
  have hf5 : ¬ strings.equalFold key go!"clientURLs" := fun h => by simp_all
  rw [show membership.memFieldOf key = none by
    unfold membership.memFieldOf
    rw [hex, if_neg hf1, if_neg hf2, if_neg hf3, if_neg hf4, if_neg hf5]] at hd
  dsimp only at hd
  split at hd
  case isFalse => cases hd
  rename_i hi
  cases he : membership.jEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
  | none => rw [he] at hd; cases hd
  | some k' =>
    rw [he] at hd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    try wp_auto
    wp_apply (wp_SkipSpace b dq bs i hi) $$ Hb as Hb
    try wp_auto
    have hsk := JsonScan.skipEnd_le bs (uint.nat i) hi
    wp_apply (membership.wp_jEnd wp_ValueEnd b dq bs (W64 (JsonScan.skipEnd bs (uint.nat i) : Int)) _
      (by rw [show uint.nat (W64 (JsonScan.skipEnd bs (uint.nat i) : Int)) =
        JsonScan.skipEnd bs (uint.nat i) by word]; exact he)) $$ Hb as Hb
    try wp_auto
    iapply HΦ
    iframe Hb He
    iunfold membership.memOwnT
    iexists sp, sc
    iframe
    ipureintro; exact Hnil

end proof

end EtcdGrove
end Perennial
