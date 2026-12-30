/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/loggablePutRequest__PbModelCompactText.lean`: field by field.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest__PbModelCompactText
public import Net.Spec.models_lab.pbtext.AppendCompactString
public import Net.Proof.models_lab.pbtext.WireLemmas
public import Perennial.Spec.strconv.AppendInt
public import Perennial.Spec.strconv.AppendBool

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

set_option hygiene false in
/-- A branch that does not write. -/
local macro "compact_done" n:term : tactic => `(tactic| (
  ihave Hb := compactBuf_mono _ (m := $n) (by omega) $$ Hb
  iexists _
  iframe
  done))

set_option hygiene false in
/-- The end of a branch that writes. -/
local macro "compact_close" n:term : tactic => `(tactic| (
  try wp_join_done
  iexists _
  iframe
  unfold compactBuf
  iexists _
  iframe
  ipureintro
  simp only [List.length_append, List.length_cons, List.length_nil] at *
  omega))

set_option hygiene false in
/-- One append. -/
local macro "compact_step" : tactic => `(tactic| first
  | (wp_apply wp_slice_literal
     isplitr
     · ipureintro; rfl
     iintro %s1 ⟨Hs1, -⟩
     try wp_auto
     wp_apply wp_slice_append $$ [Hbs Hcap Hs1] as %o1 ⟨Hbs, Hcap, -⟩
     · iframe)
  | (wp_apply wp_string_to_bytes as %s1 ⟨Hs1, -⟩
     try wp_auto
     wp_apply wp_slice_append $$ [Hbs Hcap Hs1] as %o1 ⟨Hbs, Hcap, -⟩
     · iframe)
  | (wp_apply wp_AppendBool $$ [Hbs Hcap] as %o1 ⟨Hbs, Hcap, -⟩
     · iframe
     try simp only [↓reduceIte])
  | (wp_apply (wp_AppendInt _ _ _ _ (by decide) (by decide)) $$ [Hbs Hcap] as %o1 ⟨Hbs, Hcap, -⟩
     · iframe
     generalize hdl : _root_.Perennial.internal.strconv.fmtInt _ (W64 10) = dl at *
     have hdl' : dl.length ≤ 21 := hdl ▸ models_lab.pbtext.fmtInt10_length_le _)
  | (wp_apply wp_bytes_to_string _ _ DFrac.discard $$ Hk as -
     try wp_auto
     wp_apply wp_AppendCompactString $$ [Hbs Hcap] as %o1 %bs1 ⟨Hbs, Hcap, %Hbs1⟩
     · iframe))

set_option maxHeartbeats 4000000 in
theorem loggablePutRequest.PbModelCompactText.wp_proof
    (wp_AppendBool : _root_.Perennial.strconv.AppendBool.spec (GF := GF) (hG := hG))
    (wp_AppendInt : _root_.Perennial.strconv.AppendInt.spec (GF := GF) (hG := hG))
    (wp_AppendCompactString : models_lab.pbtext.AppendCompactString.spec (GF := GF) (hG := hG)) :
    loggablePutRequest.PbModelCompactText.spec (GF := GF) (hG := hG) := by
  intro l k
  wp_start as #Hro
  iunfold loggablePutRequest.textRoK at Hro
  icases Hro with ⟨%Hl, %v, %b, #Hv, #Hk, %Hlen⟩
  iStructNamed Hv
  generalize v.PrevKv' = pk
  generalize v.IgnoreValue' = iv
  generalize v.IgnoreLease' = il
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  wp_apply (wp_slice_make2 (V := w8) (W64 0)) as %o0 ⟨Hbs, Hcap⟩
  · ipureintro; decide
  try wp_auto
  ihave Hb : compactBuf o0 0 $$ [Hbs Hcap]
  · unfold compactBuf
    iexists _
    iframe
    ipureintro; simp
  try simp only [Hlk]
  -- `key`
  wp_join iprop(∃ o, m_ptr ↦ l ∗ b_ptr ↦ o ∗ compactBuf o (7 + 4 * b.length)) with [m b Hb] as ⟨%o, m, b, Hb⟩
  all_goals try (compact_done (7 + 4 * b.length))
  -- The loop runs on the join's branches only (`fail_if_success iclear HΦ`): run on the
  -- continuation, the goal holding `HΦ`, it stepped through the rest of the function and then
  -- failed, which took most of this module's time.
  all_goals try
    (fail_if_success iclear HΦ
     iunfold compactBuf at Hb
     icases Hb with ⟨%bs, Hbs, Hcap, %Hn⟩
     repeat any_goals first
        | (compact_close (7 + 4 * b.length))
        | compact_step
     done)
  -- `value_size`
  wp_join iprop(∃ o, m_ptr ↦ l ∗ b_ptr ↦ o ∗ compactBuf o (40 + 4 * b.length)) with [m b Hb] as ⟨%o, m, b, Hb⟩
  all_goals try (compact_done (40 + 4 * b.length))
  all_goals try
    (fail_if_success iclear HΦ
     iunfold compactBuf at Hb
     icases Hb with ⟨%bs, Hbs, Hcap, %Hn⟩
     repeat any_goals first
        | (compact_close (40 + 4 * b.length))
        | compact_step
     done)
  -- `lease`
  wp_join iprop(∃ o, m_ptr ↦ l ∗ b_ptr ↦ o ∗ compactBuf o (68 + 4 * b.length)) with [m b Hb] as ⟨%o, m, b, Hb⟩
  all_goals try (compact_done (68 + 4 * b.length))
  all_goals try
    (fail_if_success iclear HΦ
     iunfold compactBuf at Hb
     icases Hb with ⟨%bs, Hbs, Hcap, %Hn⟩
     repeat any_goals first
        | (compact_close (68 + 4 * b.length))
        | compact_step
     done)
  -- `prev_kv`
  wp_join iprop(∃ o, m_ptr ↦ l ∗ b_ptr ↦ o ∗ compactBuf o (82 + 4 * b.length)) with [m b Hb] as ⟨%o, m, b, Hb⟩
  all_goals try (compact_done (82 + 4 * b.length))
  all_goals try
    (fail_if_success iclear HΦ
     iunfold compactBuf at Hb
     icases Hb with ⟨%bs, Hbs, Hcap, %Hn⟩
     repeat any_goals first
        | (compact_close (82 + 4 * b.length))
        | compact_step
     done)
  -- `ignore_value`
  wp_join iprop(∃ o, m_ptr ↦ l ∗ b_ptr ↦ o ∗ compactBuf o (101 + 4 * b.length)) with [m b Hb] as ⟨%o, m, b, Hb⟩
  all_goals try (compact_done (101 + 4 * b.length))
  all_goals try
    (fail_if_success iclear HΦ
     iunfold compactBuf at Hb
     icases Hb with ⟨%bs, Hbs, Hcap, %Hn⟩
     repeat any_goals first
        | (compact_close (101 + 4 * b.length))
        | compact_step
     done)
  -- `ignore_lease`
  wp_join iprop(∃ o, m_ptr ↦ l ∗ b_ptr ↦ o ∗ compactBuf o (120 + 4 * b.length)) with [m b Hb] as ⟨%o, m, b, Hb⟩
  all_goals try (compact_done (120 + 4 * b.length))
  all_goals try
    (fail_if_success iclear HΦ
     iunfold compactBuf at Hb
     icases Hb with ⟨%bs, Hbs, Hcap, %Hn⟩
     repeat any_goals first
        | (compact_close (120 + 4 * b.length))
        | compact_step
     done)
  iunfold compactBuf at Hb
  icases Hb with ⟨%bs, Hbs, Hcap, %Hn⟩
  wp_apply (wp_bytes_to_string _ _ _) $$ Hbs as -
  try wp_auto
  iapply HΦ
  ipureintro; omega

end proof

end EtcdGrove
end Perennial
