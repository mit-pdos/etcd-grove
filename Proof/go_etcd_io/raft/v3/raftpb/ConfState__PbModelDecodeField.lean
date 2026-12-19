/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelDecodeField.lean`: a list's varint
(`pbcodec.ConsumeVarint`, appended), a list's packed record (`pbcodec.ConsumeBytes`; the bytes below
`0x80` counted, the list copied into a slice of that much more capacity, then a loop of
`pbcodec.ConsumeVarint` appending each value: `packedVarints_step`), `AutoLeave` (the cell allocated if
nil, then written), else `pbcodec.SkipField` and the tag (`pbcodec.AppendTag`) and the value's bytes
appended to the unknown fields (`csDecStep`); as `raftpb.Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

-- Build speed: the unused-variables linter cost 1.3s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

-- The unknown-field block is the same text in the branches that reach it, each of which refutes the
-- known cases with a different alternative of its `first`; the others are never run there.
set_option linter.unreachableTactic false in
set_option maxHeartbeats 1000000 in
theorem raftpb.ConfState.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hlen
  wp_start as ⟨Hst, Hb⟩
  iunfold csDecSt at Hst
  icases Hst with ⟨%v, Hl, H_voters, H_votersc, H_learners, H_learnersc, H_votersOutgoing, H_votersOutgoingc, H_learnersNext, H_learnersNextc, H_al, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · -- `Voters`, a varint
      rw [← hN, ← hT]
      wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
      cases hrv : EtcdGrove.Wire.readVarint bs with
      | none =>
        rw [hrv] at Hr; subst Hr
        wp_auto
        iapply HΦ
        rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_voters0, hrv]
        simp only [Option.map_none]
        iframe Hb
        isplitr
        · ipureintro; trivial
        iexists c
        unfold csDecSt
        iexists v
        iframe
      | some q =>
        obtain ⟨xv, r⟩ := q
        rw [hrv] at Hr
        obtain ⟨rfl, hx, hk⟩ := Hr
        wp_auto
        have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
        wp_apply wp_slice_literal (V := w64) [x]
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        wp_apply wp_slice_append $$ [$H_voters $H_votersc $Hsl1] as %sl' ⟨H_voters, H_votersc, -⟩
        iapply HΦ
        rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_voters0, hrv]
        simp only [Option.map_some]
        iframe Hb
        isplitr
        · ipureintro; simp [hk]
        unfold csDecSt
        iexists _
        iframe Hl
        rw [hxv]
        iframe
    · wp_if_destruct
      · -- `Voters`, packed
        rw [← hN, ← hT]
        wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
        rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl, csDecStep_voters2]
        cases hrl : EtcdGrove.Wire.readLen bs with
        | none =>
          simp only [Option.bind_none]
          icases HR with ⟨%Hok, Hb⟩
          subst Hok
          wp_auto
          iapply HΦ
          iframe Hb
          isplitr
          · ipureintro; trivial
          iexists c
          unfold csDecSt
          iexists v
          iframe
        | some q =>
          obtain ⟨body, r⟩ := q
          simp only [Option.bind_some]
          icases HR with ⟨%Hok, Hs, Hw⟩
          obtain ⟨rfl, hk⟩ := Hok
          have hbl : body.length ≤ bs.length := by
            obtain ⟨m, r0, hv, hm, hb, -⟩ := EtcdGrove.Wire.readLen_some hrl
            have := EtcdGrove.Wire.readVarint_suffix hv
            rw [hb, List.length_take]; omega
          ihave %Hsl := ownSlice_len _ _ _ $$ Hs
          have hbz : (body.length : Int) = sint.Z sv.len := by
            have := Hsl.1
            rw [show sint.nat sv.len = (sint.Z sv.len).toNat from rfl] at this
            have := Hsl.2
            omega
          ihave %Hvl := ownSlice_len _ _ _ $$ H_voters
          wp_auto
          ihave HC : (∃ (iv cv : w64) (cb : w8), "i" ∷ i_ptr ↦ iv ∗ "count" ∷ count_ptr ↦ cv ∗ "c" ∷ c_ptr ↦ cb ∗
              "Hs" ∷ sv ↦*{dq} body ∗
              "%Hc" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ body.length ∧ 0 ≤ sint.Z cv ∧ sint.Z cv ≤ sint.Z iv⌝ : IProp GF)
              $$ [i count c Hs]
          · iexists (W64 0), (W64 0), _
            iframe
            ipureintro
            refine ⟨by decide, by simp, by decide, by decide⟩
          wp_for HC
          obtain ⟨hi0, hi1, hc0, hc1⟩ := Hc
          wp_if_destruct
          · have hlt := Hif
            have ha := sint_add_one_lt iv sv.len hi0 hlt
            have hc := sint_add_one_lt cv sv.len hc0 (Int.lt_of_le_of_lt hc1 hlt)
            have hi : (sint.Z iv).toNat < body.length := by
              rw [Hsl.1]; show (sint.Z iv).toNat < (sint.Z sv.len).toNat; omega
            obtain ⟨bt, hbt⟩ : ∃ bt, body[(sint.Z iv).toNat]? = some bt := ⟨_, List.getElem?_eq_getElem hi⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi0, Hif⟩)]
            wp_apply (wp_load_slice_index sv (sint.Z iv) body dq bt hi0) $$ [$Hs] as Hs
            · ipureintro; exact hbt
            wp_if_destruct
            · wp_for_post
              iframe
              iexists (iv + W64 1), (cv + W64 1), bt
              iframe
              ipureintro
              rw [ha, hc]
              refine ⟨by omega, by omega, by omega, by omega⟩
            · wp_for_post
              iframe
              iexists (iv + W64 1), cv, bt
              iframe
              ipureintro
              rw [ha]
              refine ⟨by omega, by omega, by omega, by omega⟩
          · have hcv : sint.Z cv ≤ body.length := by omega
            have hsum : c.voters.length + body.length < 2 ^ 63 := by unfold csLen at hlen; omega
            wp_if_destruct
            · -- the list copied into a slice of `count` more capacity
              have h1 : (c.voters.length : Int) = sint.Z v.Voters'.len := by
                have := Hvl.1
                rw [show sint.nat v.Voters'.len = (sint.Z v.Voters'.len).toNat from rfl] at this
                have := Hvl.2
                omega
              have hcap : 0 ≤ sint.Z v.Voters'.len ∧ sint.Z v.Voters'.len ≤ sint.Z (v.Voters'.len + cv) := by
                constructor <;> word
              wp_apply (wp_slice_make3 (V := w64) v.Voters'.len (v.Voters'.len + cv) hcap) as %g ⟨Hg, Hgcap, %Hgc⟩
              wp_apply (wp_slice_copy g _ v.Voters' c.voters (DFrac.own 1)) $$ [$Hg $H_voters] as %nc ⟨%Hnc, Hg, Hold⟩
              have hrep : (c.voters.take (List.replicate (sint.nat v.Voters'.len) (zero_val w64)).length ++
                  (List.replicate (sint.nat v.Voters'.len) (zero_val w64)).drop c.voters.length) = c.voters := by
                rw [List.length_replicate, ← Hvl.1, List.take_length]
                simp [Hvl.1]
              rw [hrep]
              iclear Hold H_votersc
              -- (dropped before the loop: with them in context, the declaration's nested `word`/`omega` proofs
              -- were abstracted into auxiliary lemmas the kernel then refused, an application type mismatch)
              clear hrep Hnc Hgc hcap h1
              ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                  "Hsl" ∷ sl ↦* (c.voters ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                  "Hback" ∷ (sl ↦* (c.voters ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                    g ↦* c.voters ∗ ownSliceCap w64 g (DFrac.own 1)) ∗
                  "Hs" ∷ sv ↦*{dq} body ∗
                  "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                    (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                      (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                        (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s Hg Hgcap Hs]
              · iexists (W64 0), g, []
                simp only [List.append_nil]
                iframe
                isplitr
                · iintro H; iexact H
                ipureintro
                refine ⟨by simp, ?_⟩
                simp
              wp_for HJ
              obtain ⟨hj0, hjeq⟩ := Hj
              ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
              wp_if_destruct
              · -- an iteration
                have hjl : uint.nat jv < body.length := by word
                have hsu : sint.nat jv = uint.nat jv := by word
                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                rw [hsu]
                wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                  rw [hsu]
                  iframe
                have hne : body.drop (uint.nat jv) ≠ [] := by
                  intro e; have := congrArg List.length e; simp at this; omega
                have hstep := packedVarints_step _ hne
                have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                | none =>
                  rw [hrv] at Hr; subst Hr
                  rw [hrv] at hstep
                  have hnone : packedVarints (body.length + 1) body = none := by
                    rw [hstep, Option.map_none] at hjeq
                    cases hp : packedVarints (body.length + 1) body
                    · rfl
                    · rw [hp] at hjeq; simp at hjeq
                  wp_auto
                  wp_for_post
                  icases Hback $$ [$Hsl $Hslc] with ⟨Hg, Hgcap⟩
                  ihave Hb := Hw $$ Hs
                  iapply HΦ
                  rw [hnone]
                  simp only [Option.map_none]
                  iframe Hb
                  isplitr
                  · ipureintro; trivial
                  iexists c
                  unfold csDecSt
                  iexists _
                  iframe Hl
                  try simp only
                  iframe
                | some q =>
                  obtain ⟨xv, r2⟩ := q
                  rw [hrv] at Hr
                  obtain ⟨rfl, hx, hk2⟩ := Hr
                  rw [hrv] at hstep
                  simp only at hstep
                  have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                  have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                  have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                  have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                    word
                  have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                    rw [hj', ← List.drop_drop, ← hr2]
                  wp_auto
                  wp_apply wp_slice_literal (V := w64) [x]
                  isplitr
                  · ipureintro; rfl
                  iintro %sl1 ⟨Hsl1, -⟩
                  wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                  wp_for_post
                  iframe
                  iexists (jv + k2), sl', pre ++ [x]
                  rw [← List.append_assoc]
                  iframe
                  isplitl [Hback Hundo]
                  · iintro H; iapply Hback; iapply Hundo; iexact H
                  ipureintro
                  refine ⟨?_, ?_⟩
                  · rw [hj']; omega
                  · rw [hjeq, hstep, hdr, Option.map_map]
                    congr 1
                    funext ns
                    simp [hxv]
              · -- the end of the packed record
                have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                rw [hend] at hjeq
                cases hpv : packedVarints (body.length + 1) body with
                | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                | some ns =>
                  rw [hpv] at hjeq
                  simp [packedVarints] at hjeq
                  ihave Hb := Hw $$ Hs
                  iapply HΦ
                  simp only [Option.map_some]
                  iframe Hb
                  isplitr
                  · ipureintro; simp [hk]
                  unfold csDecSt
                  iexists _
                  iframe Hl
                  rw [hjeq]
                  try simp only
                  iframe
            · ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                  "Hsl" ∷ sl ↦* (c.voters ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                  "Hback" ∷ (sl ↦* (c.voters ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                    v.Voters' ↦* c.voters ∗ ownSliceCap w64 v.Voters' (DFrac.own 1)) ∗
                  "Hs" ∷ sv ↦*{dq} body ∗
                  "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                    (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                      (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                        (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s H_voters H_votersc Hs]
              · iexists (W64 0), v.Voters', []
                simp only [List.append_nil]
                iframe
                isplitr
                · iintro H; iexact H
                ipureintro
                refine ⟨by simp, ?_⟩
                simp
              wp_for HJ
              obtain ⟨hj0, hjeq⟩ := Hj
              ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
              wp_if_destruct
              · -- an iteration
                have hjl : uint.nat jv < body.length := by word
                have hsu : sint.nat jv = uint.nat jv := by word
                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                rw [hsu]
                wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                  rw [hsu]
                  iframe
                have hne : body.drop (uint.nat jv) ≠ [] := by
                  intro e; have := congrArg List.length e; simp at this; omega
                have hstep := packedVarints_step _ hne
                have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                | none =>
                  rw [hrv] at Hr; subst Hr
                  rw [hrv] at hstep
                  have hnone : packedVarints (body.length + 1) body = none := by
                    rw [hstep, Option.map_none] at hjeq
                    cases hp : packedVarints (body.length + 1) body
                    · rfl
                    · rw [hp] at hjeq; simp at hjeq
                  wp_auto
                  wp_for_post
                  icases Hback $$ [$Hsl $Hslc] with ⟨H_voters, H_votersc⟩
                  ihave Hb := Hw $$ Hs
                  iapply HΦ
                  rw [hnone]
                  simp only [Option.map_none]
                  iframe Hb
                  isplitr
                  · ipureintro; trivial
                  iexists c
                  unfold csDecSt
                  iexists _
                  iframe Hl
                  try simp only
                  iframe
                | some q =>
                  obtain ⟨xv, r2⟩ := q
                  rw [hrv] at Hr
                  obtain ⟨rfl, hx, hk2⟩ := Hr
                  rw [hrv] at hstep
                  simp only at hstep
                  have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                  have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                  have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                  have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                    word
                  have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                    rw [hj', ← List.drop_drop, ← hr2]
                  wp_auto
                  wp_apply wp_slice_literal (V := w64) [x]
                  isplitr
                  · ipureintro; rfl
                  iintro %sl1 ⟨Hsl1, -⟩
                  wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                  wp_for_post
                  iframe
                  iexists (jv + k2), sl', pre ++ [x]
                  rw [← List.append_assoc]
                  iframe
                  isplitl [Hback Hundo]
                  · iintro H; iapply Hback; iapply Hundo; iexact H
                  ipureintro
                  refine ⟨?_, ?_⟩
                  · rw [hj']; omega
                  · rw [hjeq, hstep, hdr, Option.map_map]
                    congr 1
                    funext ns
                    simp [hxv]
              · -- the end of the packed record
                have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                rw [hend] at hjeq
                cases hpv : packedVarints (body.length + 1) body with
                | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                | some ns =>
                  rw [hpv] at hjeq
                  simp [packedVarints] at hjeq
                  ihave Hb := Hw $$ Hs
                  iapply HΦ
                  simp only [Option.map_some]
                  iframe Hb
                  isplitr
                  · ipureintro; simp [hk]
                  unfold csDecSt
                  iexists _
                  iframe Hl
                  rw [hjeq]
                  try simp only
                  iframe

      · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 2 ∧ T = 2) ∨ (N = 3 ∧ T = 0) ∨ (N = 3 ∧ T = 2) ∨ (N = 4 ∧ T = 0) ∨ (N = 4 ∧ T = 2) ∨ (N = 5 ∧ T = 0)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
            | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
            | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
            | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
            | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
            | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
            | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := csDecStep_unknown c N T bs hnk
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
          unfold csDecSt
          iexists v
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
          unfold csDecSt
          iexists _
          iframe Hl
          simp at hN; rw [← hN, hks]
          simp only
          iframe
  · wp_if_destruct
    · exfalso; contradiction
    · wp_if_destruct
      · wp_if_destruct
        · -- `Learners`, a varint
          rw [← hN, ← hT]
          wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
          cases hrv : EtcdGrove.Wire.readVarint bs with
          | none =>
            rw [hrv] at Hr; subst Hr
            wp_auto
            iapply HΦ
            rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_learners0, hrv]
            simp only [Option.map_none]
            iframe Hb
            isplitr
            · ipureintro; trivial
            iexists c
            unfold csDecSt
            iexists v
            iframe
          | some q =>
            obtain ⟨xv, r⟩ := q
            rw [hrv] at Hr
            obtain ⟨rfl, hx, hk⟩ := Hr
            wp_auto
            have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
            wp_apply wp_slice_literal (V := w64) [x]
            isplitr
            · ipureintro; rfl
            iintro %sl1 ⟨Hsl1, -⟩
            wp_apply wp_slice_append $$ [$H_learners $H_learnersc $Hsl1] as %sl' ⟨H_learners, H_learnersc, -⟩
            iapply HΦ
            rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_learners0, hrv]
            simp only [Option.map_some]
            iframe Hb
            isplitr
            · ipureintro; simp [hk]
            unfold csDecSt
            iexists _
            iframe Hl
            rw [hxv]
            iframe
        · wp_if_destruct
          · -- `Learners`, packed
            rw [← hN, ← hT]
            wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
            rw [show uint.nat (W64 2) = 2 from rfl, csDecStep_learners2]
            cases hrl : EtcdGrove.Wire.readLen bs with
            | none =>
              simp only [Option.bind_none]
              icases HR with ⟨%Hok, Hb⟩
              subst Hok
              wp_auto
              iapply HΦ
              iframe Hb
              isplitr
              · ipureintro; trivial
              iexists c
              unfold csDecSt
              iexists v
              iframe
            | some q =>
              obtain ⟨body, r⟩ := q
              simp only [Option.bind_some]
              icases HR with ⟨%Hok, Hs, Hw⟩
              obtain ⟨rfl, hk⟩ := Hok
              have hbl : body.length ≤ bs.length := by
                obtain ⟨m, r0, hv, hm, hb, -⟩ := EtcdGrove.Wire.readLen_some hrl
                have := EtcdGrove.Wire.readVarint_suffix hv
                rw [hb, List.length_take]; omega
              ihave %Hsl := ownSlice_len _ _ _ $$ Hs
              have hbz : (body.length : Int) = sint.Z sv.len := by
                have := Hsl.1
                rw [show sint.nat sv.len = (sint.Z sv.len).toNat from rfl] at this
                have := Hsl.2
                omega
              ihave %Hvl := ownSlice_len _ _ _ $$ H_learners
              wp_auto
              ihave HC : (∃ (iv cv : w64) (cb : w8), "i" ∷ i_ptr ↦ iv ∗ "count" ∷ count_ptr ↦ cv ∗ "c" ∷ c_ptr ↦ cb ∗
                  "Hs" ∷ sv ↦*{dq} body ∗
                  "%Hc" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ body.length ∧ 0 ≤ sint.Z cv ∧ sint.Z cv ≤ sint.Z iv⌝ : IProp GF)
                  $$ [i count c Hs]
              · iexists (W64 0), (W64 0), _
                iframe
                ipureintro
                refine ⟨by decide, by simp, by decide, by decide⟩
              wp_for HC
              obtain ⟨hi0, hi1, hc0, hc1⟩ := Hc
              wp_if_destruct
              · have hlt := Hif
                have ha := sint_add_one_lt iv sv.len hi0 hlt
                have hc := sint_add_one_lt cv sv.len hc0 (Int.lt_of_le_of_lt hc1 hlt)
                have hi : (sint.Z iv).toNat < body.length := by
                  rw [Hsl.1]; show (sint.Z iv).toNat < (sint.Z sv.len).toNat; omega
                obtain ⟨bt, hbt⟩ : ∃ bt, body[(sint.Z iv).toNat]? = some bt := ⟨_, List.getElem?_eq_getElem hi⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi0, Hif⟩)]
                wp_apply (wp_load_slice_index sv (sint.Z iv) body dq bt hi0) $$ [$Hs] as Hs
                · ipureintro; exact hbt
                wp_if_destruct
                · wp_for_post
                  iframe
                  iexists (iv + W64 1), (cv + W64 1), bt
                  iframe
                  ipureintro
                  rw [ha, hc]
                  refine ⟨by omega, by omega, by omega, by omega⟩
                · wp_for_post
                  iframe
                  iexists (iv + W64 1), cv, bt
                  iframe
                  ipureintro
                  rw [ha]
                  refine ⟨by omega, by omega, by omega, by omega⟩
              · have hcv : sint.Z cv ≤ body.length := by omega
                have hsum : c.learners.length + body.length < 2 ^ 63 := by unfold csLen at hlen; omega
                wp_if_destruct
                · -- the list copied into a slice of `count` more capacity
                  have h1 : (c.learners.length : Int) = sint.Z v.Learners'.len := by
                    have := Hvl.1
                    rw [show sint.nat v.Learners'.len = (sint.Z v.Learners'.len).toNat from rfl] at this
                    have := Hvl.2
                    omega
                  have hcap : 0 ≤ sint.Z v.Learners'.len ∧ sint.Z v.Learners'.len ≤ sint.Z (v.Learners'.len + cv) := by
                    constructor <;> word
                  wp_apply (wp_slice_make3 (V := w64) v.Learners'.len (v.Learners'.len + cv) hcap) as %g ⟨Hg, Hgcap, %Hgc⟩
                  wp_apply (wp_slice_copy g _ v.Learners' c.learners (DFrac.own 1)) $$ [$Hg $H_learners] as %nc ⟨%Hnc, Hg, Hold⟩
                  have hrep : (c.learners.take (List.replicate (sint.nat v.Learners'.len) (zero_val w64)).length ++
                      (List.replicate (sint.nat v.Learners'.len) (zero_val w64)).drop c.learners.length) = c.learners := by
                    rw [List.length_replicate, ← Hvl.1, List.take_length]
                    simp [Hvl.1]
                  rw [hrep]
                  iclear Hold H_learnersc
                  -- (dropped before the loop: with them in context, the declaration's nested `word`/`omega` proofs
                  -- were abstracted into auxiliary lemmas the kernel then refused, an application type mismatch)
                  clear hrep Hnc Hgc hcap h1
                  ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                      "Hsl" ∷ sl ↦* (c.learners ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                      "Hback" ∷ (sl ↦* (c.learners ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                        g ↦* c.learners ∗ ownSliceCap w64 g (DFrac.own 1)) ∗
                      "Hs" ∷ sv ↦*{dq} body ∗
                      "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                        (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                          (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                            (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s Hg Hgcap Hs]
                  · iexists (W64 0), g, []
                    simp only [List.append_nil]
                    iframe
                    isplitr
                    · iintro H; iexact H
                    ipureintro
                    refine ⟨by simp, ?_⟩
                    simp
                  wp_for HJ
                  obtain ⟨hj0, hjeq⟩ := Hj
                  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
                  wp_if_destruct
                  · -- an iteration
                    have hjl : uint.nat jv < body.length := by word
                    have hsu : sint.nat jv = uint.nat jv := by word
                    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                    icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                    rw [hsu]
                    wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                    ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                    · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                      rw [hsu]
                      iframe
                    have hne : body.drop (uint.nat jv) ≠ [] := by
                      intro e; have := congrArg List.length e; simp at this; omega
                    have hstep := packedVarints_step _ hne
                    have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                    cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                    | none =>
                      rw [hrv] at Hr; subst Hr
                      rw [hrv] at hstep
                      have hnone : packedVarints (body.length + 1) body = none := by
                        rw [hstep, Option.map_none] at hjeq
                        cases hp : packedVarints (body.length + 1) body
                        · rfl
                        · rw [hp] at hjeq; simp at hjeq
                      wp_auto
                      wp_for_post
                      icases Hback $$ [$Hsl $Hslc] with ⟨Hg, Hgcap⟩
                      ihave Hb := Hw $$ Hs
                      iapply HΦ
                      rw [hnone]
                      simp only [Option.map_none]
                      iframe Hb
                      isplitr
                      · ipureintro; trivial
                      iexists c
                      unfold csDecSt
                      iexists _
                      iframe Hl
                      try simp only
                      iframe
                    | some q =>
                      obtain ⟨xv, r2⟩ := q
                      rw [hrv] at Hr
                      obtain ⟨rfl, hx, hk2⟩ := Hr
                      rw [hrv] at hstep
                      simp only at hstep
                      have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                      have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                      have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                      have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                        word
                      have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                        rw [hj', ← List.drop_drop, ← hr2]
                      wp_auto
                      wp_apply wp_slice_literal (V := w64) [x]
                      isplitr
                      · ipureintro; rfl
                      iintro %sl1 ⟨Hsl1, -⟩
                      wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                      wp_for_post
                      iframe
                      iexists (jv + k2), sl', pre ++ [x]
                      rw [← List.append_assoc]
                      iframe
                      isplitl [Hback Hundo]
                      · iintro H; iapply Hback; iapply Hundo; iexact H
                      ipureintro
                      refine ⟨?_, ?_⟩
                      · rw [hj']; omega
                      · rw [hjeq, hstep, hdr, Option.map_map]
                        congr 1
                        funext ns
                        simp [hxv]
                  · -- the end of the packed record
                    have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                    rw [hend] at hjeq
                    cases hpv : packedVarints (body.length + 1) body with
                    | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                    | some ns =>
                      rw [hpv] at hjeq
                      simp [packedVarints] at hjeq
                      ihave Hb := Hw $$ Hs
                      iapply HΦ
                      simp only [Option.map_some]
                      iframe Hb
                      isplitr
                      · ipureintro; simp [hk]
                      unfold csDecSt
                      iexists _
                      iframe Hl
                      rw [hjeq]
                      try simp only
                      iframe
                · ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                      "Hsl" ∷ sl ↦* (c.learners ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                      "Hback" ∷ (sl ↦* (c.learners ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                        v.Learners' ↦* c.learners ∗ ownSliceCap w64 v.Learners' (DFrac.own 1)) ∗
                      "Hs" ∷ sv ↦*{dq} body ∗
                      "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                        (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                          (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                            (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s H_learners H_learnersc Hs]
                  · iexists (W64 0), v.Learners', []
                    simp only [List.append_nil]
                    iframe
                    isplitr
                    · iintro H; iexact H
                    ipureintro
                    refine ⟨by simp, ?_⟩
                    simp
                  wp_for HJ
                  obtain ⟨hj0, hjeq⟩ := Hj
                  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
                  wp_if_destruct
                  · -- an iteration
                    have hjl : uint.nat jv < body.length := by word
                    have hsu : sint.nat jv = uint.nat jv := by word
                    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                    icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                    rw [hsu]
                    wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                    ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                    · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                      rw [hsu]
                      iframe
                    have hne : body.drop (uint.nat jv) ≠ [] := by
                      intro e; have := congrArg List.length e; simp at this; omega
                    have hstep := packedVarints_step _ hne
                    have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                    cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                    | none =>
                      rw [hrv] at Hr; subst Hr
                      rw [hrv] at hstep
                      have hnone : packedVarints (body.length + 1) body = none := by
                        rw [hstep, Option.map_none] at hjeq
                        cases hp : packedVarints (body.length + 1) body
                        · rfl
                        · rw [hp] at hjeq; simp at hjeq
                      wp_auto
                      wp_for_post
                      icases Hback $$ [$Hsl $Hslc] with ⟨H_learners, H_learnersc⟩
                      ihave Hb := Hw $$ Hs
                      iapply HΦ
                      rw [hnone]
                      simp only [Option.map_none]
                      iframe Hb
                      isplitr
                      · ipureintro; trivial
                      iexists c
                      unfold csDecSt
                      iexists _
                      iframe Hl
                      try simp only
                      iframe
                    | some q =>
                      obtain ⟨xv, r2⟩ := q
                      rw [hrv] at Hr
                      obtain ⟨rfl, hx, hk2⟩ := Hr
                      rw [hrv] at hstep
                      simp only at hstep
                      have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                      have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                      have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                      have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                        word
                      have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                        rw [hj', ← List.drop_drop, ← hr2]
                      wp_auto
                      wp_apply wp_slice_literal (V := w64) [x]
                      isplitr
                      · ipureintro; rfl
                      iintro %sl1 ⟨Hsl1, -⟩
                      wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                      wp_for_post
                      iframe
                      iexists (jv + k2), sl', pre ++ [x]
                      rw [← List.append_assoc]
                      iframe
                      isplitl [Hback Hundo]
                      · iintro H; iapply Hback; iapply Hundo; iexact H
                      ipureintro
                      refine ⟨?_, ?_⟩
                      · rw [hj']; omega
                      · rw [hjeq, hstep, hdr, Option.map_map]
                        congr 1
                        funext ns
                        simp [hxv]
                  · -- the end of the packed record
                    have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                    rw [hend] at hjeq
                    cases hpv : packedVarints (body.length + 1) body with
                    | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                    | some ns =>
                      rw [hpv] at hjeq
                      simp [packedVarints] at hjeq
                      ihave Hb := Hw $$ Hs
                      iapply HΦ
                      simp only [Option.map_some]
                      iframe Hb
                      isplitr
                      · ipureintro; simp [hk]
                      unfold csDecSt
                      iexists _
                      iframe Hl
                      rw [hjeq]
                      try simp only
                      iframe

          · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 2 ∧ T = 2) ∨ (N = 3 ∧ T = 0) ∨ (N = 3 ∧ T = 2) ∨ (N = 4 ∧ T = 0) ∨ (N = 4 ∧ T = 2) ∨ (N = 5 ∧ T = 0)) := by
              intro h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals first
                | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                | word
            wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
            have hU := csDecStep_unknown c N T bs hnk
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
              unfold csDecSt
              iexists v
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
              unfold csDecSt
              iexists _
              iframe Hl
              simp at hN; rw [← hN, hks]
              simp only
              iframe
      · wp_if_destruct
        · exfalso; contradiction
        · wp_if_destruct
          · wp_if_destruct
            · -- `VotersOutgoing`, a varint
              rw [← hN, ← hT]
              wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
              cases hrv : EtcdGrove.Wire.readVarint bs with
              | none =>
                rw [hrv] at Hr; subst Hr
                wp_auto
                iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_votersOutgoing0, hrv]
                simp only [Option.map_none]
                iframe Hb
                isplitr
                · ipureintro; trivial
                iexists c
                unfold csDecSt
                iexists v
                iframe
              | some q =>
                obtain ⟨xv, r⟩ := q
                rw [hrv] at Hr
                obtain ⟨rfl, hx, hk⟩ := Hr
                wp_auto
                have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                wp_apply wp_slice_literal (V := w64) [x]
                isplitr
                · ipureintro; rfl
                iintro %sl1 ⟨Hsl1, -⟩
                wp_apply wp_slice_append $$ [$H_votersOutgoing $H_votersOutgoingc $Hsl1] as %sl' ⟨H_votersOutgoing, H_votersOutgoingc, -⟩
                iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_votersOutgoing0, hrv]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                unfold csDecSt
                iexists _
                iframe Hl
                rw [hxv]
                iframe
            · wp_if_destruct
              · -- `VotersOutgoing`, packed
                rw [← hN, ← hT]
                wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 2) = 2 from rfl, csDecStep_votersOutgoing2]
                cases hrl : EtcdGrove.Wire.readLen bs with
                | none =>
                  simp only [Option.bind_none]
                  icases HR with ⟨%Hok, Hb⟩
                  subst Hok
                  wp_auto
                  iapply HΦ
                  iframe Hb
                  isplitr
                  · ipureintro; trivial
                  iexists c
                  unfold csDecSt
                  iexists v
                  iframe
                | some q =>
                  obtain ⟨body, r⟩ := q
                  simp only [Option.bind_some]
                  icases HR with ⟨%Hok, Hs, Hw⟩
                  obtain ⟨rfl, hk⟩ := Hok
                  have hbl : body.length ≤ bs.length := by
                    obtain ⟨m, r0, hv, hm, hb, -⟩ := EtcdGrove.Wire.readLen_some hrl
                    have := EtcdGrove.Wire.readVarint_suffix hv
                    rw [hb, List.length_take]; omega
                  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
                  have hbz : (body.length : Int) = sint.Z sv.len := by
                    have := Hsl.1
                    rw [show sint.nat sv.len = (sint.Z sv.len).toNat from rfl] at this
                    have := Hsl.2
                    omega
                  ihave %Hvl := ownSlice_len _ _ _ $$ H_votersOutgoing
                  wp_auto
                  ihave HC : (∃ (iv cv : w64) (cb : w8), "i" ∷ i_ptr ↦ iv ∗ "count" ∷ count_ptr ↦ cv ∗ "c" ∷ c_ptr ↦ cb ∗
                      "Hs" ∷ sv ↦*{dq} body ∗
                      "%Hc" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ body.length ∧ 0 ≤ sint.Z cv ∧ sint.Z cv ≤ sint.Z iv⌝ : IProp GF)
                      $$ [i count c Hs]
                  · iexists (W64 0), (W64 0), _
                    iframe
                    ipureintro
                    refine ⟨by decide, by simp, by decide, by decide⟩
                  wp_for HC
                  obtain ⟨hi0, hi1, hc0, hc1⟩ := Hc
                  wp_if_destruct
                  · have hlt := Hif
                    have ha := sint_add_one_lt iv sv.len hi0 hlt
                    have hc := sint_add_one_lt cv sv.len hc0 (Int.lt_of_le_of_lt hc1 hlt)
                    have hi : (sint.Z iv).toNat < body.length := by
                      rw [Hsl.1]; show (sint.Z iv).toNat < (sint.Z sv.len).toNat; omega
                    obtain ⟨bt, hbt⟩ : ∃ bt, body[(sint.Z iv).toNat]? = some bt := ⟨_, List.getElem?_eq_getElem hi⟩
                    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi0, Hif⟩)]
                    wp_apply (wp_load_slice_index sv (sint.Z iv) body dq bt hi0) $$ [$Hs] as Hs
                    · ipureintro; exact hbt
                    wp_if_destruct
                    · wp_for_post
                      iframe
                      iexists (iv + W64 1), (cv + W64 1), bt
                      iframe
                      ipureintro
                      rw [ha, hc]
                      refine ⟨by omega, by omega, by omega, by omega⟩
                    · wp_for_post
                      iframe
                      iexists (iv + W64 1), cv, bt
                      iframe
                      ipureintro
                      rw [ha]
                      refine ⟨by omega, by omega, by omega, by omega⟩
                  · have hcv : sint.Z cv ≤ body.length := by omega
                    have hsum : c.votersOutgoing.length + body.length < 2 ^ 63 := by unfold csLen at hlen; omega
                    wp_if_destruct
                    · -- the list copied into a slice of `count` more capacity
                      have h1 : (c.votersOutgoing.length : Int) = sint.Z v.VotersOutgoing'.len := by
                        have := Hvl.1
                        rw [show sint.nat v.VotersOutgoing'.len = (sint.Z v.VotersOutgoing'.len).toNat from rfl] at this
                        have := Hvl.2
                        omega
                      have hcap : 0 ≤ sint.Z v.VotersOutgoing'.len ∧ sint.Z v.VotersOutgoing'.len ≤ sint.Z (v.VotersOutgoing'.len + cv) := by
                        constructor <;> word
                      wp_apply (wp_slice_make3 (V := w64) v.VotersOutgoing'.len (v.VotersOutgoing'.len + cv) hcap) as %g ⟨Hg, Hgcap, %Hgc⟩
                      wp_apply (wp_slice_copy g _ v.VotersOutgoing' c.votersOutgoing (DFrac.own 1)) $$ [$Hg $H_votersOutgoing] as %nc ⟨%Hnc, Hg, Hold⟩
                      have hrep : (c.votersOutgoing.take (List.replicate (sint.nat v.VotersOutgoing'.len) (zero_val w64)).length ++
                          (List.replicate (sint.nat v.VotersOutgoing'.len) (zero_val w64)).drop c.votersOutgoing.length) = c.votersOutgoing := by
                        rw [List.length_replicate, ← Hvl.1, List.take_length]
                        simp [Hvl.1]
                      rw [hrep]
                      iclear Hold H_votersOutgoingc
                      -- (dropped before the loop: with them in context, the declaration's nested `word`/`omega` proofs
                      -- were abstracted into auxiliary lemmas the kernel then refused, an application type mismatch)
                      clear hrep Hnc Hgc hcap h1
                      ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                          "Hsl" ∷ sl ↦* (c.votersOutgoing ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                          "Hback" ∷ (sl ↦* (c.votersOutgoing ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                            g ↦* c.votersOutgoing ∗ ownSliceCap w64 g (DFrac.own 1)) ∗
                          "Hs" ∷ sv ↦*{dq} body ∗
                          "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                            (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                              (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                                (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s Hg Hgcap Hs]
                      · iexists (W64 0), g, []
                        simp only [List.append_nil]
                        iframe
                        isplitr
                        · iintro H; iexact H
                        ipureintro
                        refine ⟨by simp, ?_⟩
                        simp
                      wp_for HJ
                      obtain ⟨hj0, hjeq⟩ := Hj
                      ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
                      wp_if_destruct
                      · -- an iteration
                        have hjl : uint.nat jv < body.length := by word
                        have hsu : sint.nat jv = uint.nat jv := by word
                        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                        icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                        rw [hsu]
                        wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                        ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                        · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                          rw [hsu]
                          iframe
                        have hne : body.drop (uint.nat jv) ≠ [] := by
                          intro e; have := congrArg List.length e; simp at this; omega
                        have hstep := packedVarints_step _ hne
                        have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                        cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                        | none =>
                          rw [hrv] at Hr; subst Hr
                          rw [hrv] at hstep
                          have hnone : packedVarints (body.length + 1) body = none := by
                            rw [hstep, Option.map_none] at hjeq
                            cases hp : packedVarints (body.length + 1) body
                            · rfl
                            · rw [hp] at hjeq; simp at hjeq
                          wp_auto
                          wp_for_post
                          icases Hback $$ [$Hsl $Hslc] with ⟨Hg, Hgcap⟩
                          ihave Hb := Hw $$ Hs
                          iapply HΦ
                          rw [hnone]
                          simp only [Option.map_none]
                          iframe Hb
                          isplitr
                          · ipureintro; trivial
                          iexists c
                          unfold csDecSt
                          iexists _
                          iframe Hl
                          try simp only
                          iframe
                        | some q =>
                          obtain ⟨xv, r2⟩ := q
                          rw [hrv] at Hr
                          obtain ⟨rfl, hx, hk2⟩ := Hr
                          rw [hrv] at hstep
                          simp only at hstep
                          have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                          have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                          have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                          have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                            word
                          have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                            rw [hj', ← List.drop_drop, ← hr2]
                          wp_auto
                          wp_apply wp_slice_literal (V := w64) [x]
                          isplitr
                          · ipureintro; rfl
                          iintro %sl1 ⟨Hsl1, -⟩
                          wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                          wp_for_post
                          iframe
                          iexists (jv + k2), sl', pre ++ [x]
                          rw [← List.append_assoc]
                          iframe
                          isplitl [Hback Hundo]
                          · iintro H; iapply Hback; iapply Hundo; iexact H
                          ipureintro
                          refine ⟨?_, ?_⟩
                          · rw [hj']; omega
                          · rw [hjeq, hstep, hdr, Option.map_map]
                            congr 1
                            funext ns
                            simp [hxv]
                      · -- the end of the packed record
                        have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                        rw [hend] at hjeq
                        cases hpv : packedVarints (body.length + 1) body with
                        | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                        | some ns =>
                          rw [hpv] at hjeq
                          simp [packedVarints] at hjeq
                          ihave Hb := Hw $$ Hs
                          iapply HΦ
                          simp only [Option.map_some]
                          iframe Hb
                          isplitr
                          · ipureintro; simp [hk]
                          unfold csDecSt
                          iexists _
                          iframe Hl
                          rw [hjeq]
                          try simp only
                          iframe
                    · ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                          "Hsl" ∷ sl ↦* (c.votersOutgoing ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                          "Hback" ∷ (sl ↦* (c.votersOutgoing ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                            v.VotersOutgoing' ↦* c.votersOutgoing ∗ ownSliceCap w64 v.VotersOutgoing' (DFrac.own 1)) ∗
                          "Hs" ∷ sv ↦*{dq} body ∗
                          "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                            (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                              (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                                (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s H_votersOutgoing H_votersOutgoingc Hs]
                      · iexists (W64 0), v.VotersOutgoing', []
                        simp only [List.append_nil]
                        iframe
                        isplitr
                        · iintro H; iexact H
                        ipureintro
                        refine ⟨by simp, ?_⟩
                        simp
                      wp_for HJ
                      obtain ⟨hj0, hjeq⟩ := Hj
                      ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
                      wp_if_destruct
                      · -- an iteration
                        have hjl : uint.nat jv < body.length := by word
                        have hsu : sint.nat jv = uint.nat jv := by word
                        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                        icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                        rw [hsu]
                        wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                        ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                        · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                          rw [hsu]
                          iframe
                        have hne : body.drop (uint.nat jv) ≠ [] := by
                          intro e; have := congrArg List.length e; simp at this; omega
                        have hstep := packedVarints_step _ hne
                        have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                        cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                        | none =>
                          rw [hrv] at Hr; subst Hr
                          rw [hrv] at hstep
                          have hnone : packedVarints (body.length + 1) body = none := by
                            rw [hstep, Option.map_none] at hjeq
                            cases hp : packedVarints (body.length + 1) body
                            · rfl
                            · rw [hp] at hjeq; simp at hjeq
                          wp_auto
                          wp_for_post
                          icases Hback $$ [$Hsl $Hslc] with ⟨H_votersOutgoing, H_votersOutgoingc⟩
                          ihave Hb := Hw $$ Hs
                          iapply HΦ
                          rw [hnone]
                          simp only [Option.map_none]
                          iframe Hb
                          isplitr
                          · ipureintro; trivial
                          iexists c
                          unfold csDecSt
                          iexists _
                          iframe Hl
                          try simp only
                          iframe
                        | some q =>
                          obtain ⟨xv, r2⟩ := q
                          rw [hrv] at Hr
                          obtain ⟨rfl, hx, hk2⟩ := Hr
                          rw [hrv] at hstep
                          simp only at hstep
                          have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                          have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                          have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                          have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                            word
                          have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                            rw [hj', ← List.drop_drop, ← hr2]
                          wp_auto
                          wp_apply wp_slice_literal (V := w64) [x]
                          isplitr
                          · ipureintro; rfl
                          iintro %sl1 ⟨Hsl1, -⟩
                          wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                          wp_for_post
                          iframe
                          iexists (jv + k2), sl', pre ++ [x]
                          rw [← List.append_assoc]
                          iframe
                          isplitl [Hback Hundo]
                          · iintro H; iapply Hback; iapply Hundo; iexact H
                          ipureintro
                          refine ⟨?_, ?_⟩
                          · rw [hj']; omega
                          · rw [hjeq, hstep, hdr, Option.map_map]
                            congr 1
                            funext ns
                            simp [hxv]
                      · -- the end of the packed record
                        have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                        rw [hend] at hjeq
                        cases hpv : packedVarints (body.length + 1) body with
                        | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                        | some ns =>
                          rw [hpv] at hjeq
                          simp [packedVarints] at hjeq
                          ihave Hb := Hw $$ Hs
                          iapply HΦ
                          simp only [Option.map_some]
                          iframe Hb
                          isplitr
                          · ipureintro; simp [hk]
                          unfold csDecSt
                          iexists _
                          iframe Hl
                          rw [hjeq]
                          try simp only
                          iframe

              · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 2 ∧ T = 2) ∨ (N = 3 ∧ T = 0) ∨ (N = 3 ∧ T = 2) ∨ (N = 4 ∧ T = 0) ∨ (N = 4 ∧ T = 2) ∨ (N = 5 ∧ T = 0)) := by
                  intro h
                  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  all_goals first
                    | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                    | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                    | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                    | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                    | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                    | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                    | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                    | word
                wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                have hU := csDecStep_unknown c N T bs hnk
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
                  unfold csDecSt
                  iexists v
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
                  unfold csDecSt
                  iexists _
                  iframe Hl
                  simp at hN; rw [← hN, hks]
                  simp only
                  iframe
          · wp_if_destruct
            · exfalso; contradiction
            · wp_if_destruct
              · wp_if_destruct
                · -- `LearnersNext`, a varint
                  rw [← hN, ← hT]
                  wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
                  cases hrv : EtcdGrove.Wire.readVarint bs with
                  | none =>
                    rw [hrv] at Hr; subst Hr
                    wp_auto
                    iapply HΦ
                    rw [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_learnersNext0, hrv]
                    simp only [Option.map_none]
                    iframe Hb
                    isplitr
                    · ipureintro; trivial
                    iexists c
                    unfold csDecSt
                    iexists v
                    iframe
                  | some q =>
                    obtain ⟨xv, r⟩ := q
                    rw [hrv] at Hr
                    obtain ⟨rfl, hx, hk⟩ := Hr
                    wp_auto
                    have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                    wp_apply wp_slice_literal (V := w64) [x]
                    isplitr
                    · ipureintro; rfl
                    iintro %sl1 ⟨Hsl1, -⟩
                    wp_apply wp_slice_append $$ [$H_learnersNext $H_learnersNextc $Hsl1] as %sl' ⟨H_learnersNext, H_learnersNextc, -⟩
                    iapply HΦ
                    rw [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_learnersNext0, hrv]
                    simp only [Option.map_some]
                    iframe Hb
                    isplitr
                    · ipureintro; simp [hk]
                    unfold csDecSt
                    iexists _
                    iframe Hl
                    rw [hxv]
                    iframe
                · wp_if_destruct
                  · -- `LearnersNext`, packed
                    rw [← hN, ← hT]
                    wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
                    rw [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 2) = 2 from rfl, csDecStep_learnersNext2]
                    cases hrl : EtcdGrove.Wire.readLen bs with
                    | none =>
                      simp only [Option.bind_none]
                      icases HR with ⟨%Hok, Hb⟩
                      subst Hok
                      wp_auto
                      iapply HΦ
                      iframe Hb
                      isplitr
                      · ipureintro; trivial
                      iexists c
                      unfold csDecSt
                      iexists v
                      iframe
                    | some q =>
                      obtain ⟨body, r⟩ := q
                      simp only [Option.bind_some]
                      icases HR with ⟨%Hok, Hs, Hw⟩
                      obtain ⟨rfl, hk⟩ := Hok
                      have hbl : body.length ≤ bs.length := by
                        obtain ⟨m, r0, hv, hm, hb, -⟩ := EtcdGrove.Wire.readLen_some hrl
                        have := EtcdGrove.Wire.readVarint_suffix hv
                        rw [hb, List.length_take]; omega
                      ihave %Hsl := ownSlice_len _ _ _ $$ Hs
                      have hbz : (body.length : Int) = sint.Z sv.len := by
                        have := Hsl.1
                        rw [show sint.nat sv.len = (sint.Z sv.len).toNat from rfl] at this
                        have := Hsl.2
                        omega
                      ihave %Hvl := ownSlice_len _ _ _ $$ H_learnersNext
                      wp_auto
                      ihave HC : (∃ (iv cv : w64) (cb : w8), "i" ∷ i_ptr ↦ iv ∗ "count" ∷ count_ptr ↦ cv ∗ "c" ∷ c_ptr ↦ cb ∗
                          "Hs" ∷ sv ↦*{dq} body ∗
                          "%Hc" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ body.length ∧ 0 ≤ sint.Z cv ∧ sint.Z cv ≤ sint.Z iv⌝ : IProp GF)
                          $$ [i count c Hs]
                      · iexists (W64 0), (W64 0), _
                        iframe
                        ipureintro
                        refine ⟨by decide, by simp, by decide, by decide⟩
                      wp_for HC
                      obtain ⟨hi0, hi1, hc0, hc1⟩ := Hc
                      wp_if_destruct
                      · have hlt := Hif
                        have ha := sint_add_one_lt iv sv.len hi0 hlt
                        have hc := sint_add_one_lt cv sv.len hc0 (Int.lt_of_le_of_lt hc1 hlt)
                        have hi : (sint.Z iv).toNat < body.length := by
                          rw [Hsl.1]; show (sint.Z iv).toNat < (sint.Z sv.len).toNat; omega
                        obtain ⟨bt, hbt⟩ : ∃ bt, body[(sint.Z iv).toNat]? = some bt := ⟨_, List.getElem?_eq_getElem hi⟩
                        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi0, Hif⟩)]
                        wp_apply (wp_load_slice_index sv (sint.Z iv) body dq bt hi0) $$ [$Hs] as Hs
                        · ipureintro; exact hbt
                        wp_if_destruct
                        · wp_for_post
                          iframe
                          iexists (iv + W64 1), (cv + W64 1), bt
                          iframe
                          ipureintro
                          rw [ha, hc]
                          refine ⟨by omega, by omega, by omega, by omega⟩
                        · wp_for_post
                          iframe
                          iexists (iv + W64 1), cv, bt
                          iframe
                          ipureintro
                          rw [ha]
                          refine ⟨by omega, by omega, by omega, by omega⟩
                      · have hcv : sint.Z cv ≤ body.length := by omega
                        have hsum : c.learnersNext.length + body.length < 2 ^ 63 := by unfold csLen at hlen; omega
                        wp_if_destruct
                        · -- the list copied into a slice of `count` more capacity
                          have h1 : (c.learnersNext.length : Int) = sint.Z v.LearnersNext'.len := by
                            have := Hvl.1
                            rw [show sint.nat v.LearnersNext'.len = (sint.Z v.LearnersNext'.len).toNat from rfl] at this
                            have := Hvl.2
                            omega
                          have hcap : 0 ≤ sint.Z v.LearnersNext'.len ∧ sint.Z v.LearnersNext'.len ≤ sint.Z (v.LearnersNext'.len + cv) := by
                            constructor <;> word
                          wp_apply (wp_slice_make3 (V := w64) v.LearnersNext'.len (v.LearnersNext'.len + cv) hcap) as %g ⟨Hg, Hgcap, %Hgc⟩
                          wp_apply (wp_slice_copy g _ v.LearnersNext' c.learnersNext (DFrac.own 1)) $$ [$Hg $H_learnersNext] as %nc ⟨%Hnc, Hg, Hold⟩
                          have hrep : (c.learnersNext.take (List.replicate (sint.nat v.LearnersNext'.len) (zero_val w64)).length ++
                              (List.replicate (sint.nat v.LearnersNext'.len) (zero_val w64)).drop c.learnersNext.length) = c.learnersNext := by
                            rw [List.length_replicate, ← Hvl.1, List.take_length]
                            simp [Hvl.1]
                          rw [hrep]
                          iclear Hold H_learnersNextc
                          -- (dropped before the loop: with them in context, the declaration's nested `word`/`omega` proofs
                          -- were abstracted into auxiliary lemmas the kernel then refused, an application type mismatch)
                          clear hrep Hnc Hgc hcap h1
                          ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                              "Hsl" ∷ sl ↦* (c.learnersNext ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                              "Hback" ∷ (sl ↦* (c.learnersNext ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                                g ↦* c.learnersNext ∗ ownSliceCap w64 g (DFrac.own 1)) ∗
                              "Hs" ∷ sv ↦*{dq} body ∗
                              "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                                (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                                  (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                                    (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s Hg Hgcap Hs]
                          · iexists (W64 0), g, []
                            simp only [List.append_nil]
                            iframe
                            isplitr
                            · iintro H; iexact H
                            ipureintro
                            refine ⟨by simp, ?_⟩
                            simp
                          wp_for HJ
                          obtain ⟨hj0, hjeq⟩ := Hj
                          ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
                          wp_if_destruct
                          · -- an iteration
                            have hjl : uint.nat jv < body.length := by word
                            have hsu : sint.nat jv = uint.nat jv := by word
                            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                            icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                            rw [hsu]
                            wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                            ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                            · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                              rw [hsu]
                              iframe
                            have hne : body.drop (uint.nat jv) ≠ [] := by
                              intro e; have := congrArg List.length e; simp at this; omega
                            have hstep := packedVarints_step _ hne
                            have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                            cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                            | none =>
                              rw [hrv] at Hr; subst Hr
                              rw [hrv] at hstep
                              have hnone : packedVarints (body.length + 1) body = none := by
                                rw [hstep, Option.map_none] at hjeq
                                cases hp : packedVarints (body.length + 1) body
                                · rfl
                                · rw [hp] at hjeq; simp at hjeq
                              wp_auto
                              wp_for_post
                              icases Hback $$ [$Hsl $Hslc] with ⟨Hg, Hgcap⟩
                              ihave Hb := Hw $$ Hs
                              iapply HΦ
                              rw [hnone]
                              simp only [Option.map_none]
                              iframe Hb
                              isplitr
                              · ipureintro; trivial
                              iexists c
                              unfold csDecSt
                              iexists _
                              iframe Hl
                              try simp only
                              iframe
                            | some q =>
                              obtain ⟨xv, r2⟩ := q
                              rw [hrv] at Hr
                              obtain ⟨rfl, hx, hk2⟩ := Hr
                              rw [hrv] at hstep
                              simp only at hstep
                              have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                              have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                              have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                              have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                                word
                              have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                                rw [hj', ← List.drop_drop, ← hr2]
                              wp_auto
                              wp_apply wp_slice_literal (V := w64) [x]
                              isplitr
                              · ipureintro; rfl
                              iintro %sl1 ⟨Hsl1, -⟩
                              wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                              wp_for_post
                              iframe
                              iexists (jv + k2), sl', pre ++ [x]
                              rw [← List.append_assoc]
                              iframe
                              isplitl [Hback Hundo]
                              · iintro H; iapply Hback; iapply Hundo; iexact H
                              ipureintro
                              refine ⟨?_, ?_⟩
                              · rw [hj']; omega
                              · rw [hjeq, hstep, hdr, Option.map_map]
                                congr 1
                                funext ns
                                simp [hxv]
                          · -- the end of the packed record
                            have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                            rw [hend] at hjeq
                            cases hpv : packedVarints (body.length + 1) body with
                            | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                            | some ns =>
                              rw [hpv] at hjeq
                              simp [packedVarints] at hjeq
                              ihave Hb := Hw $$ Hs
                              iapply HΦ
                              simp only [Option.map_some]
                              iframe Hb
                              isplitr
                              · ipureintro; simp [hk]
                              unfold csDecSt
                              iexists _
                              iframe Hl
                              rw [hjeq]
                              try simp only
                              iframe
                        · ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w64), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                              "Hsl" ∷ sl ↦* (c.learnersNext ++ pre) ∗ "Hslc" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
                              "Hback" ∷ (sl ↦* (c.learnersNext ++ pre) ∗ ownSliceCap w64 sl (DFrac.own 1) -∗
                                v.LearnersNext' ↦* c.learnersNext ∗ ownSliceCap w64 v.LearnersNext' (DFrac.own 1)) ∗
                              "Hs" ∷ sv ↦*{dq} body ∗
                              "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                                (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 64)) =
                                  (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                                    (fun ns => pre ++ ns.map (BitVec.ofNat 64))⌝ : IProp GF) $$ [j s H_learnersNext H_learnersNextc Hs]
                          · iexists (W64 0), v.LearnersNext', []
                            simp only [List.append_nil]
                            iframe
                            isplitr
                            · iintro H; iexact H
                            ipureintro
                            refine ⟨by simp, ?_⟩
                            simp
                          wp_for HJ
                          obtain ⟨hj0, hjeq⟩ := Hj
                          ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
                          wp_if_destruct
                          · -- an iteration
                            have hjl : uint.nat jv < body.length := by word
                            have hsu : sint.nat jv = uint.nat jv := by word
                            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
                            icases (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
                            rw [hsu]
                            wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
                            ihave Hs : sv ↦*{dq} body $$ [Hs1 Hs2]
                            · iapply (ownSlice_split_all jv sv dq body ⟨by word, by word⟩).2
                              rw [hsu]
                              iframe
                            have hne : body.drop (uint.nat jv) ≠ [] := by
                              intro e; have := congrArg List.length e; simp at this; omega
                            have hstep := packedVarints_step _ hne
                            have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
                            cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
                            | none =>
                              rw [hrv] at Hr; subst Hr
                              rw [hrv] at hstep
                              have hnone : packedVarints (body.length + 1) body = none := by
                                rw [hstep, Option.map_none] at hjeq
                                cases hp : packedVarints (body.length + 1) body
                                · rfl
                                · rw [hp] at hjeq; simp at hjeq
                              wp_auto
                              wp_for_post
                              icases Hback $$ [$Hsl $Hslc] with ⟨H_learnersNext, H_learnersNextc⟩
                              ihave Hb := Hw $$ Hs
                              iapply HΦ
                              rw [hnone]
                              simp only [Option.map_none]
                              iframe Hb
                              isplitr
                              · ipureintro; trivial
                              iexists c
                              unfold csDecSt
                              iexists _
                              iframe Hl
                              try simp only
                              iframe
                            | some q =>
                              obtain ⟨xv, r2⟩ := q
                              rw [hrv] at Hr
                              obtain ⟨rfl, hx, hk2⟩ := Hr
                              rw [hrv] at hstep
                              simp only at hstep
                              have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                              have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                              have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                              have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                                word
                              have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                                rw [hj', ← List.drop_drop, ← hr2]
                              wp_auto
                              wp_apply wp_slice_literal (V := w64) [x]
                              isplitr
                              · ipureintro; rfl
                              iintro %sl1 ⟨Hsl1, -⟩
                              wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                              wp_for_post
                              iframe
                              iexists (jv + k2), sl', pre ++ [x]
                              rw [← List.append_assoc]
                              iframe
                              isplitl [Hback Hundo]
                              · iintro H; iapply Hback; iapply Hundo; iexact H
                              ipureintro
                              refine ⟨?_, ?_⟩
                              · rw [hj']; omega
                              · rw [hjeq, hstep, hdr, Option.map_map]
                                congr 1
                                funext ns
                                simp [hxv]
                          · -- the end of the packed record
                            have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
                            rw [hend] at hjeq
                            cases hpv : packedVarints (body.length + 1) body with
                            | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
                            | some ns =>
                              rw [hpv] at hjeq
                              simp [packedVarints] at hjeq
                              ihave Hb := Hw $$ Hs
                              iapply HΦ
                              simp only [Option.map_some]
                              iframe Hb
                              isplitr
                              · ipureintro; simp [hk]
                              unfold csDecSt
                              iexists _
                              iframe Hl
                              rw [hjeq]
                              try simp only
                              iframe

                  · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 2 ∧ T = 2) ∨ (N = 3 ∧ T = 0) ∨ (N = 3 ∧ T = 2) ∨ (N = 4 ∧ T = 0) ∨ (N = 4 ∧ T = 2) ∨ (N = 5 ∧ T = 0)) := by
                      intro h
                      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                      all_goals first
                        | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                        | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                        | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                        | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                        | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                        | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                        | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                        | word
                    wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                    have hU := csDecStep_unknown c N T bs hnk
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
                      unfold csDecSt
                      iexists v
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
                      unfold csDecSt
                      iexists _
                      iframe Hl
                      simp at hN; rw [← hN, hks]
                      simp only
                      iframe
              · wp_if_destruct
                · exfalso; contradiction
                · wp_if_destruct
                  · wp_if_destruct
                    · -- `AutoLeave`
                      rw [← hN, ← hT]
                      wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
                      cases hrv : EtcdGrove.Wire.readVarint bs with
                      | none =>
                        rw [hrv] at Hr; subst Hr
                        wp_auto
                        iapply HΦ
                        rw [show uint.nat (W64 5) = 5 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_autoLeave, hrv]
                        simp only [Option.map_none]
                        iframe Hb
                        isplitr
                        · ipureintro; trivial
                        iexists c
                        unfold csDecSt
                        iexists v
                        iframe
                      | some q =>
                        obtain ⟨xv, r⟩ := q
                        rw [hrv] at Hr
                        obtain ⟨rfl, hx, hk⟩ := Hr
                        wp_auto
                        have hxv : (!decide (x = W64 0)) = (xv != 0) := by
                          rw [← hx]
                          by_cases h : x = W64 0
                          · subst h; rfl
                          · simp only [h, decide_false, Bool.not_false]
                            symm
                            simp only [bne_iff_ne, ne_eq]
                            intro h'
                            apply h
                            word
                        cases hct : c.autoLeave with
                        | none =>
                          iunfold PbDec.cellOwn at H_al
                          icases H_al with %Hnull
                          wp_if_destruct
                          · iapply HΦ
                            rw [show uint.nat (W64 5) = 5 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_autoLeave, hrv]
                            simp only [Option.map_some]
                            iframe Hb
                            isplitr
                            · ipureintro; simp [hk]
                            unfold csDecSt
                            iexists _
                            iframe Hl
                            rw [← hxv]
                            simp only [PbDec.cellOwn]
                            iframe
                          · exfalso; exact Hif Hnull
                        | some t =>
                          iunfold PbDec.cellOwn at H_al
                          ihave %Hnn := typedPointsto_not_null _ _ _ $$ H_al
                          wp_if_destruct
                          · exfalso; exact Hnn Hif
                          · iapply HΦ
                            rw [show uint.nat (W64 5) = 5 from rfl, show uint.nat (W64 0) = 0 from rfl, csDecStep_autoLeave, hrv]
                            simp only [Option.map_some]
                            iframe Hb
                            isplitr
                            · ipureintro; simp [hk]
                            unfold csDecSt
                            iexists _
                            iframe Hl
                            rw [← hxv]
                            simp only [PbDec.cellOwn]
                            iframe
                    · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 2 ∧ T = 2) ∨ (N = 3 ∧ T = 0) ∨ (N = 3 ∧ T = 2) ∨ (N = 4 ∧ T = 0) ∨ (N = 4 ∧ T = 2) ∨ (N = 5 ∧ T = 0)) := by
                        intro h
                        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                        all_goals first
                          | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                          | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                          | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                          | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                          | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                          | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                          | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                          | word
                      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                      have hU := csDecStep_unknown c N T bs hnk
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
                        unfold csDecSt
                        iexists v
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
                        unfold csDecSt
                        iexists _
                        iframe Hl
                        simp at hN; rw [← hN, hks]
                        simp only
                        iframe
                  · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 2 ∧ T = 2) ∨ (N = 3 ∧ T = 0) ∨ (N = 3 ∧ T = 2) ∨ (N = 4 ∧ T = 0) ∨ (N = 4 ∧ T = 2) ∨ (N = 5 ∧ T = 0)) := by
                      intro h
                      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                      all_goals first
                        | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                        | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                        | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                        | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                        | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                        | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                        | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                        | word
                    wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                    have hU := csDecStep_unknown c N T bs hnk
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
                      unfold csDecSt
                      iexists v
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
                      unfold csDecSt
                      iexists _
                      iframe Hl
                      rw [hks]
                      simp only
                      iframe

end proof

end EtcdGrove
end Perennial
