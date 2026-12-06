/-
Lean-first (no Rocq counterpart).

The proof of `unsafeRange`: the loop over the cursor from `Seek(op.Key)`, by `Next`. The model's
`rangeLoop` skips the entries below `Key` (`rangeLoop_skip`), which `Seek` passes over: from the seek
index `s0` on, what is left of `rangeLoop` from the `j`-th entry of `bktEnts m`, after the entries
collected, is `rangeA` (`rangeLoop_rangeA`); every entry from `s0` on is not below `Key` (`seek_ge`).
With no `End`, Go's `limit` is 1, and the loop's only append is its first (`acc = []`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.unsafeRange
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas
public import Spec.go_etcd_io.bbolt.Cursor__Seek
public import Spec.go_etcd_io.bbolt.Cursor__Next

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section pure
variable [GooseExts]

/-- `rangeLoop` passes over entries below `Key`. -/
theorem rangeLoop_skip (op : EOp) (acc : List BoltEnt) :
    ∀ (pre l : List BoltEnt), (∀ p ∈ pre, go.GoStringLt p.1 op.Key') →
      rangeLoop op acc (pre ++ l) = rangeLoop op acc l
  | [], l, _ => rfl
  | p :: pre, l, h => by
    rw [List.cons_append]
    conv => lhs; unfold rangeLoop
    rw [_root_.if_pos (h p List.mem_cons_self)]
    exact rangeLoop_skip op acc pre l (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem drop_takeWhile_length {α : Type} (P : α → Bool) (l : List α) :
    l.drop (l.takeWhile P).length = l.dropWhile P := by
  have h := List.takeWhile_append_dropWhile (p := P) (l := l)
  calc l.drop (l.takeWhile P).length
      = (l.takeWhile P ++ l.dropWhile P).drop (l.takeWhile P).length := by rw [h]
    _ = l.dropWhile P := List.drop_left

theorem rangeLoop_seek (m : BktData) (op : EOp) :
    rangeLoop op [] ((bktEnts m).drop (bbolt.seekIdx (bktEnts m) op.Key')) = rangeA m op := by
  rw [← rangeLoop_rangeA]
  conv => rhs; rw [← List.takeWhile_append_dropWhile (p := fun e => decide (go.GoStringLt e.1 op.Key'))
    (l := bktEnts m)]
  rw [rangeLoop_skip]
  · unfold bbolt.seekIdx
    rw [drop_takeWhile_length]
  · intro p hp
    have := List.all_eq_true.1 (List.all_takeWhile (p := fun e => decide (go.GoStringLt e.1 op.Key'))
      (l := bktEnts m)) p hp
    simpa using this

/-- Every entry from the seek index on is not below the key. -/
theorem seek_ge (es : List BoltEnt) (k : GoString) (hs : keySorted es) (j : Nat) (e : BoltEnt)
    (hj : bbolt.seekIdx es k ≤ j) (he : es[j]? = some e) : ¬ go.GoStringLt e.1 k := by
  intro hlt
  have hjl : j < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hsl : bbolt.seekIdx es k < es.length := Nat.lt_of_le_of_lt hj hjl
  -- the entry at the seek index is not below the key
  have hs0 : ¬ go.GoStringLt (es[bbolt.seekIdx es k]'hsl).1 k := by
    intro h
    have hd : (es.dropWhile (fun e => decide (go.GoStringLt e.1 k))).head? =
        some (es[bbolt.seekIdx es k]'hsl) := by
      rw [← drop_takeWhile_length, List.head?_drop]
      exact List.getElem?_eq_getElem hsl
    have := List.head?_dropWhile_not (fun e => decide (go.GoStringLt e.1 k)) es
    rw [hd] at this
    simp only [decide_eq_false_iff_not] at this
    exact this h
  rcases Nat.eq_or_lt_of_le hj with h | h
  · subst h
    rw [List.getElem?_eq_getElem hsl] at he
    cases he
    exact hs0 hlt
  · have hp := List.pairwise_iff_getElem.1 hs _ _ hsl hjl h
    rw [List.getElem?_eq_getElem hjl] at he
    cases he
    exact hs0 (go.goStringLt_trans hp hlt)

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem unsafeRange.wp_proof
    (hSeek : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.Seek.spec (GF := GF) (hG := hG))
    (hNext : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.Next.spec (GF := GF) (hG := hG)) :
    unsafeRange.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx c γ q T m pos op
  wp_start as ⟨Htx, Hcur⟩
  try wp_auto
  wp_join iprop(limit_ptr ↦ (if op.End' = [] then W64 1 else op.Limit')) with [limit] as limit
  all_goals try (rw [_root_.if_pos (by assumption)]; iframe; done)
  all_goals try (rw [_root_.if_neg (by assumption)]; iframe; done)
  try wp_auto
  wp_apply wp_string_to_bytes op.Key' as %ksl ⟨Hksl, -⟩
  try wp_auto
  wp_apply hSeek $$ [$Htx $Hcur $Hksl] as %k0 %v0 ⟨Htx, -, Hcur, #Hat⟩
  try wp_auto
  have Hs := sortedEnts_sorted m
  ihave HI : (∃ (j p : Nat) (ck cv asl : GoSlice) (acc : List EPair),
      "k" ∷ k_ptr ↦ ck ∗ "v" ∷ v_ptr ↦ cv ∗ "ps" ∷ ps_ptr ↦ asl ∗
      "Hacc" ∷ asl ↦* acc ∗ "Hcap" ∷ ownSliceCap EPair asl (DFrac.own 1) ∗
      "Hcur" ∷ bbolt.boltCur tx γ c T (bktEnts m) (some p) ∗
      "#Hat" ∷ bbolt.curAt tx γ (bktEnts m) j ck cv ∗
      "%Hj" ∷ ⌜(j < (bktEnts m).length → p = j) ∧ bbolt.seekIdx (bktEnts m) op.Key' ≤ j ∧
        (op.End' = [] → acc = []) ∧
        rangeLoop op (acc.map entOf) ((bktEnts m).drop j) = rangeA m op⌝ : IProp GF)
      $$ [k v ps Hcur Hat]
  · iexists _, _, k0, v0, _, []
    iframe
    iframe #
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    ipureintro
    exact ⟨fun _ => rfl, Nat.le_refl _, fun _ => rfl, by rw [List.map_nil, rangeLoop_seek]⟩
  wp_for HI
  cases he : (bktEnts m)[j]? with
  | none =>
    unfold bbolt.curAt
    rw [he]
    icases Hat with %Hnil
    obtain ⟨rfl, rfl⟩ := Hnil
    simp only [Bool.not_true, ↓reduceIte, decide_true]
    cleanup_bool_decide
    try wp_auto
    have hnil : (bktEnts m).drop j = [] := List.drop_of_length_le (List.getElem?_eq_none_iff.1 he)
    have Hloop := Hj.2.2.2
    rw [hnil] at Hloop
    iapply HΦ
    isplitl [Htx]; · iexact Htx
    isplitl [Hcur]; · iexists _; iexact Hcur
    unfold pairsOwn
    iexists acc
    iframe
    ipureintro
    rw [← Hloop]; rfl
  | some e =>
    unfold bbolt.curAt
    rw [he]
    icases Hat with ⟨%Hnn, #Hek, #Hev⟩
    rw [_root_.decide_eq_false Hnn]
    simp only [Bool.not_false, ↓reduceIte, decide_true]
    try wp_auto
    have Hloop := Hj.2.2.2
    have hd : (bktEnts m).drop j = e :: (bktEnts m).drop (j + 1) := by
      simpa using drop_map_cons id (bktEnts m) j e he
    rw [hd] at Hloop
    have Hnlt : ¬ go.GoStringLt e.1 op.Key' := seek_ge _ _ Hs j e Hj.2.1 he
    repeat' (first
      | wp_if_destruct
      | (wp_apply (wp_txStr tx γ q T ck e.1) $$ [$Hek $Htx] as Htx; try wp_auto)
      | (wp_apply (wp_txStr tx γ q T cv e.2) $$ [$Hev $Htx] as Htx; try wp_auto))
    all_goals try (exfalso; contradiction)
    · -- no `End`, the key: append, then the limit 1: break
      have hE : op.End' = [] := by assumption
      have hacc : acc = [] := Hj.2.2.1 hE
      subst hacc
      wp_apply wp_slice_literal (V := EPair) [{ Key' := e.1, Val' := e.2 }]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hacc $Hcap $Hsl2] as %asl' ⟨Hacc, Hcap, -⟩
      ihave %Hal := ownSlice_len $$ Hacc
      rw [_root_.if_pos hE]
      have hl1 : asl'.len = W64 1 := by
        have := Hal.1; simp only [List.nil_append, List.length_singleton] at this; word
      try wp_auto
      rw [hl1]
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      isplitl [Htx]; · iexact Htx
      isplitl [Hcur]; · iexists _; iexact Hcur
      unfold pairsOwn
      iexists _
      iframe
      ipureintro
      rw [← Hloop, rangeLoop_cons_last _ _ _ _ Hnlt
        (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h ‹e.1 = op.Key'›; exact h hE) (Or.inl hE)]
      rfl
    · -- no `End`, another key: break
      wp_for_post
      try wp_auto
      iapply HΦ
      isplitl [Htx]; · iexact Htx
      isplitl [Hcur]; · iexists _; iexact Hcur
      unfold pairsOwn
      iexists _
      iframe
      ipureintro
      rw [← Hloop, rangeLoop_cons_stop _ _ _ _ Hnlt (Or.inl ⟨‹op.End' = []›, ‹¬e.1 = op.Key'›⟩)]
    · -- `End` <= key: break
      wp_for_post
      try wp_auto
      iapply HΦ
      isplitl [Htx]; · iexact Htx
      isplitl [Hcur]; · iexists _; iexact Hcur
      unfold pairsOwn
      iexists _
      iframe
      ipureintro
      rw [← Hloop, rangeLoop_cons_stop _ _ _ _ Hnlt
        (Or.inr ⟨‹¬op.End' = []›, not_lt_of_le' ‹go.GoStringLe op.End' e.1›⟩)]
    · -- key < `End`: append, then the limit
      have hE : ¬op.End' = [] := by assumption
      have hlt : ¬go.GoStringLe op.End' e.1 := by assumption
      wp_apply wp_slice_literal (V := EPair) [{ Key' := e.1, Val' := e.2 }]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hacc $Hcap $Hsl2] as %asl' ⟨Hacc, Hcap, -⟩
      ihave %Hal := ownSlice_len $$ Hacc
      rw [_root_.if_neg hE]
      have h2 : ¬((op.End' = [] ∧ e.1 ≠ op.Key') ∨ (op.End' ≠ [] ∧ ¬go.GoStringLt e.1 op.End')) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hE h
        · exact h (lt_of_not_le' hlt)
      have hlen : (List.map entOf acc ++ [e]).length = sint.nat asl'.len := by
        simpa using Hal.1
      try wp_auto
      wp_if_destruct
      · -- the limit: break
        wp_for_post
        try wp_auto
        iapply HΦ
        isplitl [Htx]; · iexact Htx
        isplitl [Hcur]; · iexists _; iexact Hcur
        unfold pairsOwn
        iexists _
        iframe
        ipureintro
        rw [← Hloop, rangeLoop_cons_last _ _ _ _ Hnlt h2
          (Or.inr (by rw [hlen]; exact (len_eq_limit _ _ Hal.2).2 ‹asl'.len = op.Limit'›))]
        simp only [List.map_append, List.map_singleton]
        rfl
      · wp_for_post
        have hjl : j < (bktEnts m).length := (List.getElem?_eq_some_iff.1 he).1
        have hp := Hj.1 hjl
        subst hp
        wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat2⟩
        iframe
        iexists p + 1, (if p + 1 < (bktEnts m).length then p + 1 else p), ck2, cv2, asl',
          acc ++ [{ Key' := e.1, Val' := e.2 }]
        iframe
        isplitl []; · iunfold bbolt.curAt at Hat2; iexact Hat2
        ipureintro
        have h3 : ¬(op.End' = [] ∨ (List.map entOf acc ++ [e]).length = op.Limit'.toNat) := by
          rintro (h | h)
          · exact hE h
          · rw [hlen] at h; exact ‹¬asl'.len = op.Limit'› ((len_eq_limit _ _ Hal.2).1 h)
        refine ⟨fun h => by rw [_root_.if_pos h], by have := Hj.2.1; omega, fun h => absurd h hE, ?_⟩
        rw [← Hloop, rangeLoop_cons_next _ _ _ _ Hnlt h2 h3]
        simp only [List.map_append, List.map_singleton]
        rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
