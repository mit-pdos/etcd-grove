/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/splitImages.lean`. Lean-first (no Rocq
counterpart): the images built on copies of `before` (`ownImage_to_pt`, `ownImage_of_pt`), encoded with
`before`'s hard state and appended to the result (each byte slice owned); the chunks' loop keeps the cut
points so far, increasing, the last one `c`.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitImages
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.snapSplit
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.entsSplit
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.encodeWith
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.image__applySnapshot
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.image__append
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.below
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Stats__add
public import KvRaft.Proof.go_etcd_io.raft.v3.LemmasEnts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- The first `c` entries of a read-only entry slice, as `ents[:c]` slices it. -/
theorem entsRO_take (sl : GoSlice) (es : List EntryM) (c : w64) (hc : sint.Z c ≤ sint.Z sl.len)
    (hc0 : 0 ≤ sint.Z c) :
    entsRO (GF := GF) sl es ⊢ entsRO (slice.slice sl Loc (W64 0) c) (es.take (sint.nat c)) := by
  iintro #H
  iunfold entsRO at H
  iunfold entsPts at H
  icases H with ⟨%ls, #Hls, #Hbig⟩
  icases (ownSlice_slice (W64 0) c sl DFrac.discard ls ⟨by decide, by word, hc⟩).1 $$ Hls
    with ⟨-, #Hs, -⟩
  ihave #Hb2 := entsBig_subslice 0 (sint.nat c) ls es $$ Hbig
  iunfold entsRO; iunfold entsPts
  iexists subslice (sint.nat (W64 0)) (sint.nat c) ls
  iframe Hs
  have h0 : sint.nat (W64 0) = 0 := rfl
  have hs : subslice 0 (sint.nat c) es = es.take (sint.nat c) := by simp [subslice]
  rw [h0, ← hs]
  iexact Hb2

theorem splitImages.wp_proof
    (wp_snapSplit : snapSplit.spec (GF := GF) (hG := hG))
    (wp_entsSplit : entsSplit.spec (GF := GF) (hG := hG))
    (wp_encodeWith : encodeWith.spec (GF := GF) (hG := hG))
    (wp_applySnapshot : image.applySnapshot.spec (GF := GF) (hG := hG))
    (wp_append : image.append.spec (GF := GF) (hG := hG))
    (wp_below : below.spec (GF := GF) (hG := hG))
    (wp_add : Stats.add.spec (GF := GF) (hG := hG)) :
    splitImages.spec (GF := GF) (hG := hG) := by
  intro bp ap M A sp dq so sl k es ch sts eood Hns Hidx Hk Hks Hb Hbs
  wp_start as ⟨HM, HA, Hsn, #Hes, #Hstats, #Heood⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  -- `hasSnap`: whether `so` is a snapshot
  ihave %Hhs : ⌜(!decide (sp = null)) = so.isSome⌝ $$ [Hsn]
  · cases so with
    | none => iunfold snapOpt at Hsn; icases Hsn with %h; ipureintro; simp [h]
    | some sv =>
      iunfold snapOpt at Hsn
      ihave ⟨-, %h⟩ := ownSnapM_not_null $$ Hsn
      ipureintro; simp [h]
  wp_auto
  -- `ss := hasSnap && snapSplit(before, snap)`: `snapSplitB`
  wp_join (Q := fun v => iprop(⌜v = #(snapSplitB M so)⌝ ∗ ownImage bp M ∗ snapOpt sp dq so ∗
      before_ptr ↦ bp ∗ snap_ptr ↦ sp)) with [HM Hsn before snap]
  · cases so with
    | none =>
      simp at Hhs <;> first
        | (exfalso; exact Hif Hhs)
        | (try wp_auto
           iframe; ipureintro; rfl)
    | some sv =>
      simp at Hhs <;> first
        | (exfalso; exact Hhs Hif)
        | (try wp_auto
           iunfold snapOpt at Hsn
           wp_apply wp_snapSplit bp M sp dq sv $$ [$Hpkg $HM $Hsn] as %b ⟨%Hb, HM, Hsn⟩
           iframe HM before snap
           isplitr
           · ipureintro; rw [Hb]; rfl
           iunfold snapOpt; iexact Hsn)
  · cases so with
    | none =>
      simp at Hhs <;> first
        | (exfalso; exact Hif Hhs)
        | (try wp_auto
           iframe; ipureintro; rfl)
    | some sv =>
      simp at Hhs <;> first
        | (exfalso; exact Hhs Hif)
        | (try wp_auto
           iunfold snapOpt at Hsn
           wp_apply wp_snapSplit bp M sp dq sv $$ [$Hpkg $HM $Hsn] as %b ⟨%Hb, HM, Hsn⟩
           iframe HM before snap
           isplitr
           · ipureintro; rw [Hb]; rfl
           iunfold snapOpt; iexact Hsn)
  iintro ⟨%Hv, HM, Hsn, before, snap⟩
  subst Hv
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : List GoSlice) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hnilc := ownSliceCap_nil (GF := GF) (V := GoSlice)
  -- write 1: the snapshot alone, on a copy of `before`; `base` the copy, or `before`
  generalize Hssb : snapSplitB M so = ssb
  wp_join iprop(∃ (basep : Loc) (bl : List GoSlice) (isl : GoSlice),
      base_ptr ↦ basep ∗ imgs_ptr ↦ isl ∗ isl ↦* bl ∗ ownSliceCap GoSlice isl (DFrac.own 1) ∗
      ([∗list] b;I ∈ bl;(if ssb then [snapImg M so] else []), b ↦* encStor I) ∗
      (if ssb then ownImage basep (snapImg M so) else ⌜basep = bp⌝) ∗
      ownImage bp M ∗ snapOpt sp dq so ∗ before_ptr ↦ bp ∗ snap_ptr ↦ sp ∗ st_ptr ↦ sts)
    with [base imgs Hnil Hnilc HM Hsn before snap st]
  · iexists bp, [], slice.nil
    iframe base imgs Hnil HM Hsn Hnilc before snap st
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro; trivial
  · -- the snapshot written alone
    obtain ⟨sv, rfl⟩ : ∃ sv, so = some sv := by
      cases so with
      | none => simp [snapSplitB] at Hssb
      | some sv => exact ⟨sv, rfl⟩
    icases ownImage_to_pt bp M $$ HM with ⟨%v, Hbp, #Hv⟩
    try wp_auto
    ihave HM := ownImage_of_pt bp v M $$ [$Hbp $Hv]
    ihave Hm := ownImage_of_pt m_ptr v M $$ [$m $Hv]
    iunfold snapOpt at Hsn
    wp_apply wp_applySnapshot m_ptr M sp dq sv eood $$ [$Hpkg $Hm $Hsn $Heood] as %err ⟨Hsn, Hres⟩
    rw [if_neg (Hns sv rfl)]
    icases Hres with ⟨-, Hm⟩
    icases ownImage_hs bp M $$ HM with ⟨%hsp, Hhs, #HhsO, HMback⟩
    try wp_auto
    ihave HM := HMback $$ Hhs
    wp_apply wp_encodeWith m_ptr hsp (imgApplySnapshot M sv) M.hs $$ [$Hpkg $Hm $HhsO]
      as %b ⟨Hb, -, Hm⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoSlice) [b]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl, -⟩
    try wp_auto
    wp_apply wp_slice_append slice.nil [] _ [b] (DFrac.own 1) $$ [$Hnil $Hnilc $Hl] as %isl1 ⟨Hil, Hilc, -⟩
    try wp_auto
    wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
    try wp_auto
    wp_join_done
    iexists m_ptr, [] ++ [b], isl1
    iframe base imgs Hil Hilc HM before snap st
    simp only [snapImg]
    iframe Hm
    isplitl [Hb]
    · simp only [List.nil_append]
      iapply BigSepL2.bigSepL2_singleton.2
      rw [show imgSetHardState (imgApplySnapshot M sv) M.hs = imgApplySnapshot M sv from rfl]
      iexact Hb
    iunfold snapOpt; iexact Hsn
  iintro ⟨%basep, %bl, %isl, base, imgs, Hil, Hilc, Hbig, Hbase, HM, Hsn, before, snap, st⟩
  wp_auto
  -- the chunks' condition: `chunksB`
  wp_join (Q := fun v => iprop(⌜v = #(chunksB M so es)⌝ ∗ ownImage bp M ∗ before_ptr ↦ bp ∗
      ents_ptr ↦ sl ∗ hasSnap_ptr ↦ (!decide (sp = null)) ∗ ss_ptr ↦ ssb))
    at (if: _ then _ else #false) with [HM before ents hasSnap ss]
  · cases so with
    | none =>
      simp at Hhs
      subst Hhs
      try wp_auto
      wp_apply wp_entsSplit bp M sl DFrac.discard es $$ [$Hpkg $HM $Hes] as %b ⟨%Hb, HM, -⟩
      iframe
      ipureintro; rw [Hb]; simp [chunksB]
    | some sv =>
      simp at Hhs
      rw [decide_eq_false Hhs]
      try wp_auto
      wp_if_destruct
      · try wp_auto
        iframe
        ipureintro; simp [chunksB, Hssb]
      · wp_apply wp_entsSplit bp M sl DFrac.discard es $$ [$Hpkg $HM $Hes] as %b ⟨%Hb, HM, -⟩
        iframe
        ipureintro; simp [chunksB, Hssb, Hb]
  iintro ⟨%Hv, HM, before, ents, hasSnap, ss⟩
  subst Hv
  wp_auto
  -- write 2: the chunks
  have Hesl : es.length < 2 ^ 63 := by omega
  ihave %HesL := entsPts_len $$ Hes
  generalize Hcb : chunksB M so es = cb
  wp_join iprop(∃ (bl : List GoSlice) (isl : GoSlice) (cs : List Nat),
      imgs_ptr ↦ isl ∗ isl ↦* bl ∗ ownSliceCap GoSlice isl (DFrac.own 1) ∗
      ([∗list] b;I ∈ bl;(if ssb then [snapImg M so] else []) ++
        (if cb then cs.map (fun c => imgAppend (chunkBase M so) k (es.take c)) else []),
        b ↦* encStor I) ∗
      ⌜ChunkCuts es.length cs⌝ ∗ base_ptr ↦ basep ∗
      (if ssb then ownImage basep (snapImg M so) else ⌜basep = bp⌝) ∗ ownImage bp M ∗
      before_ptr ↦ bp ∗ ents_ptr ↦ sl ∗ st_ptr ↦ sts)
    with [imgs Hil Hilc Hbig base Hbase HM before ents st]
  · iexists bl, isl, []
    iframe imgs Hil Hilc base Hbase HM before ents st
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iframe Hbig
    ipureintro; exact ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  · have Hne : es ≠ [] := by
      intro h; subst h
      have h0 : decide (EntsSplitP M ([] : List EntryM)) = false := rfl
      simp [chunksB, h0] at Hcb
    try wp_auto
    have Hsln : uint.nat sl.len = es.length := by have := HesL; word
    wp_apply wp_below (W64 4) $$ [$Hpkg] as %kk %Hkk
    try wp_auto
    ihave IH : iprop(∃ (j c : w64) (cs : List Nat) (bl : List GoSlice) (isl : GoSlice),
        "j" ∷ j_ptr ↦ j ∗ "c" ∷ c_ptr ↦ c ∗ "imgs" ∷ imgs_ptr ↦ isl ∗ "Hil" ∷ isl ↦* bl ∗
        "Hilc" ∷ ownSliceCap GoSlice isl (DFrac.own 1) ∗
        "Hbig" ∷ ([∗list] b;I ∈ bl;(if ssb then [snapImg M so] else []) ++
          cs.map (fun c => imgAppend (chunkBase M so) k (es.take c)), b ↦* encStor I) ∗
        "%Hcs" ∷ ⌜cs.Pairwise (· < ·) ∧ (∀ x ∈ cs, 1 ≤ x ∧ x ≤ uint.nat c) ∧ uint.nat c < es.length⌝ ∗
        "base" ∷ base_ptr ↦ basep ∗
        "Hbase" ∷ (if ssb then ownImage basep (snapImg M so) else ⌜basep = bp⌝) ∗ "HM" ∷ ownImage bp M ∗
        "before" ∷ before_ptr ↦ bp ∗ "ents" ∷ ents_ptr ↦ sl ∗ "st" ∷ st_ptr ↦ sts ∗ "n" ∷ n_ptr ↦ sl.len ∗
        "k" ∷ k_ptr ↦ kk)
      $$ [j c imgs Hil Hilc Hbig base Hbase HM before ents st n k]
    · iexists W64 0, W64 0, [], bl, isl
      iframe
      simp only [List.map_nil, List.append_nil]
      iframe Hbig
      ipureintro
      refine ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, ?_⟩
      have : es.length ≠ 0 := fun h => Hne (List.eq_nil_of_length_eq_zero h)
      simp only [show uint.nat (W64 0) = 0 from rfl]; omega
    wp_for IH
    wp_if_destruct
    · try wp_auto
      wp_if_destruct
      · -- a chunk, cut at `c' = c + 1 + below(n - 1 - c)`
        have Hc1 : uint.nat c + 1 < es.length := by rw [← Hsln]; word
        wp_apply wp_below (sl.len - W64 1 - c) $$ [$Hpkg] as %r %Hr
        have Hn1 : uint.nat (sl.len - W64 1 - c) = es.length - 1 - uint.nat c := by
          rw [← Hsln]; word
        have Hnz : sl.len - W64 1 - c ≠ W64 0 := by
          intro h; rw [h] at Hn1; simp at Hn1; omega
        have Hr' : uint.nat r < es.length - 1 - uint.nat c := by
          have := Hr.2 Hnz; rw [← Hn1]; word
        have Hc'n : uint.nat (c + W64 1 + r) = uint.nat c + 1 + uint.nat r := by word
        try wp_auto
        -- `m := *base`
        ihave ⟨%v, Hbp, #Hv, Hclose⟩ : iprop(∃ v : KImage, basep ↦ v ∗ imgValOk v (chunkBase M so) ∗
            (basep ↦ v -∗ (if ssb then ownImage basep (snapImg M so) else ⌜basep = bp⌝) ∗ ownImage bp M))
          $$ [Hbase HM]
        · cases ssb
          · iunfold chunkBase
            rw [Hssb]
            simp only [Bool.false_eq_true, ↓reduceIte]
            icases Hbase with %Hbp
            subst Hbp
            icases ownImage_to_pt basep M $$ HM with ⟨%v, Hp, #Hv⟩
            iexists v
            simp only [Bool.false_eq_true, ↓reduceIte]
            iframe Hp Hv
            iintro Hp
            isplitr
            · ipureintro; trivial
            iapply ownImage_of_pt $$ [$Hp $Hv]
          · iunfold chunkBase
            rw [Hssb]
            simp only [↓reduceIte]
            icases ownImage_to_pt basep (snapImg M so) $$ Hbase with ⟨%v, Hp, #Hv⟩
            iexists v
            iframe Hp Hv HM
            iintro Hp
            iapply ownImage_of_pt $$ [$Hp $Hv]
        try wp_auto
        ihave ⟨Hbase, HM⟩ := Hclose $$ Hbp
        ihave Hm := ownImage_of_pt m_ptr v (chunkBase M so) $$ [$m $Hv]
        -- `m.append(ents[:c'])`
        ihave #Hes' := Hes
        iunfold entsRO at Hes'; iunfold entsPts at Hes'
        icases Hes' with ⟨%ls, #Hls, -⟩
        ihave %Hwfs := ownSlice_wf $$ Hls
        have HsZ : sint.Z (c + W64 1 + r) ≤ sint.Z sl.len := by
          have : uint.nat sl.len < 2 ^ 63 := by rw [Hsln]; omega
          word
        rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (c + W64 1 + r) ∧
          sint.Z (c + W64 1 + r) ≤ sint.Z sl.cap from ⟨by decide, by word, by word⟩)]
        have Hsn' : sint.nat (c + W64 1 + r) = uint.nat c + 1 + uint.nat r := by
          rw [← Hc'n]; have : uint.nat sl.len < 2 ^ 63 := by rw [Hsln]; omega
          word
        ihave #Htk : entsRO (slice.slice sl Loc (W64 0) (c + W64 1 + r))
            (es.take (uint.nat c + 1 + uint.nat r)) $$ []
        · rw [← Hsn']; iapply entsRO_take sl es (c + W64 1 + r) HsZ (by word) $$ Hes
        have HB : (chunkBase M so).ents ≠ [] ∨ True := Or.inr trivial
        have Hkb : es.take (uint.nat c + 1 + uint.nat r) ≠ [] →
            k ≤ uint.nat (chunkBase M so).prev + 1 + (chunkBase M so).ents.length := by
          intro _
          unfold chunkBase
          cases hso : so with
          | none => simp [snapSplitB]; exact Hk hso Hne
          | some sv =>
            by_cases hs : snapSplitB M (some sv) = true
            · simp only [hs, ↓reduceIte, snapImg, imgApplySnapshot, List.length_nil]
              have := Hks sv hso Hne; omega
            · simp only [Bool.not_eq_true] at hs
              exfalso; subst hso; simp [chunksB, hs] at Hcb
        have Hbb : uint.nat (chunkBase M so).prev + 1 + (chunkBase M so).ents.length +
            (es.take (uint.nat c + 1 + uint.nat r)).length < 2 ^ 63 := by
          have h1 := List.length_take_le (uint.nat c + 1 + uint.nat r) es
          unfold chunkBase
          cases hso : so with
          | none => simp [snapSplitB]; omega
          | some sv =>
            by_cases hs : snapSplitB M (some sv) = true
            · simp only [hs, ↓reduceIte, snapImg, imgApplySnapshot, List.length_nil]
              have := Hbs sv hso; omega
            · simp only [Bool.not_eq_true] at hs; simp only [hs, Bool.false_eq_true, ↓reduceIte]; omega
        wp_apply wp_append m_ptr (chunkBase M so) _ DFrac.discard k (es.take (uint.nat c + 1 + uint.nat r))
            (fun j e he => Hidx j e (List.mem_of_getElem? he |> fun _ => by
              rw [List.getElem?_take] at he; split at he
              · exact he
              · cases he)) Hkb Hbb
          $$ [$Hpkg $Hm $Htk] as ⟨Hm, -⟩
        icases ownImage_hs bp M $$ HM with ⟨%hsp, Hhs, #HhsO, HMback⟩
        try wp_auto
        ihave HM := HMback $$ Hhs
        wp_apply wp_encodeWith m_ptr hsp _ M.hs $$ [$Hpkg $Hm $HhsO] as %b ⟨Hb, -, Hm⟩
        try wp_auto
        wp_apply wp_slice_literal (V := GoSlice) [b]
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hl, -⟩
        try wp_auto
        wp_apply wp_slice_append isl bl _ [b] (DFrac.own 1) $$ [$Hil $Hilc $Hl] as %isl' ⟨Hil, Hilc, -⟩
        try wp_auto
        wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
        try wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, c + W64 1 + r, cs ++ [uint.nat c + 1 + uint.nat r], bl ++ [b], isl'
        iframe
        have Hhs' : (chunkBase M so).hs = M.hs := by
          unfold chunkBase; cases so <;> simp [snapImg, imgApplySnapshot] <;> split <;> rfl
        simp only [named]
        isplitl [Hbig Hb]
        · rw [List.map_append, ← List.append_assoc]
          simp only [List.map_cons, List.map_nil]
          iapply BigSepL2.bigSepL2_snoc.2
          iframe Hbig
          rw [show imgSetHardState (imgAppend (chunkBase M so) k (es.take (uint.nat c + 1 + uint.nat r)))
              M.hs = imgAppend (chunkBase M so) k (es.take (uint.nat c + 1 + uint.nat r)) by
            rw [← Hhs', ← imgAppend_hs (chunkBase M so) k]; generalize imgAppend _ _ _ = I; cases I; rfl]
          iexact Hb
        ipureintro
        obtain ⟨Hp, Hle, Hlt⟩ := Hcs
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨Hp, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          simp at hb; subst hb; have := (Hle a ha).2; omega
        · intro x hx
          rcases List.mem_append.1 hx with h | h
          · have := Hle x h; rw [Hc'n]; omega
          · simp at h; subst h; rw [Hc'n]; omega
        · rw [Hc'n]; omega
      · try wp_auto
        wp_join_done
        iexists bl, isl, cs
        try simp only [↓reduceIte]
        iframe
        ipureintro
        obtain ⟨Hp, Hle, Hlt⟩ := Hcs
        exact ⟨Hp, fun x hx => ⟨(Hle x hx).1, by have := (Hle x hx).2; omega⟩⟩
    · try wp_auto
      wp_join_done
      iexists bl, isl, cs
      try simp only [↓reduceIte]
      iframe
      ipureintro
      obtain ⟨Hp, Hle, Hlt⟩ := Hcs
      exact ⟨Hp, fun x hx => ⟨(Hle x hx).1, by have := (Hle x hx).2; omega⟩⟩
  iintro ⟨%bl2, %isl2, %cs, imgs, Hil, Hilc, Hbig, %Hcs, base, Hbase, HM, before, ents, st⟩
  wp_auto
  -- write 3: all the entries, the hard state before
  wp_join (Q := fun v => iprop(⌜v = #(write3B so ch es)⌝ ∗ hasSnap_ptr ↦ (!decide (sp = null)) ∗
      ents_ptr ↦ sl)) at (if: _ then _ else #false) with [hasSnap ents]
  · cases ch
    · try wp_auto
      iframe; ipureintro; simp [write3B]
    · try wp_auto
      wp_if_destruct
      · -- no snapshot (`sp` is `nil`)
        have hn : so.isSome = false := by simpa using Hhs.symm
        try wp_auto
        iframe; ipureintro
        have hl : (sl.len = W64 0) ↔ es = [] := by
          constructor
          · intro h; apply List.eq_nil_of_length_eq_zero; rw [HesL.1, h]; rfl
          · intro h; subst h; have := HesL; simp at this; word
        by_cases he : es = []
        · have h1 : sl.len = W64 0 := hl.2 he
          rw [h1]; simp [write3B, hn, he]
        · have h1 : ¬ sl.len = W64 0 := fun h => he (hl.1 h)
          have h2 : es.isEmpty = false := by cases es <;> simp_all
          rw [decide_eq_false h1]; simp [write3B, hn, h2]
      · have hn : so.isSome = true := by rw [← Hhs]; simp [Hif]
        try wp_auto
        iframe; ipureintro; simp [write3B, hn]
  iintro ⟨%Hv, hasSnap, ents⟩
  subst Hv
  wp_auto
  generalize Hw3 : write3B so ch es = w3
  wp_join iprop(∃ (bl : List GoSlice) (isl : GoSlice),
      imgs_ptr ↦ isl ∗ isl ↦* bl ∗ ownSliceCap GoSlice isl (DFrac.own 1) ∗
      ([∗list] b;I ∈ bl;((if ssb then [snapImg M so] else []) ++
        (if cb then cs.map (fun c => imgAppend (chunkBase M so) k (es.take c)) else [])) ++
        (if w3 then [imgSetHardState A M.hs] else []), b ↦* encStor I) ∗
      ownImage bp M ∗ ownImage ap A ∗ before_ptr ↦ bp ∗ after_ptr ↦ ap ∗ st_ptr ↦ sts)
    with [imgs Hil Hilc Hbig HM HA before after st]
  · iexists bl2, isl2
    iframe imgs Hil Hilc HM HA before after st
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iframe Hbig
  · icases ownImage_hs bp M $$ HM with ⟨%hsp, Hhs, #HhsO, HMback⟩
    try wp_auto
    ihave HM := HMback $$ Hhs
    wp_apply wp_encodeWith ap hsp A M.hs $$ [$Hpkg $HA $HhsO] as %b ⟨Hb, -, HA⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoSlice) [b]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl, -⟩
    try wp_auto
    wp_apply wp_slice_append isl2 bl2 _ [b] (DFrac.own 1) $$ [$Hil $Hilc $Hl] as %isl3 ⟨Hil, Hilc, -⟩
    try wp_auto
    wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
    try wp_auto
    wp_join_done
    iexists bl2 ++ [b], isl3
    iframe imgs Hil Hilc HM HA before after st
    try simp only [↓reduceIte]
    iapply BigSepL2.bigSepL2_snoc.2
    iframe Hbig Hb
  iintro ⟨%bl3, %isl3, imgs, Hil, Hilc, Hbig, HM, HA, before, after, st⟩
  wp_auto
  iapply HΦ
  iexists bl3, cs
  iframe Hil Hilc HM HA Hsn Hes
  have Hpre : splitPre M so ch A k es cs = ((if ssb then [snapImg M so] else []) ++
      (if cb then cs.map (fun c => imgAppend (chunkBase M so) k (es.take c)) else [])) ++
      (if w3 then [imgSetHardState A M.hs] else []) := by
    rw [← Hssb, ← Hcb, ← Hw3]; simp [splitPre, List.append_assoc]
  rw [Hpre]
  iframe Hbig
  ipureintro; exact Hcs

end proof

end kvraft
end EtcdGrove
end Perennial
