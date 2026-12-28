/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/Args.lean`: the loop builds the initial cluster's text entry by entry, then the
literal and the three optional parts, each an append. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Args
public import Spec.strconv.FormatBool
public import Spec.strconv.FormatInt
public import Spec.strconv.FormatUint
public import Spec.time.Duration__String
public import Perennial.Spec.strings.Join

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcdmain

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

/-- The initial cluster's text, with one entry more. -/
theorem clusterText_snoc (ps : List server.Peer) (p : server.Peer) :
    clusterText (ps ++ [p]) = clusterText ps ++ (if ps = [] then [] else go!",") ++ (p.Name' ++ go!"=http://" ++ p.Addr') := by
  unfold clusterText
  induction ps with
  | nil => simp [types.clusterStr, types.entryStr]
  | cons q ps ih =>
    cases ps with
    | nil => simp [types.clusterStr, types.entryStr]
    | cons r ps =>
      simp only [List.cons_append, List.map_cons, types.clusterStr_cons] at ih ⊢
      rw [ih]
      simp

theorem fmtUint_zero : internal.strconv.fmtUint (W64 0) (W64 10) = go!"0" := by
  simp [internal.strconv.fmtUint, internal.strconv.baseDigits, internal.strconv.digitChar]

theorem ownTexts_cast {sl : GoSlice} {a b : List GoString} (h : a = b) : (sl ↦* a : IProp GF) ⊢ sl ↦* b :=
  BIBase.Entails.of_eq (by rw [h])

theorem Args.wp_proof
    (wp_FormatBool : strconv.FormatBool.spec (GF := GF) (hG := hG))
    (wp_FormatInt : strconv.FormatInt.spec (GF := GF) (hG := hG))
    (wp_FormatUint : strconv.FormatUint.spec (GF := GF) (hG := hG))
    (wp_String : time.Duration.String.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    Args.spec (GF := GF) (hG := hG) := by
  intro c ps disc hcorrupt hret hjoin
  wp_start as ⟨#Hcl, #Hdisc⟩
  ihave %Hdlen := ownSlice_len _ _ _ $$ Hdisc
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Hcl
  wp_auto
  rename_i k_ptr
  irename : (k_ptr ↦ zero_val w64 : IProp GF) => k
  ihave HI : (∃ (i k0 : w64) (p0 : server.Peer), "i" ∷ i_ptr ↦ i ∗ "k" ∷ k_ptr ↦ k0 ∗ "p" ∷ p_ptr ↦ p0 ∗
      "cluster" ∷ cluster_ptr ↦ clusterText (ps.take (sint.nat i)) ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ ps.length⌝ : IProp GF)
      $$ [i k p cluster]
  · iexists (W64 0), _, _
    iframe
    ipureintro
    exact ⟨by decide, by word⟩
  wp_for HI
  have hni : (sint.nat i : Int) = sint.Z i := by word
  wp_if_destruct
  · -- an entry
    obtain ⟨x, hx⟩ : ∃ x, ps[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem (by word)⟩
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index c.Cluster' (sint.Z i) ps _ x (by word) $$ [] as -
    · iframe #
      ipureintro; exact hx
    wp_join iprop("i" ∷ i_ptr ↦ i ∗ "k" ∷ k_ptr ↦ i ∗ "p" ∷ p_ptr ↦ x ∗
        "cluster" ∷ cluster_ptr ↦ (clusterText (ps.take (sint.nat i)) ++ (if ps.take (sint.nat i) = [] then [] else go!",")))
      with [i k p cluster] as ⟨i, k, p, cluster⟩
    · have hne : ps.take (sint.nat i) ≠ [] := by
        intro h
        have h' := congrArg List.length h
        rw [List.length_take, List.length_nil] at h'
        have : sint.Z (W64 0) = 0 := rfl
        omega
      rw [ite_eq_right hne]
      iframe
    · have h0 : sint.nat i = 0 := by
        have : sint.Z (W64 0) = 0 := rfl
        omega
      rw [h0, List.take_zero, ite_eq_left rfl, List.append_nil]
      iframe
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one, hx, Option.toList_some, clusterText_snoc]
    isplitl
    · iexact cluster
    ipureintro
    exact ⟨by word, by word⟩
  have hall : ps.take (sint.nat i) = ps := List.take_of_length_le (by word)
  rw [hall]
  wp_apply wp_FormatBool _ $$ Hsc as %t1 %ht1
  wp_apply wp_FormatBool _ $$ Hsc as %t2 %ht2
  wp_apply wp_FormatBool _ $$ Hsc as %t3 %ht3
  wp_apply wp_FormatUint _ _ $$ [] as %t4 %ht4
  · iframe #; ipureintro; decide
  wp_apply wp_FormatUint _ _ $$ [] as %t5 %ht5
  · iframe #; ipureintro; decide
  wp_apply wp_FormatInt _ _ $$ [] as %t6 %ht6
  · iframe #; ipureintro; decide
  wp_apply wp_String
  wp_apply wp_slice_literal (V := GoString)
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, Hcap⟩
  simp only [go.arrayLiteralSize, List.foldl, Int.reduceAdd, Int.zero_add, show max (18 : Int) 0 = 18 from rfl]
  wp_auto
  -- the literal's elements are the first settings of `mainArgs`
  ihave Hargs := ownTexts_cast (b := go!"etcd" :: settingTexts (mainArgsFixed c)) ?_ $$ Hsl
  · subst ht1; subst ht2; subst ht3; subst ht4; subst ht5; subst ht6
    rw [time.durationString_nonneg hcorrupt]
    simp only [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 2) = 2 from rfl, show sint.nat (W64 3) = 3 from rfl, show sint.nat (W64 4) = 4 from rfl, show sint.nat (W64 5) = 5 from rfl, show sint.nat (W64 6) = 6 from rfl, show sint.nat (W64 7) = 7 from rfl, show sint.nat (W64 8) = 8 from rfl, show sint.nat (W64 9) = 9 from rfl, show sint.nat (W64 10) = 10 from rfl, show sint.nat (W64 11) = 11 from rfl, show sint.nat (W64 12) = 12 from rfl, show sint.nat (W64 13) = 13 from rfl, show sint.nat (W64 14) = 14 from rfl, show sint.nat (W64 15) = 15 from rfl, show sint.nat (W64 16) = 16 from rfl, show sint.nat (W64 17) = 17 from rfl, show sint.nat (W64 18) = 18 from rfl, show sint.nat (W64 19) = 19 from rfl,
      List.set_cons_succ, List.set_cons_zero, settingTexts, mainArgsFixed, List.map_cons, List.map_nil]
    iterate 18 (refine List.cons_eq_cons.mpr ⟨?_, ?_⟩; rotate_left)
    all_goals first
      | rfl
      | (show _ = go!"--max-wals=" ++ internal.strconv.fmtUint (W64 0) (W64 10)
         rw [fmtUint_zero]; rfl)
  generalize slice.mk sl (W64 18) (W64 18) = sl0
  -- the cluster, or the discovery service
  wp_join iprop(∃ slc : GoSlice, "args" ∷ args_ptr ↦ slc ∗ "c" ∷ c_ptr ↦ c ∗ "cluster" ∷ cluster_ptr ↦ clusterText ps ∗
      "Hcap" ∷ ownSliceCap GoString slc (DFrac.own 1) ∗
      "Hargs" ∷ slc ↦* (go!"etcd" :: settingTexts (mainArgsFixed c) ++ clusterTexts c ps disc))
    with [args c cluster Hargs Hcap] as ⟨%slc, args, c, cluster, Hcap, Hargs⟩
  · have hne : disc ≠ [] := by
      intro h
      have h1 := Hdlen.1
      rw [h, List.length_nil] at h1
      have : sint.Z (W64 0) = 0 := rfl
      word
    wp_apply (wp_Join c.Discovery' disc DFrac.discard go!",") $$ [] as -
    · iframe #
      ipureintro; exact hjoin
    wp_apply wp_slice_literal (V := GoString)
    isplitr
    · ipureintro; rfl
    iintro %l0 ⟨Hl0, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hargs $Hcap $Hl0] as %slc ⟨Hargs, Hcap, -⟩
    iframe
    isplitr
    · ipureintro; rfl
    iapply ownTexts_cast ?_ $$ Hargs
    unfold clusterTexts
    rw [ite_eq_right hne]
    rfl
  · have hnil : disc = [] := by
      apply List.eq_nil_of_length_eq_zero
      have : sint.Z (W64 0) = 0 := rfl
      word
    wp_apply wp_slice_literal (V := GoString)
    isplitr
    · ipureintro; rfl
    iintro %l0 ⟨Hl0, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hargs $Hcap $Hl0] as %slc ⟨Hargs, Hcap, -⟩
    iframe
    isplitr
    · ipureintro; rfl
    iapply ownTexts_cast ?_ $$ Hargs
    unfold clusterTexts
    rw [ite_eq_left hnil]
    rfl
  generalize hT : go!"etcd" :: settingTexts (mainArgsFixed c) ++ clusterTexts c ps disc = T
  -- the compaction hash check's period
  wp_join iprop(∃ sl1 : GoSlice, "args" ∷ args_ptr ↦ sl1 ∗ "c" ∷ c_ptr ↦ c ∗ "Hcap" ∷ ownSliceCap GoString sl1 (DFrac.own 1) ∗
      "Hargs" ∷ sl1 ↦* (T ++ settingTexts (
        (if 0 < sint.Z c.CompactHashCheckTime' then [MainArg.compactHashCheck c.CompactHashCheckTime'] else []))))
    with [args c Hargs Hcap] as ⟨%sl1, args, c, Hcap, Hargs⟩
  · have hpos : 0 < sint.Z c.CompactHashCheckTime' := Hif
    wp_apply wp_String
    wp_apply wp_slice_literal (V := GoString)
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hargs $Hcap $Hl1] as %sl1 ⟨Hargs, Hcap, -⟩
    iframe
    rw [ite_eq_left hpos, time.durationString_nonneg (Int.le_of_lt hpos)]
    isplitr
    · ipureintro; rfl
    iapply ownTexts_cast ?_ $$ Hargs
    rfl
  · have hpos : ¬ 0 < sint.Z c.CompactHashCheckTime' := Hif
    iframe
    iapply ownTexts_cast ?_ $$ Hargs
    rw [ite_eq_right hpos]
    simp [settingTexts]
  -- the retention
  wp_join iprop(∃ sl2 : GoSlice, "args" ∷ args_ptr ↦ sl2 ∗ "c" ∷ c_ptr ↦ c ∗ "Hcap" ∷ ownSliceCap GoString sl2 (DFrac.own 1) ∗
      "Hargs" ∷ sl2 ↦* (T ++ settingTexts (
        ((if 0 < sint.Z c.CompactHashCheckTime' then [MainArg.compactHashCheck c.CompactHashCheckTime'] else []) ++
         (if c.Retention' = W64 0 then [] else [MainArg.compactionMode c.CompactorMode', MainArg.compactionRetention (retentionText c)])))))
    with [args c Hargs Hcap] as ⟨%sl2, args, c, Hcap, Hargs⟩
  · iexists sl1
    iframe args c Hcap
    iapply ownTexts_cast ?_ $$ Hargs
    rw [ite_eq_left (c := c.Retention' = W64 0) Hif, List.append_nil]
  · have hret0 : ¬ c.Retention' = W64 0 := Hif
    wp_apply wp_FormatInt _ _ $$ [] as %r0 %hr0
    · iframe #; ipureintro; decide
    wp_join iprop("r" ∷ r_ptr ↦ retentionText c ∗ "c" ∷ c_ptr ↦ c) with [r c] as ⟨r, c⟩
    · wp_apply wp_String
      unfold retentionText
      rw [ite_eq_right (c := c.Retention' = W64 0) hret0, ite_eq_left (c := c.CompactorMode' = go!"periodic") Hif,
        time.durationString_nonneg (hret Hif)]
      iframe
      ipureintro; rfl
    · unfold retentionText
      rw [ite_eq_right (c := c.Retention' = W64 0) hret0, ite_eq_right (c := c.CompactorMode' = go!"periodic") Hif, ← hr0]
      iframe
    wp_apply wp_slice_literal (V := GoString)
    isplitr
    · ipureintro; rfl
    iintro %l2 ⟨Hl2, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hargs $Hcap $Hl2] as %sl2 ⟨Hargs, Hcap, -⟩
    iframe
    isplitr
    · ipureintro; rfl
    iapply ownTexts_cast ?_ $$ Hargs
    rw [ite_eq_right (c := c.Retention' = W64 0) Hif]
    simp only [settingTexts, List.map_append, List.append_assoc, List.cons_append]
    rfl
  -- the metrics address
  wp_if_destruct
  · iapply HΦ
    iapply ownTexts_cast ?_ $$ Hargs
    unfold argTextsD mainArgsRest
    rw [hT, ite_eq_left (c := c.Health' = go!"") Hif, List.append_nil]
  · wp_apply wp_slice_literal (V := GoString)
    isplitr
    · ipureintro; rfl
    iintro %l3 ⟨Hl3, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hargs $Hcap $Hl3] as %sl3 ⟨Hargs, -, -⟩
    iapply HΦ
    iapply ownTexts_cast ?_ $$ Hargs
    unfold argTextsD mainArgsRest
    rw [hT, ite_eq_right (c := c.Health' = go!"") Hif]
    simp only [settingTexts, List.map_append, List.append_assoc, List.cons_append]
    rfl

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
