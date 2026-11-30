/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/Storage__saveReady.lean`. Lean-first (no
Rocq counterpart): the image copied (`before`, `ownImage_to_pt`), the `Ready` applied through the
`Storage` calls' specs, then `splitImages` on the copy and the image after, and the image after encoded.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Storage__saveReady
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitImages
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Storage__ApplySnapshot
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Storage__SetHardState
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Storage__Append
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Storage__encode

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]

theorem Storage.saveReady.wp_proof
    (wp_SApplySnapshot : Storage.ApplySnapshot.spec (GF := GF) (hG := hG))
    (wp_SSetHardState : Storage.SetHardState.spec (GF := GF) (hG := hG))
    (wp_SAppend : Storage.Append.spec (GF := GF) (hG := hG))
    (wp_encode : Storage.encode.spec (GF := GF) (hG := hG))
    (wp_splitImages : splitImages.spec (GF := GF) (hG := hG)) :
    Storage.saveReady.spec (GF := GF) (hG := hG) := by
  intro s ms γs ip M hm snap sp dq sv ch hsp h sl k es write split sts eood R0 R1 R2
    Hns Hidx Hk Hks Hb Hbs Hms Hma
  wp_start as ⟨#Hrec, #Himg, HM, Hmeta, #Hh, #Hes, #Hstats, #Heood, HR0⟩
  icases ownImage_to_pt ip M $$ HM with ⟨%v, Hip, #Hv⟩
  wp_auto
  ihave HM := ownImage_of_pt ip v M $$ [$Hip $Hv]
  ihave Hbf := ownImage_of_pt before_ptr v M $$ [$before $Hv]
  -- the snapshot
  wp_join iprop(ownImage ip (snapImg M (if snap then some sv else none)) ∗
      (if snap then ownSnapM sp dq sv ∗ R1 else R0) ∗ sn_ptr ↦ sp ∗ s_ptr ↦ s)
    with [HM HR0 sn s]
  · try wp_auto
    wp_apply wp_SApplySnapshot s ms γs ip M sp dq sv eood R0 R1 (Hms rfl)
      $$ [$Hpkg $Hrec $Himg $HM $Heood $HR0] as %err ⟨Hsv, HR1, Hres⟩
    simp only [Hns rfl, ↓reduceIte]
    icases Hres with ⟨-, HM⟩
    try wp_auto
    wp_join_done
  iintro ⟨HM, HR1, sn, s⟩
  wp_auto
  -- the hard state
  wp_join iprop(ownImage ip (if ch then imgSetHardState (snapImg M (if snap then some sv else none)) h
      else snapImg M (if snap then some sv else none)) ∗ memStorMeta ms γs (if ch then h else hm) ∗
      s_ptr ↦ s ∗ hs_ptr ↦ hsp)
    with [HM Hmeta s hs]
  · try wp_auto
    wp_apply wp_SSetHardState s ms γs hm ip _ hsp h $$ [$Hpkg $Hrec $Hmeta $Himg $HM $Hh]
      as ⟨Hmeta, HM⟩
    try wp_auto
    wp_join_done
  iintro ⟨HM, Hmeta, s, hs⟩
  wp_auto
  -- the entries
  have Hpe : (if ch then imgSetHardState (snapImg M (if snap then some sv else none)) h
      else snapImg M (if snap then some sv else none)).prev = (snapImg M (if snap then some sv else none)).prev ∧
      (if ch then imgSetHardState (snapImg M (if snap then some sv else none)) h
      else snapImg M (if snap then some sv else none)).ents = (snapImg M (if snap then some sv else none)).ents := by
    cases ch <;> simp [imgSetHardState]
  have Hb' : uint.nat (snapImg M (if snap then some sv else none)).prev + 1 +
      (snapImg M (if snap then some sv else none)).ents.length + es.length < 2 ^ 63 := by
    cases snap
    · simpa [snapImg] using Hb
    · simp only [↓reduceIte, snapImg, imgApplySnapshot, List.length_nil]; have := Hbs rfl; omega
  ihave ⟨Hsv, HR1⟩ : iprop((if snap then ownSnapM sp dq sv else emp) ∗ (if snap then R1 else R0))
    $$ [HR1]
  · cases snap
    · simp only [Bool.false_eq_true, ↓reduceIte]; iframe
    · simp only [↓reduceIte]; iexact HR1
  wp_apply wp_SAppend s ms γs ip _ sl DFrac.discard k es (if snap then R1 else R0) R2 Hidx
      (by rw [Hpe.1, Hpe.2]; exact Hk) (by rw [Hpe.1, Hpe.2]; exact Hb') Hma
    $$ [$Hpkg $Hrec $Himg $HM $Hes $HR1] as ⟨-, HR2, HM⟩
  generalize HA : imgAppend (if ch then imgSetHardState (snapImg M (if snap then some sv else none)) h
      else snapImg M (if snap then some sv else none)) k es = A
  have HA' : saveAfter M (if snap then some sv else none) ch h k es = A := by rw [← HA]; rfl
  rw [HA']
  ihave Hfin : iprop((if snap then ownSnapM sp dq sv else emp) -∗ R2 -∗
      (if snap then ownSnapM sp dq sv ∗ R2 else R2)) $$ []
  · iintro Hs HR; cases snap
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HR
    · simp only [↓reduceIte]; iframe
  cases write
  · -- not written
    try wp_auto
    iapply HΦ
    iexists [], []
    ihave Hnil : (slice.nil ↦* ([] : List GoSlice) : IProp GF) $$ []
    · iapply ownSlice_nil
    iframe Hnil HM Hmeta Hes
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    isplitr
    · ipureintro; simp [ReadyImgs]
    iapply Hfin $$ Hsv HR2
  try wp_auto
  -- the split images
  ihave Hnil : (slice.nil ↦* ([] : List GoSlice) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hnilc := ownSliceCap_nil (GF := GF) (V := GoSlice)
  wp_join iprop(∃ (bl : List GoSlice) (isl : GoSlice) (cs : List Nat),
      imgs_ptr ↦ isl ∗ isl ↦* bl ∗ ownSliceCap GoSlice isl (DFrac.own 1) ∗
      ([∗list] b;I ∈ bl;(if split then splitPre M (if snap then some sv else none) ch A k es cs else []),
        b ↦* encStor I) ∗ ⌜ChunkCuts es.length cs⌝ ∗
      ownImage ip A ∗ (if snap then ownSnapM sp dq sv else emp) ∗ s_ptr ↦ s)
    with [imgs Hnil Hnilc HM Hsv s Hbf snap sn ents changed st]
  · -- not split
    iexists [], slice.nil, []
    iframe imgs Hnil Hnilc HM Hsv s
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro; exact ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  · -- split
    try wp_auto
    wp_join iprop(rs_ptr ↦ (if snap then sp else null) ∗ sn_ptr ↦ sp) with [rs sn]
    iintro ⟨rs, sn⟩
    wp_auto
    ihave ⟨Hso, Hsvb⟩ : iprop(snapOpt (if snap then sp else null) dq (if snap then some sv else none) ∗
        (snapOpt (if snap then sp else null) dq (if snap then some sv else none) -∗
          (if snap then ownSnapM sp dq sv else emp))) $$ [Hsv]
    · cases snap
      · simp only [Bool.false_eq_true, ↓reduceIte, snapOpt]; isplitr
        · ipureintro; trivial
        iintro -; iempintro
      · simp only [↓reduceIte, snapOpt]; iframe; iintro H; iexact H
    wp_apply wp_splitImages before_ptr ip M A _ dq (if snap then some sv else none) sl k es ch sts eood
        (fun sv' h => by cases snap <;> simp at h; subst h; exact Hns rfl)
        Hidx
        (fun h => by cases snap <;> simp at h; simpa [snapImg] using Hk)
        (fun sv' h hne => by cases snap <;> simp at h; subst h; exact Hks rfl hne)
        Hb (fun sv' h => by cases snap <;> simp at h; subst h; exact Hbs rfl)
      $$ [$Hpkg $Hbf $HM $Hso $Hes $Hstats $Heood] as %isl ⟨%bl, %cs, Hil, Hilc, Hbig, %Hcs, -, HM, Hso, -⟩
    ihave Hsv := Hsvb $$ Hso
    try wp_auto
    wp_join_done
    iexists bl, isl, cs
    try simp only [↓reduceIte]
    iframe
    try (ipureintro; exact Hcs)
  iintro ⟨%bl, %isl, %cs, imgs, Hil, Hilc, Hbig, %Hcs, HM, Hsv, s⟩
  wp_auto
  wp_apply wp_encode s ip A $$ [$Hpkg $Himg $HM] as %b ⟨Hb, -, HM⟩
  try wp_auto
  wp_apply wp_slice_literal (V := GoSlice) [b]
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hl, -⟩
  try wp_auto
  wp_apply wp_slice_append isl bl _ [b] (DFrac.own 1) $$ [$Hil $Hilc $Hl] as %isl' ⟨Hil, -, -⟩
  try wp_auto
  iapply HΦ
  iexists bl ++ [b], (if split then splitPre M (if snap then some sv else none) ch A k es cs else []) ++ [A]
  iframe Hil HM Hmeta Hes
  isplitl [Hbig Hb]
  · iapply BigSepL2.bigSepL2_snoc.2
    iframe
  isplitr
  · ipureintro; simp only [ReadyImgs, ↓reduceIte]; exact ⟨cs, Hcs, by rw [HA']⟩
  iapply Hfin $$ Hsv HR2

end proof

end kvraft
end EtcdGrove
end Perennial
