/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/entsSplit.lean`. Lean-first (no Rocq
counterpart): the number of entries, the first one's index and term, the log's start, then `holds`.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.entsSplit
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.holds
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.Entry__GetTerm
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

theorem entsSplit.wp_proof (wp_holds : holds.spec (GF := GF) (hG := hG))
    (wp_GetIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (wp_GetTerm : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG)) :
    entsSplit.spec (GF := GF) (hG := hG) := by
  intro p I sl dq es
  wp_start as ⟨Himg, Hes⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  iunfold entsPts at Hes
  icases Hes with ⟨%ls, Hls, #Hbig⟩
  ihave %Hlen := ownSlice_len $$ Hls
  ihave %Hbl := entsBig_length $$ Hbig
  wp_auto
  wp_if_destruct
  · -- no entries
    have Hnil : es = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [← Hbl, Hlen.1]; word
    subst Hnil
    try wp_auto
    iapply HΦ
    iframe Himg
    isplitr
    · ipureintro; rfl
    iunfold entsPts
    iexists ls
    iframe Hls Hbig
  obtain ⟨e0, rest, rfl⟩ : ∃ e0 rest, es = e0 :: rest := by
    cases es with
    | nil => exfalso; apply Hif; have h := Hlen.1; simp only [List.length_nil] at Hbl; rw [Hbl] at h; word
    | cons a b => exact ⟨a, b, rfl⟩
  icases entsBig_lookup ls (e0 :: rest) 0 e0 rfl $$ Hbig with ⟨%l, %Hl, #Hel⟩
  have Hpos : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
    have h := Hlen.1; simp only [List.length_cons] at Hbl; rw [Hbl] at h; constructor <;> word
  try wp_auto
  rw [ite_eq_left Hpos]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) ls dq l Hpos.1 $$ [Hls] as Hls
  · iframe Hls; ipureintro; exact Hl
  wp_apply wp_GetIndex.1 l DFrac.discard e0 $$ [Hel] with -
  · iframe Hel
  try wp_auto
  iunfold ownImage at Himg
  icases Himg with ⟨%hsp, %sp, %es', Himg⟩
  iNamed Himg
  try wp_auto
  ihave Himg : ownImage p I $$ [Hhs Hsnap Hprev HprevTerm Hents]
  · iunfold ownImage
    iexists hsp, sp, es'
    iframe # ∗
    ipureintro; exact ⟨Hwf, Hnn⟩
  wp_if_destruct
  · rw [ite_eq_left Hpos]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) ls dq l Hpos.1 $$ [Hls] as Hls
    · iframe Hls; ipureintro; exact Hl
    wp_apply wp_GetTerm.1 l DFrac.discard e0 $$ [Hel] with -
    · iframe Hel
    wp_apply wp_holds p I e0.Index' e0.Term' $$ [$Hpkg $Himg] as %b ⟨%Hb, Himg⟩
    try wp_auto
    iapply HΦ
    iframe Himg
    isplitr
    · ipureintro
      subst Hb
      have : uint.nat I.prev < uint.nat e0.Index' := by word
      by_cases h : imgHoldsAt I e0.Index' e0.Term' <;> simp [EntsSplitP, h, this]
    iunfold entsPts; iexists ls; iframe Hls Hbig
  · try wp_auto
    iapply HΦ
    iframe Himg
    isplitr
    · have : ¬ EntsSplitP I (e0 :: rest) := by intro ⟨h1, _⟩; apply Hif; word
      ipureintro; simp [this]
    iunfold entsPts; iexists ls; iframe Hls Hbig

end proof

end kvraft
end EtcdGrove
end Perennial
