/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/holds.lean`. Lean-first (no Rocq
counterpart): the log's start and length read, then the entry's term, through the `&&`s.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.holds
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

theorem holds.wp_proof (wp_GetTerm : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG)) :
    holds.spec (GF := GF) (hG := hG) := by
  intro p I i t
  wp_start as Himg
  iunfold ownImage at Himg
  icases Himg with ⟨%hsp, %sp, %es, Himg⟩
  iNamed Himg
  ihave %Hlen := entsPts_len $$ HentsO
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · have Hgt : uint.nat I.prev < uint.nat i := by word
      have Hle : uint.nat i - uint.nat I.prev ≤ I.ents.length := by word
      obtain ⟨e, He⟩ : ∃ e, I.ents[uint.nat i - uint.nat I.prev - 1]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      icases entsRO_lookup es I.ents _ e He $$ HentsO with ⟨%ls, %l, #Hls, #Hel, %Hl⟩
      try rw [ite_eq_left ⟨by word, by word⟩]
      wp_apply wp_load_slice_index es (sint.Z (i - I.prev - W64 1)) ls DFrac.discard l (by word)
        $$ [Hls] with -
      · iframe Hls; ipureintro
        rw [show (sint.Z (i - I.prev - W64 1)).toNat = uint.nat i - uint.nat I.prev - 1 by word]
        exact Hl.1
      wp_apply wp_GetTerm.1 l DFrac.discard e $$ [Hel] with -
      · iframe Hel
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro
        simp only [imgHoldsAt, He, Option.map_some, Option.some.injEq]
        by_cases h : e.Term' = t
        · simp [h, Hgt, Hle]
        · simp [h]
      iunfold ownImage
      iexists hsp, sp, es
      iframe # ∗
      ipureintro; exact ⟨Hwf, Hnn⟩
    · try wp_auto
      iapply HΦ
      isplitr
      · ipureintro
        symm; simp only [decide_eq_false_iff_not]
        intro ⟨_, h2, _⟩; apply Hif; word
      iunfold ownImage
      iexists hsp, sp, es
      iframe # ∗
      ipureintro; exact ⟨Hwf, Hnn⟩
  · try wp_auto
    iapply HΦ
    isplitr
    · ipureintro
      symm; simp only [decide_eq_false_iff_not]
      intro ⟨h1, _⟩; apply Hif; word
    iunfold ownImage
    iexists hsp, sp, es
    iframe # ∗
    ipureintro; exact ⟨Hwf, Hnn⟩

end proof

end kvraft
end EtcdGrove
end Perennial
