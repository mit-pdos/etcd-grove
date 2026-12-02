/- Lean-first (no Rocq counterpart).
`Replica`'s proof (kvsimple.go; its spec's file). Not yet proved.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Replica
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.WellFormed
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.JoinAddrs
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.RunNode

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Net kvraft go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- A byte that is no separator of a piece of `splitBy` is in one of the pieces. -/
private theorem splitBy_mem (sep c : w8) (hc : c.toNat ≠ sep.toNat) :
    ∀ (s cur : GoString), (c ∈ s ∨ c ∈ cur) → ∃ x ∈ splitBy sep s cur, c ∈ x := by
  intro s
  induction s with
  | nil =>
    intro cur h
    refine ⟨cur.reverse, by simp [splitBy], ?_⟩
    rcases h with h | h
    · cases h
    · exact List.mem_reverse.mpr h
  | cons c' s ih =>
    intro cur h
    unfold splitBy
    split
    · rename_i hsep
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h; exact absurd hsep hc
        · obtain ⟨x, hx, hcx⟩ := ih [] (Or.inl h)
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
      · exact ⟨cur.reverse, List.mem_cons_self .., List.mem_reverse.mpr h⟩
    · rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact ih (c' :: cur) (Or.inr (by rw [h]; exact List.mem_cons_self ..))
        · exact ih (c' :: cur) (Or.inl h)
      · exact ih (c' :: cur) (Or.inr (List.mem_cons_of_mem _ h))

/-- The bytes of a numeral are digits. -/
private theorem digitsVal_digits : ∀ (s : GoString) (acc n : Nat), digitsVal s acc = some n →
    ∀ c ∈ s, isDigit c = true := by
  intro s
  induction s with
  | nil => intro _ _ _ c hc; cases hc
  | cons c' s ih =>
    intro acc n h c hc
    unfold digitsVal at h
    split at h
    · rename_i hd
      rcases List.mem_cons.mp hc with hc | hc
      · subst hc; exact hd
      · exact ih _ _ h c hc
    · cases h

private theorem decNat_digits {x : GoString} {n : Nat} (h : decNat x = some n) :
    ∀ c ∈ x, isDigit c = true := by
  unfold decNat at h
  split at h
  · cases h
  · exact digitsVal_digits _ _ _ h
  · split at h
    · cases h
    · exact digitsVal_digits _ _ _ h

/-- **A valid address has no comma** (so `JoinAddrs`' commas separate the addresses). -/
theorem addrOk_noComma {a : GoString} (h : addrOk a = true) : (44 : w8) ∉ a := by
  intro hm
  unfold addrOk at h
  split at h
  · rename_i n1 n2 n3 n4 pp hp
    obtain ⟨ip, ps, x1, x2, x3, x4, hs, hs', h1, h2, h3, h4, h5⟩ := parseAddr_some hp
    obtain ⟨x, hx, hcx⟩ := splitBy_mem 58 44 (by decide) a [] (Or.inl hm)
    rw [hs] at hx
    have hnd : isDigit (44 : w8) = false := by decide
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨y, hy, hcy⟩ := splitBy_mem 46 44 (by decide) _ [] (Or.inl hcx)
      rw [hs'] at hy
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [decNat_digits h1 _ hcy] at hnd; cases hnd
      · rw [decNat_digits h2 _ hcy] at hnd; cases hnd
      · rw [decNat_digits h3 _ hcy] at hnd; cases hnd
      · rw [decNat_digits h4 _ hcy] at hnd; cases hnd
    · simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      subst hx
      rw [decNat_digits h5 _ hcx] at hnd; cases hnd
  · cases h

theorem Replica.wp_proof (F : KvFacts GF) (rep : Loc → w64 → IProp GF)
    (cf : GoInterface → List w8 → IProp GF)
    (S : w64 → GoString → github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Options →
      GMap w64 GoString → IProp GF)
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_JoinAddrs : kvraft.JoinAddrs.spec (GF := GF) (hG := hG))
    (wp_RunNode : kvraft.RunNode.spec (GF := GF) (hG := hG) F rep cf S) :
    Replica.spec (GF := GF) (hG := hG) F S := by
  intro d ls i eof ed
  wp_start as ⟨#Hsl, Hres, #Heof, #Hed, #Hcc⟩
  ihave #Hkv : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  try wp_auto
  wp_apply wp_WellFormed d DFrac.discard ls $$ [$Hsl] as -
  cases hwf : wellFormed ls d.Voters' d.Dir'
  · try wp_auto
    iapply HΦ
    itrivial
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    itrivial
  have Hi : uint.nat i < ls.length := by rw [Hlen.1]; word
  have Hls : ls ≠ [] ∧ (∀ a ∈ ls, addrOk a = true) ∧ ls.length < 2 ^ 32 := by
    unfold wellFormed validAddrs at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨hok, -, h32, -, -⟩, -⟩ := hwf
    exact ⟨List.ne_nil_of_length_pos (by omega), hok, h32⟩
  have Hsplit : splitAddrs (joinAddrs ls) = ls :=
    splitAddrs_joinAddrs ls Hls.1 (fun a ha => addrOk_noComma (Hls.2.1 a ha))
  have Hid : uint.nat (i + W64 1) - 1 = uint.nat i := by have := Hls.2.2; word
  ihave Hres := Hres $$ []
  · ipureintro; exact ⟨trivial, Hi⟩
  try wp_auto
  wp_apply wp_JoinAddrs _ _ ls $$ [$Hkv $Hsl] as -
  try wp_auto
  wp_apply wp_RunNode (i + W64 1) (joinAddrs ls) d.Dir' d.Voters' true true true (W64 1048576)
      (W64 1048576) (W64 256) eof ed $$ [$Hkv Hres]
  · iframe Heof Hed Hcc
    iintro -
    rw [Hsplit, Hid]
    unfold simpleOpts
    iexact Hres
  iapply HΦ
  itrivial

end proof

end raft_kvsimple
end EtcdGrove
end Perennial
