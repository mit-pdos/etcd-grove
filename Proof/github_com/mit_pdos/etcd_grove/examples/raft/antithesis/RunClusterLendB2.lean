/-
Lean-first (no Rocq counterpart). #33 parity B2, harness round 32: the `nodesWg` slots' receipts for
`RunCluster`'s B2 proof (`HarnessDur.lean`'s `slotRcpt`, lead-approved):

- `receipts_le`: `b` receipts `slotRcpt` (tokens of `lendR`) and `m` more tokens are at most the
  authority's `n`;
- `lendR_alloc`: the receipts' authority at `N`, in its invariant (`antLendN`), and the `N` receipts;
- `slotLendLaw`: the lending law of the `nodesWg` join at the counter's limit, from that invariant,
  `N ≤ 5` and `ThreadBoundLe GF (2 ^ 31 - 5)` (`sync.tokJoin.lendLawCtr_of_bound` at `K = 5`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessDur

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- `b` receipts (single tokens of `γl`) and `m` tokens are at most the authority's `n`. -/
theorem receipts_le (γl : GName) (n : Nat) : ∀ (b m : Nat),
    ownTokAuth (GF := GF) γl n ∗ ownToks γl m ∗ sync.tokJoin.receipts (ownToks γl 1) b ⊢
      ⌜m + b ≤ n⌝ ∗ ownTokAuth γl n ∗ ownToks γl m ∗ sync.tokJoin.receipts (ownToks γl 1) b
  | 0, m => by
    iintro ⟨Ha, Hm, Hr⟩
    icombine Ha Hm gives %h
    iframe Ha Hm Hr
    ipureintro; omega
  | b + 1, m => by
    simp only [sync.tokJoin.receipts]
    iintro ⟨Ha, Hm, ⟨Hl, Hr⟩⟩
    ihave Hm1 := ownToks_add_2 1 m γl $$ [Hm Hl]
    · iframe Hm Hl
    icases receipts_le γl n b (m + 1) $$ [Ha Hm1 Hr] with ⟨%h, Ha, Hm1, Hr⟩
    · iframe Ha Hm1 Hr
    icases ownToks_add_1 1 m γl $$ Hm1 with ⟨Hm, Hl⟩
    iframe Ha Hm Hl Hr
    ipureintro; omega

/-- The `N` receipts out of a fresh authority at `N`. -/
theorem receipts_split (γl : GName) : ∀ (N : Nat),
    ownToks (GF := GF) γl N ⊢ [∗list] _j ∈ List.finRange N, ownToks γl 1
  | 0 => by
    iintro -; simp only [List.finRange_zero]; iapply (BigSepL.bigSepL_nil).2; iempintro
  | N + 1 => by
    iintro H
    icases ownToks_add_1 1 N γl $$ H with ⟨H, H1⟩
    rw [List.finRange_succ_last]
    iapply (BigSepL.bigSepL_snoc).2
    isplitl [H]
    · rw [BigSepL.bigSepL_map]
      iapply receipts_split γl N $$ H
    · iexact H1

/-- **The receipts' authority**: at `N`, in its invariant, with the `N` receipts. -/
theorem lendR_alloc (N : Nat) (E : CoPset) :
    ⊢ |={E}=> ∃ γl : GName, inv antLendN (ownTokAuth (GF := GF) γl N) ∗
      [∗list] _j ∈ List.finRange N, ownToks γl 1 := by
  imod ownTokAuth_alloc (GF := GF) with ⟨%γl, Ha⟩
  imod ownTokAuth_add N γl 0 $$ Ha with ⟨Ha, Ht⟩
  rw [Nat.zero_add]
  imod inv_alloc antLendN E (ownTokAuth (GF := GF) γl N) $$ [Ha] with #Hi
  · inext; iexact Ha
  imodintro
  iexists γl
  iframe Hi
  iapply receipts_split γl N $$ Ht

theorem antLendN_mask : (↑antLendN : CoPset) ⊆ ⊤ \ ↑antNodesN := by
  intro x hx
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h' => ?_⟩
  unfold antLendN at hx
  unfold antNodesN at h'
  exact ndot_ne_disjoint nroot (show "antithesis_lend" ≠ "antithesis_nodes" by decide) x ⟨hx, h'⟩

/-- **The `nodesWg` join's lending law** at the counter's limit, receipts `ownToks γl 1`: at most
`N ≤ 5` coexist (the authority's invariant), and the thread bound leaves room for five. -/
theorem slotLendLaw [hTB : ThreadBoundLe GF (2 ^ 31 - 5)] (γl : GName) (N : Nat) (hN : N ≤ 5) :
    inv antLendN (ownTokAuth (GF := GF) γl N) ⊢
      sync.tokJoin.lendLawCtr antNodesN (ownToks γl 1) := by
  iintro #Hi
  have hb : threadBound GF + 5 ≤ 2 ^ 31 := by
    have := hTB.threadBound_le; omega
  iapply sync.tokJoin.lendLawCtr_of_bound antNodesN (ownToks γl 1) 5 hb
  imodintro
  iintro %b Hr
  iinv Hi with >Ha Hclose
  · exact antLendN_mask
  imod ownToks_0 (GF := GF) γl with H0
  icases receipts_le γl N b 0 $$ [Ha H0 Hr] with ⟨%h, Ha, -, Hr⟩
  · iframe Ha H0 Hr
  imod Hclose $$ Ha with -
  imodintro
  iframe Hr
  ipureintro; omega

end lend

end AntHarness
end EtcdGrove
end Perennial
