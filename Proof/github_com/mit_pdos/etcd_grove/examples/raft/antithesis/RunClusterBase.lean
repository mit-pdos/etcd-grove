/-
Lean-first (no Rocq counterpart). #33 parity B1/B2: `RunCluster`'s proofs' shared definitions and
lemmas (moved out of B1's proof of `RunCluster`, unchanged, for B2's, `RunCluster.lean`;
#33 parity B2, harness round 33): the run's configuration of a mode within B1's mask (`runCfgOf`)
and the fresh views (`viewInit`); the network adders' shares (`qh`); lists over `finRange`; a made
node (`nodeMade`, `nodeMade_own`); the read-only range loop (`wp_slice_for_range_ro`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunClusterAlloc

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

attribute [-instance] pure_wp_slice_for_range

/-! ## The run's configuration and fresh views -/

section cfg
variable [GooseExts]

/-- A node's raft state at the run's start (`PInitR`). -/
def rInit (R : AntSim.RunCfg) : RState :=
  { p := { term := W64 (if R.boot then 1 else 0), vote := W64 0, lead := W64 0, role := .follower,
           votes := ∅, outbox := [], base := base0, log := AntSim.bootLog R, commit := W64 0,
           matched := ∅ },
    applied := W64 0, pci := W64 0, snap := false, cidx := 0, cfg := R.c0, fp := [] }

/-- **A node's view at the run's start** (`FreshView`): not running, nothing delivered, its disk its
state's. -/
def viewInit (R : AntSim.RunCfg) : AntSim.NodeView :=
  { r := rInit R, delivered := [], dur := AntSim.durOf (rInit R), conf := R.c0, alive := false,
    byE := go!"boot" }

theorem viewInit_fresh (R : AntSim.RunCfg) : AntSim.FreshView R (viewInit R) := by
  unfold AntSim.FreshView AntSim.PInitR AntSim.NodeView.Idle
  and_intros <;> rfl

theorem viewInit_full (R : AntSim.RunCfg) : (viewInit R).r.full = AntSim.bootLog R := rfl

theorem viewInit_normal (R : AntSim.RunCfg) : ViewNormal (viewInit R) := by
  refine ⟨?_, fun m h => by cases h⟩
  rw [viewInit_full]
  unfold AntSim.bootLog
  split
  · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
  · intro e he; cases he

/-- The network adders' shares: node `j` takes `qh (j + 1)`, and `qh i` is what is left after `i`
nodes (`qh i = qh (i + 1) + qh (i + 1)`). -/
def qh : Nat → Qp
  | 0 => 1
  | n + 1 => (qh n).half

theorem qh_succ (n : Nat) : qh (n + 1) + qh (n + 1) = qh n := Qp.half_add_half _

end cfg

/-! ## List lemmas over `finRange` -/

theorem finRange_take_succ {N : Nat} (i : Nat) (hi : i < N) :
    (List.finRange N).take (i + 1) = (List.finRange N).take i ++ [⟨i, hi⟩] := by
  rw [List.take_add_one]
  congr
  simp [hi]

theorem finRange_drop_cons {N : Nat} (i : Nat) (hi : i < N) :
    (List.finRange N).drop i = ⟨i, hi⟩ :: (List.finRange N).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp

section lists
variable {GF : BundledGFunctors}

/-- A big separating conjunction over a list of length `N`, indexed, as one over `finRange N`. -/
theorem bigSepL_finRange_of {A : Type} [Inhabited A] :
    ∀ (l : List A) (Φ : Nat → A → IProp GF) (N : Nat), l.length = N →
      ([∗list] i ↦ x ∈ l, Φ i x) ⊢ [∗list] j ∈ List.finRange N, Φ j.val l[j.val]!
  | [], Φ, N, hl => by
    subst hl
    simp only [List.length_nil, List.finRange_zero]
    iintro -
    iapply (BigSepL.bigSepL_nil).2; iempintro
  | a :: l, Φ, N, hl => by
    subst hl
    rw [List.length_cons, List.finRange_succ]
    iintro H
    icases (BigSepL.bigSepL_cons).1 $$ H with ⟨Ha, Hl⟩
    iapply (BigSepL.bigSepL_cons).2
    isplitl [Ha]
    · simp only [Fin.val_zero, List.getElem!_cons_zero]; iexact Ha
    rw [BigSepL.bigSepL_map]
    ihave Hl' := bigSepL_finRange_of l (fun i x => Φ (i + 1) x) l.length rfl $$ Hl
    iapply BigSepL.bigSepL_impl $$ Hl'
    iintro !> %k %j %_ H
    simp only [Fin.val_succ, List.getElem!_cons_succ]
    iexact H

theorem bigSepL_fupd {A : Type} [hG : InvGS GF] (E : CoPset) (Φ : A → IProp GF) :
    ∀ l : List A, ([∗list] x ∈ l, |={E}=> Φ x) ⊢ |={E}=> [∗list] x ∈ l, Φ x
  | [] => by
    iintro -; imodintro; iapply (BigSepL.bigSepL_nil).2; iempintro
  | a :: l => by
    iintro H
    icases (BigSepL.bigSepL_cons).1 $$ H with ⟨Ha, Hl⟩
    imod Ha with Ha
    imod (bigSepL_fupd E Φ l) $$ Hl with Hl
    imodintro
    iapply (BigSepL.bigSepL_cons).2
    iframe Ha Hl

theorem map_fst_getElem! {A B : Type} [Inhabited A] [Inhabited B] (l : List (A × B)) (i : Nat)
    (hi : i < l.length) : (l.map Prod.fst)[i]! = (l[i]!).1 := by
  rw [getElem!_pos (l.map Prod.fst) i (by simpa using hi), getElem!_pos l i hi]
  simp

end lists

section made
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **Node `i`'s goroutine's memory as `RunCluster` makes it** (`&node{c, id: i + 1, name, in, disk}`,
before the run's names exist): the read-only fields (its input channel's at `γch`, empty), the
logger's cell in its invariant, a fresh disk, and every other field zero. -/
def nodeMade (c n : Loc) (i : Nat) (γch : ChanNames) : IProp GF :=
  iprop(∃ (ch d : Loc),
    n.[H.node, go!"c"] ↦□ c ∗ n.[H.node, go!"id"] ↦□ W64 ((i : Int) + 1) ∗
    n.[H.node, go!"name"] ↦□ AntSim.nameOf (W64 ((i : Int) + 1)) ∗ n.[H.node, go!"in"] ↦□ ch ∗
    isChan ch γch H.input ∗ ownChan γch H.input (ChanState.Buffered []) ∗
    n.[H.node, go!"disk"] ↦□ d ∗ inv antLogN (∃ k : w64, n.[H.node, go!"autoLeft"] ↦ k) ∗
    diskOwn d ⟨W64 0, W64 0, W64 0, []⟩ ∗ nodeMemB1 n ∗
    n.[H.node, go!"rn"] ↦ null ∗ n.[H.node, go!"store"] ↦ null ∗
    n.[H.node, go!"role"] ↦ (zero_val GoString) ∗ n.[H.node, go!"hs"] ↦ null ∗
    n.[H.node, go!"cause"] ↦ null ∗ n.[H.node, go!"applied"] ↦ W64 0 ∗
    n.[H.node, go!"conf"] ↦ null)

end made

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A range loop over a slice the loop only reads** (a copy of
`idNames.lean`'s `wp_slice_for_range_ro`, private there). -/
theorem wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop

end AntHarness
end EtcdGrove
end Perennial
