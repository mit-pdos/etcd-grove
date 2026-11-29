/-
Lean-first (no Rocq counterpart). #33 parity B1/B2: `RunCluster`'s proofs' shared definitions and
lemmas (moved out of `RunCluster.lean`, the B1 proof, unchanged, for the B2 proof `RunClusterB2.lean`;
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

/-- **The run's configuration of a mode drawn within B1's mask** (`ModeRun`'s `R`). -/
def runCfgOf (m : H.Mode) (h : InScope b1Scope m) : AntSim.RunCfg where
  N := uint.nat m.Nodes'
  K := uint.nat m.Voters'
  boot := m.Boot'
  k := fun _ => modeK m
  md := scopeMd b1Scope m
  drv := modeDrv m
  hK := by
    have h3 : uint.nat (W64 3) = 3 := rfl
    have h5 : uint.nat (W64 5) = 5 := rfl
    obtain ⟨hN, hV, -⟩ := h
    rcases hV with hV | ⟨-, hN', hV⟩
    · rw [hV]; rcases hN with hN | hN <;> rw [hN] <;> omega
    · rw [hV, hN']; omega
  hKpar := fun _ => by
    have h3 : uint.nat (W64 3) = 3 := rfl
    have h5 : uint.nat (W64 5) = 5 := rfl
    obtain ⟨hN, hV, -⟩ := h
    rcases hV with hV | ⟨-, -, hV⟩
    · rw [hV]; rcases hN with hN | hN <;> rw [hN] <;> omega
    · rw [hV]; omega
  hpv := fun _ _ => rfl

theorem modeRun_runCfgOf (m : H.Mode) (h : InScope b1Scope m) :
    ModeRun b1Scope m (runCfgOf m h) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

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

/-- A mode within B1's mask: `1 ≤ Voters ≤ Nodes ≤ 5`. -/
theorem inScope_b1_sizes {m : H.Mode} (h : InScope b1Scope m) :
    1 ≤ uint.Z m.Voters' ∧ uint.Z m.Voters' ≤ uint.Z m.Nodes' ∧ uint.Z m.Nodes' ≤ 5 := by
  obtain ⟨hN, hV, -⟩ := h
  rcases hV with hV | ⟨-, hN5, hV3⟩
  · rw [hV]; rcases hN with hN | hN <;> rw [hN] <;> decide
  · rw [hN5, hV3]; decide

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

/-- **A made node, in the run** (`γ` its names, `γ.inCh j` its channel's): its read-only record (the
channel a bag of `inputOk` inputs) and its goroutine's state before `start`, at the fresh view. -/
theorem nodeMade_own (c : Loc) (γ : AntNames) (j : Fin γ.R.N) (n : Loc) :
    ⊢ nodeMade (GF := GF) c n j.val (γ.inCh j) -∗ viewFrag γ j (viewInit γ.R) -∗ nodeLive γ j -∗
      nodeDownRaft γ j ={⊤}=∗ nodeRO c γ n j ∗ nodeOwn c γ j n (viewInit γ.R) .down := by
  iintro Hm Hv Hl Hdr
  iunfold nodeMade at Hm
  icases Hm with ⟨%ch, %d, #Hc, #Hid, #Hname, #Hin, #Hich, Hoch, #Hd, #Hlog, Hdisk, Hmem, Hrn, Hst,
    Hrole, Hhs, Hcause, Happ, Hconf⟩
  imod start_bag (V := H.input) (inputOk γ j) (ChanState.Buffered []) ch (γ.inCh j) trivial
    $$ Hich Hoch with #Hbag
  imodintro
  isplitr
  · iunfold nodeRO
    iexists ch, d
    iframe Hc Hin Hbag Hd Hlog
    rw [show AntSim.nodeId j = W64 ((j.val : Int) + 1) from rfl]
    isplitr
    · iexact Hid
    iexact Hname
  · iunfold nodeOwn
    iexists d, null, null, null, null, null, zero_val GoString, W64 0
    dsimp only
    iframe Hd Hmem Hrn Hst Hrole Hhs Hcause Happ Hconf Hv Hl Hdr Hdisk
    isplitr
    · ipureintro; exact viewInit_normal γ.R
    ipureintro
    exact ⟨viewInit_fresh γ.R, rfl⟩

/-- **The network adders' shares joined**: what is left after `i` nodes and the shares of those `i`
nodes make the whole right. -/
theorem adders_join (c : Loc) (γ : AntNames) :
    ∀ i, i ≤ γ.R.N → netAdder (GF := GF) c γ (qh i) ∗
      ([∗list] j ∈ (List.finRange γ.R.N).take i, netAdder c γ (qh (j.val + 1))) ⊢ netAdder c γ 1
  | 0, _ => by
    simp only [List.take_zero]
    rw [show qh 0 = 1 from rfl]
    iintro ⟨H, -⟩; iexact H
  | i + 1, hi => by
    rw [finRange_take_succ i (by omega)]
    iintro ⟨H, Hl⟩
    icases (BigSepL.bigSepL_snoc).1 $$ Hl with ⟨Hl, Hi⟩
    iapply adders_join c γ i (by omega)
    iframe Hl
    unfold netAdder
    rw [← qh_succ i]
    iapply njAdder_join
    iframe H Hi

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
