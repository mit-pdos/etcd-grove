/-
Lean-first (no Rocq counterpart).

# txnwork: the generator's recursion (kv scw, 2026-12-06)

`gen.op`, `gen.ops` and `gen.node` call one another (`op` a nested transaction's `node`, `node` its
branches' `ops`, `ops` each `op`), so no one of their proofs can take another's spec as a callee.
Their bodies are proved here over the triples of what they call, at budgets below a bound `k`
(`opT`, `opsT`, `nodeT`: the specs' triples); `gen__node.lean` closes the recursion by induction on
the bound (`node(b)` calls `ops` at `b` less its count, below `b` whenever it draws an operation),
and `gen__op.lean`/`gen__ops.lean` instantiate the bodies at the specs.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__key
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__end
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__ign
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__opt
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__upTo
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__left
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__cmp
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opCount
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenExt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- `gen.op.spec`'s triple. -/
abbrev gen.opT (g : Loc) (bud : Int) (ns : List NodeM) (nb : w64) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns ∗
      ⌜0 ≤ sint.Z nb ∧ sint.Z nb ≤ 128 ∧ 0 ≤ bud⌝ }}
    (App (Val #(methods (go.GoType.PointerType gen.ty) go!"op" #g)) (Val #nb))
  {{ (o : TOp) (bud' : Int) (ns' : List NodeM), RET #o; genOwn g bud' ns' ∗
      ⌜opOkG o ∧ Ext ns ns' (refsOps [o]) bud bud' (sint.Z nb)⌝ }}

/-- `gen.ops.spec`'s triple. -/
abbrev gen.opsT (g : Loc) (bud : Int) (ns : List NodeM) (n nb : w64) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns ∗
      ⌜0 ≤ sint.Z n ∧ 0 ≤ sint.Z nb ∧ sint.Z nb ≤ 128 ∧ 0 ≤ bud⌝ }}
    (App (App (Val #(methods (go.GoType.PointerType gen.ty) go!"ops" #g)) (Val #n)) (Val #nb))
  {{ (s : GoSlice) (os : List TOp) (bud' : Int) (ns' : List NodeM), RET #s; genOwn g bud' ns' ∗ s ↦* os ∗
      ⌜os.length = sint.nat n ∧ (∀ o ∈ os, opOkG o) ∧ Ext ns ns' (refsOps os) bud bud' (sint.Z nb)⌝ }}

/-- `gen.node.spec`'s triple. -/
abbrev gen.nodeT (g : Loc) (bud : Int) (ns : List NodeM) (b : w64) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns ∗
      ⌜0 ≤ sint.Z b ∧ sint.Z b ≤ 128 ∧ 0 ≤ bud⌝ }}
    (App (Val #(methods (go.GoType.PointerType gen.ty) go!"node" #g)) (Val #b))
  {{ (j : w64) (bud' : Int) (ns' : List NodeM), RET #j; genOwn g bud' ns' ∗
      ⌜sint.Z j = ns.length ∧ Ext ns ns' [sint.Z j] bud bud' (sint.Z b)⌝ }}

theorem nodeOwn_zero : ⊢ nodeOwn (GF := GF) (zero_val Node) ⟨[], [], []⟩ := by
  unfold nodeOwn
  iintro
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSlice_nil
  · iapply ownSlice_nil

theorem gen.op_body (wp_key : gen.key.spec (GF := GF) (hG := hG))
    (wp_end : gen.«end».spec (GF := GF) (hG := hG)) (wp_ign : gen.ign.spec (GF := GF) (hG := hG))
    (wp_opt : gen.opt.spec (GF := GF) (hG := hG)) (k : Int)
    (hnode : ∀ g bud ns b, sint.Z b < k → gen.nodeT (GF := GF) (hG := hG) g bud ns b) :
    ∀ g bud ns nb, sint.Z nb < k → gen.opT (GF := GF) (hG := hG) g bud ns nb := by
  intro g bud ns nb hk
  wp_start as ⟨Hg, %Hnb⟩
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  wp_auto
  iunfold pickSpec at Hpick
  wp_apply Hpick $$ [] as %r %Hr
  · ipureintro; decide
  ihave Hg : genOwn g bud ns $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v, nodes
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, Hbud⟩
    · iunfold pickSpec; iexact Hpick
  (try wp_auto)
  have hr4 : r = W64 0 ∨ r = W64 1 ∨ r = W64 2 ∨ r = W64 3 := by
    have h4 : uint.Z r < 4 := Hr
    have h0 : 0 ≤ uint.Z r := by word
    have : uint.Z r = 0 ∨ uint.Z r = 1 ∨ uint.Z r = 2 ∨ uint.Z r = 3 := by omega
    rcases this with h | h | h | h
    · left; word
    · right; left; word
    · right; right; left; word
    · right; right; right; word
  have hE : ∀ o : TOp, o.Kind' ≠ W64 3 → Ext ns ns (refsOps [o]) bud bud (sint.Z nb) := by
    intro o ho
    have : refsOps [o] = [] := by simp only [refsOps, List.filter_cons, ho, decide_false]; rfl
    rw [this]; exact Ext_refl ns bud _ Hnb.2.2
  rcases hr4 with rfl | rfl | rfl | rfl
  · -- TRange
    (try wp_auto)
    wp_apply wp_key $$ [$Hg] as %kk ⟨Hg, %Hk⟩
    (try wp_auto)
    wp_apply wp_end $$ [$Hg] as %e ⟨Hg, %He⟩
    (try wp_auto)
    wp_apply wp_opt $$ [$Hg] as %o ⟨Hg, %Ho⟩
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by unfold opOkG; simp only; refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> intro h <;> first | exact absurd h (by decide) | exact ⟨Hk, He, Ho⟩, hE _ (by simp only; decide)⟩
  · -- TPut
    (try wp_auto)
    wp_apply wp_key $$ [$Hg] as %kk ⟨Hg, %Hk⟩
    (try wp_auto)
    wp_apply wp_ign $$ [$Hg] as %ig %vv ⟨Hg, %Hiv⟩
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by unfold opOkG; simp only; refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> intro h <;> first | exact absurd h (by decide) | exact ⟨Hk, Hiv⟩, hE _ (by simp only; decide)⟩
  · -- TDel
    (try wp_auto)
    wp_apply wp_key $$ [$Hg] as %kk ⟨Hg, %Hk⟩
    (try wp_auto)
    wp_apply wp_end $$ [$Hg] as %e ⟨Hg, %He⟩
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by unfold opOkG; simp only; refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> intro h <;> first | exact absurd h (by decide) | exact ⟨Hk, He⟩, hE _ (by simp only; decide)⟩
  · -- TTxn
    (try wp_auto)
    wp_apply hnode g bud ns nb hk $$ [$Hg] as %j %bud' %ns' ⟨Hg, %Hj⟩
    · ipureintro; exact Hnb
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    refine ⟨by unfold opOkG; simp only; refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd h (by decide), ?_⟩
    have hj := Hj.2
    simp only [refsOps, List.filter_cons, decide_true, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil]
    exact hj

theorem gen.ops_body (k : Int)
    (hop : ∀ g bud ns nb, sint.Z nb < k → gen.opT (GF := GF) (hG := hG) g bud ns nb) :
    ∀ g bud ns n nb, (0 < sint.Z n → sint.Z nb < k) → gen.opsT (GF := GF) (hG := hG) g bud ns n nb := by
  intro g bud ns n nb hk
  wp_start as ⟨Hg, %Hn⟩
  wp_auto
  wp_apply wp_slice_make3 (V := TOp) (W64 0) n (by constructor <;> word)
    as %o0 ⟨Ho, Hocap, -⟩
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  rw [List.replicate_zero]
  (try wp_auto)
  ihave HI : (∃ (i : w64) (o : GoSlice) (os : List TOp) (bud1 : Int) (ns1 : List NodeM),
      "i" ∷ i_ptr ↦ i ∗ "out" ∷ out_ptr ↦ o ∗
      "Ho" ∷ o ↦* os ∗ "Hocap" ∷ ownSliceCap TOp o (DFrac.own 1) ∗ "Hg" ∷ genOwn g bud1 ns1 ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z n ∧ os.length = sint.nat i ∧ (∀ o ∈ os, opOkG o) ∧
        Ext ns ns1 (refsOps os) bud bud1 (sint.Z nb)⌝ :
      IProp GF) $$ [i out Ho Hocap Hg]
  · iexists W64 0, o0, [], bud, ns
    iframe
    ipureintro
    refine ⟨by word, by word, rfl, by simp, ?_⟩
    have : refsOps [] = [] := rfl
    rw [this]; exact Ext_refl ns bud _ Hn.2.2.2
  wp_for HI
  rcases Classical.em (sint.Z i < sint.Z n) with hc | hc
  · simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply hop g bud1 ns1 nb (hk (by omega)) $$ [$Hg] as %op %bud2 %ns2 ⟨Hg, %Hop⟩
    · ipureintro; exact ⟨Hn.2.1, Hn.2.2.1, Hi.2.2.2.2.bud0⟩
    (try wp_auto)
    wp_apply wp_slice_literal (l := [op])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
    wp_for_post
    iframe
    iexists i + W64 1, o', os ++ [op], bud2, ns2
    iframe
    ipureintro
    have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    refine ⟨by word, by word, by rw [List.length_append, Hi.2.2.1, hi1]; rfl, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_append.1 hc' with h | h
      · exact Hi.2.2.2.1 c' h
      · rw [List.mem_singleton.1 h]; exact Hop.1
    · rw [refsOps_append]; exact Ext_trans Hi.2.2.2.2 Hop.2
  · simp only [hc, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    refine ⟨?_, Hi.2.2.2.1, Hi.2.2.2.2⟩
    rw [Hi.2.2.1]
    word

theorem gen.node_body (wp_left : gen.left.spec (GF := GF) (hG := hG))
    (wp_upTo : gen.upTo.spec (GF := GF) (hG := hG)) (wp_cmp : gen.cmp.spec (GF := GF) (hG := hG))
    (wp_opCount : opCount.spec (GF := GF) (hG := hG)) (k : Int)
    (hops : ∀ g bud ns n nb, (0 < sint.Z n → sint.Z nb < k) → gen.opsT (GF := GF) (hG := hG) g bud ns n nb) :
    ∀ g bud ns b, sint.Z b ≤ k → gen.nodeT (GF := GF) (hG := hG) g bud ns b := by
  intro g bud ns b hk
  wp_start as ⟨Hg, %Hb⟩
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hns
  icases ownSlice_len _ _ _ $$ Hs with %Hslen
  wp_auto
  wp_apply wp_slice_literal (l := [zero_val Node])
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hl1, -⟩
  wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s1 ⟨Hs, Hc, -⟩
  (try wp_auto)
  ihave Hz := nodeOwn_zero (GF := GF)
  ihave Hg : genOwn g bud (ns ++ [⟨[], [], []⟩]) $$ [Hv Hs Hc Hns Hz]
  · iunfold genOwn
    iexists { sz' := v.sz', pick' := v.pick', budget' := v.budget', subs' := s1 }, nodes ++ [zero_val Node]
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, Hbud⟩
    isplitl []
    · iexact Hpick
    iapply BigSepL2.bigSepL2_singleton.2
    iexact Hz
  simp only [Hsz]
  wp_apply wp_left $$ [$Hg] as %nc ⟨Hg, %Hnc⟩
  (try wp_auto)
  wp_apply wp_upTo $$ [$Hg] as %n ⟨Hg, %Hn⟩
  · ipureintro; constructor <;> word
  (try wp_auto)
  iunfold genOwn at Hg
  icases Hg with ⟨%v1, %nodes1, Hv, %Hvs1, #Hpick1, Hs, Hc, Hns⟩
  (try wp_auto)
  have hnb : sint.Z n ≤ bud := by word
  ihave Hg : genOwn g (bud - sint.Z n) (ns ++ [⟨[], [], []⟩]) $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists { sz' := v1.sz', pick' := v1.pick', budget' := v1.budget' - n, subs' := v1.subs' }, nodes1
    iframe
    isplitr
    · ipureintro; refine ⟨Hvs1.1, ?_⟩; simp only; have := Hvs1.2; word
    · iexact Hpick1
  wp_apply wp_slice_make3 (V := Cmp) (W64 0) n (by constructor <;> word) as %o0 ⟨Ho, Hocap, -⟩
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  rw [List.replicate_zero]
  (try wp_auto)
  ihave HI : (∃ (m : w64) (o : GoSlice) (cs : List Cmp),
      "n" ∷ n_ptr ↦ m ∗ "cmps" ∷ cmps_ptr ↦ o ∗
      "Ho" ∷ o ↦* cs ∗ "Hocap" ∷ ownSliceCap Cmp o (DFrac.own 1) ∗
      "Hg" ∷ genOwn g (bud - sint.Z n) (ns ++ [⟨[], [], []⟩]) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z m ∧ sint.Z m ≤ sint.Z n ∧ (cs.length : Int) + sint.Z m = sint.Z n ∧
        ∀ c ∈ cs, cmpOkG c⌝ : IProp GF) $$ [n cmps Ho Hocap Hg]
  · iexists n, o0, []
    iframe
    ipureintro
    refine ⟨by word, by word, by simp, by simp⟩
  wp_for HI
  rcases Classical.em (sint.Z (W64 0) < sint.Z m) with hc | hc
  · simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_cmp $$ [$Hg] as %c ⟨Hg, %Hcm⟩
    (try wp_auto)
    wp_apply wp_slice_literal (l := [c])
    isplitr
    · ipureintro; rfl
    iintro %lsl2 ⟨Hl1, -⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
    wp_for_post
    iframe
    iexists m - W64 1, o', cs ++ [c]
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [List.length_append]; simp only [List.length_singleton]; word, ?_⟩
    intro c' hc'
    rcases List.mem_append.1 hc' with h | h
    · exact Hi.2.2.2 c' h
    · rw [List.mem_singleton.1 h]; exact Hcm
  simp only [hc, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
  have hcs : (cs.length : Int) = sint.Z n := by have := Hi.2.2.1; word
  (try wp_auto)
  wp_apply wp_left $$ [$Hg] as %lnt ⟨Hg, %Hlnt⟩
  wp_apply wp_upTo $$ [$Hg] as %nt ⟨Hg, %Hnt⟩
  · ipureintro; constructor <;> word
  (try wp_auto)
  iunfold genOwn at Hg
  icases Hg with ⟨%vnt, %nodesnt, Hv, %Hvsnt, #Hpicknt, Hs, Hc, Hns⟩
  (try wp_auto)
  have hntb : sint.Z nt ≤ bud - sint.Z n := by word
  ihave Hg : genOwn g (bud - sint.Z n - sint.Z nt) (ns ++ [⟨[], [], []⟩]) $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists { sz' := vnt.sz', pick' := vnt.pick', budget' := vnt.budget' - nt, subs' := vnt.subs' }, nodesnt
    iframe
    isplitr
    · ipureintro; refine ⟨Hvsnt.1, ?_⟩; simp only; have := Hvsnt.2; word
    · iexact Hpicknt
  (try wp_auto)
  wp_apply wp_left $$ [$Hg] as %lne ⟨Hg, %Hlne⟩
  wp_apply wp_upTo $$ [$Hg] as %ne ⟨Hg, %Hne⟩
  · ipureintro; constructor <;> word
  (try wp_auto)
  iunfold genOwn at Hg
  icases Hg with ⟨%vne, %nodesne, Hv, %Hvsne, #Hpickne, Hs, Hc, Hns⟩
  (try wp_auto)
  have hneb : sint.Z ne ≤ bud - sint.Z n - sint.Z nt := by word
  ihave Hg : genOwn g (bud - sint.Z n - sint.Z nt - sint.Z ne) (ns ++ [⟨[], [], []⟩]) $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists { sz' := vne.sz', pick' := vne.pick', budget' := vne.budget' - ne, subs' := vne.subs' }, nodesne
    iframe
    isplitr
    · ipureintro; refine ⟨Hvsne.1, ?_⟩; simp only; have := Hvsne.2; word
    · iexact Hpickne
  (try wp_auto)
  wp_apply wp_slice_make2 (V := TOp) nt as %st ⟨Hst, -⟩
  · ipureintro; word
  (try wp_auto)
  wp_apply wp_slice_make2 (V := TOp) ne as %se ⟨Hse, -⟩
  · ipureintro; word
  icases ownSlice_len _ _ _ $$ Ho with %Holen
  icases ownSlice_len _ _ _ $$ Hst with %Hstlen
  icases ownSlice_len _ _ _ $$ Hse with %Hselen
  simp only [List.length_replicate] at Hstlen Hselen
  wp_apply wp_opCount o st se cs.length (sint.nat nt) (sint.nat ne)
  · ipureintro; refine ⟨Holen.1.symm, Hstlen.1.symm, Hselen.1.symm, Holen.2, Hstlen.2, Hselen.2⟩
  iclear Hst Hse
  (try wp_auto)
  have hntb : sint.Z nt ≤ sint.Z b := by word
  have hneb : sint.Z ne ≤ sint.Z b := by word
  have hncb : sint.Z n ≤ sint.Z b := by word
  have hnt0 : 0 ≤ sint.Z nt := Hnt.1
  have hne0 : 0 ≤ sint.Z ne := Hne.1
  have hntn : ((sint.nat nt : Nat) : Int) = sint.Z nt := by word
  have hnen : ((sint.nat ne : Nat) : Int) = sint.Z ne := by word
  generalize hMd : max (max ((cs.length : Nat) : Int) ((sint.nat nt : Nat) : Int)) ((sint.nat ne : Nat) : Int) = M
  rw [hntn, hnen, hcs] at hMd
  have hMb : M ≤ sint.Z b := by omega
  have hM0 : 0 ≤ M := by omega
  have hM : sint.Z (b - W64 M) = sint.Z b - M := by word
  have hnbk : ∀ x : w64, (x = nt ∨ x = ne) → 0 < sint.Z x → sint.Z (b - W64 M) < k := by
    intro x hx hx0
    rw [hM]
    rcases hx with rfl | rfl <;> omega
  have hnb0 : 0 ≤ sint.Z (b - W64 M) := by rw [hM]; omega
  have hnb128 : sint.Z (b - W64 M) ≤ 128 := by rw [hM]; omega
  wp_apply hops g _ _ nt _ (hnbk nt (Or.inl rfl)) $$ [$Hg] as %sth %th %bud4 %ns1 ⟨Hg, Hth, %Hth⟩
  · ipureintro; refine ⟨hnt0, hnb0, hnb128, ?_⟩; word
  (try wp_auto)
  wp_apply hops g _ _ ne _ (hnbk ne (Or.inr rfl)) $$ [$Hg] as %sel %el %bud5 %ns2 ⟨Hg, Hel, %Hel⟩
  · ipureintro; exact ⟨hne0, hnb0, hnb128, Hth.2.2.bud0⟩
  (try wp_auto)
  have hE := Ext_trans Hth.2.2 Hel.2.2
  have hl2 : ns.length + 1 ≤ ns2.length := by have := hE.le; simp at this; omega
  have hiv : sint.Z v.subs'.len = ns.length := by have := Hslen; word
  iunfold genOwn at Hg
  icases Hg with ⟨%v6, %nodes6, Hv, %Hvs6, #Hpick6, Hs, Hc, Hns⟩
  ihave %Hl6 := BigSepL2.bigSepL2_length $$ Hns
  icases ownSlice_len _ _ _ $$ Hs with %Hs6len
  (try wp_auto)
  have h6 : (nodes6.length : Int) = sint.Z v6.subs'.len := by have := Hs6len; word
  ipersist Ho
  ipersist Hth
  ipersist Hel
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
  wp_apply wp_store_slice_index v6.subs' (sint.Z v.subs'.len) nodes6
      ({ Cmps' := o, Then' := sth, Else' := sel } : Node) $$ [Hs] as Hs
  · iframe Hs; ipureintro; omega
  rw [show (sint.Z v.subs'.len).toNat = ns.length by omega]
  obtain ⟨x1, hx1⟩ : ∃ x, nodes6[ns.length]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨x2, hx2⟩ : ∃ x, ns2[ns.length]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  icases (BigSepL2.bigSepL2_insert_acc (Φ := fun _ n m => nodeOwn (GF := GF) n m) hx1 hx2) $$ Hns
    with ⟨-, Hset⟩
  ihave Hns := Hset $$ %({ Cmps' := o, Then' := sth, Else' := sel } : Node) %(⟨cs, th, el⟩ : NodeM) [Ho Hth Hel]
  · unfold nodeOwn
    isplitl [Ho]
    · iexact Ho
    isplitl [Hth]
    · iexact Hth
    · iexact Hel
  (try wp_auto)
  have hopc : (opcN ⟨cs, th, el⟩ : Int) = M := by
    simp only [opcN]
    have h1 := Hth.1
    have h2 := Hel.1
    omega
  iapply HΦ
  isplitl [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v6, nodes6.set ns.length ({ Cmps' := o, Then' := sth, Else' := sel } : Node)
    iframe
    isplitr
    · ipureintro; exact Hvs6
    · iexact Hpick6
  ipureintro
  refine ⟨hiv, ?_⟩
  rw [hiv]
  have h1 := Hth.2.2
  have h2 := Hel.2.2
  rw [hM, ← hopc] at h1 h2
  refine Ext_node ns ns1 ns2 cs th el bud (bud - sint.Z n - sint.Z nt - sint.Z ne) bud4 bud5 (sint.Z b)
    ?_ h1 h2 (by omega) Hi.2.2.2 ?_
  · have := Hth.1; have := Hel.1; omega
  · intro op hop
    rcases List.mem_append.1 hop with h | h
    · exact Hth.2.1 op h
    · exact Hel.2.1 op h

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
