/-
Lean-first (no Rocq counterpart).

# Laws of the proofs of `Return`, `SnapStore`, `LogDelete` (#68 H1 P2, 2026-11-29)

A fold's prefix one step longer (the loops over `Msgs`), and an owned `*Undo`'s field stores
(`LogDelete` and `SnapStore` set the `Keep` and `Suffix` of `Pre`'s fresh result before `Remember`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- A fold that evaluates: its prefix one element longer evaluates, through the step's value. -/
theorem foldlM_take_step {α β : Type} {f : β → α → EvalM β} {b r acc : β} {l : List α} {i : Nat} {x : α}
    (h : l.foldlM f b = .ok r) (hx : l[i]? = some x) (hi : (l.take i).foldlM f b = .ok acc) :
    ∃ acc', f acc x = .ok acc' ∧ (l.take (i + 1)).foldlM f b = .ok acc' := by
  rw [← List.take_append_drop (i + 1) l, List.foldlM_append] at h
  obtain ⟨r1, h1, -⟩ := bind_ok h
  refine ⟨r1, ?_, h1⟩
  rw [List.take_add_one, hx, Option.toList_some, List.foldlM_append, hi] at h1
  simp only [ok_bind, List.foldlM_cons, List.foldlM_nil] at h1
  obtain ⟨y, hy, h2⟩ := bind_ok h1
  cases h2; exact hy

/-- The test of a request for DeleteSuffix (`LogDelete`, B 199-203) or StoreEntries (`LogStore`'s `Storing`). -/
def State.ldOkB (s : State) (n : Str) (k : Nat) (f : Int) (m : Fact) : Bool :=
  m.type == go!"append" && m.dst == n && m.term == s.currentTerm[k]! && decide (f > m.prevLogIndex) &&
    decide (f - m.prevLogIndex ≤ m.entries.length)

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- `pre.Keep = w` on an owned `*Undo`: `{ u with keep := w }`. -/
theorem wp_set_undo_keep (q : Loc) (u : Undo) (w : w64) :
    {{ undoOwn (GF := GF) q u }}
      (App (Val (GoInstruction (GoStore go.int)))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.Undo, go!"Keep"]) #w)))
    {{ RET #(); undoOwn q { u with keep := sint.Z w } }} := by
  iintro %Φ Hq HΦ
  iunfold undoOwn at Hq
  icases Hq with ⟨%g, Hp, %Hr, #Hsf, #Hsn, #Hm, #Hv⟩
  icases (github_com.hashicorp.raft.examples.antithesis.check.Undo.Undo_access_store_Keep (GF := GF) q g w).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold undoOwn
  iexists _
  iframe Hp
  isplitr
  · ipureintro
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := Hr
    exact ⟨h1, h2, h3, rfl, h5, h6⟩
  iframe Hsf Hsn Hm Hv

/-- `pre.Suffix = sl` on an owned `*Undo`: `{ u with suffix := l }`. -/
theorem wp_set_undo_suffix (q : Loc) (u : Undo) (sl : GoSlice) (l : List Entry) :
    {{ undoOwn (GF := GF) q u ∗ logRO sl l }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.Entry.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.Undo, go!"Suffix"]) #sl)))
    {{ RET #(); undoOwn q { u with suffix := l } }} := by
  iintro %Φ ⟨Hq, #Hl⟩ HΦ
  iunfold undoOwn at Hq
  icases Hq with ⟨%g, Hp, %Hr, #Hsf, #Hsn, #Hm, #Hv⟩
  icases (github_com.hashicorp.raft.examples.antithesis.check.Undo.Undo_access_store_Suffix (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold undoOwn
  iexists _
  iframe Hp
  isplitr
  · ipureintro; exact Hr
  iframe Hl Hsn Hm Hv

/-- `LogDelete`'s `out`, `LogStore`'s `ns` (a `*State`): nil for `none`, an owned successor of the configuration `c`. -/
@[reducible] def ldOut (c : Config) (op : Loc) : Option State → IProp GF
  | none => iprop(⌜op = null⌝)
  | some st => iprop(stateOwn op st ∗ ⌜st.cfg = c⌝)

theorem confirmedRel_eq_iff {g1 g2 : G.Confirmed} {c1 c2 : Confirmed} (h1 : confirmedRel g1 c1)
    (h2 : confirmedRel g2 c2) : g1 = g2 ↔ c1 = c2 := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  cases g1; cases g2; cases c1; cases c2
  simp only at a1 b1 a2 b2
  subst a1 b1 a2 b2
  constructor
  · intro h; cases h; rfl
  · intro h
    simp only [Confirmed.mk.injEq] at h
    obtain ⟨h3, h4⟩ := h
    have e3 := (sint_eq_iff _ _).2 h3
    have e4 := (sint_eq_iff _ _).2 h4
    subst e3 e4; rfl

/-- A state's `Log` and `Confirmed` and its shape, from its fields. -/
theorem stateFields_logConf (g : G.State) (s : State) :
    stateFields (GF := GF) g s ⊢ logsRO g.Log' s.log ∗ confirmedsRO g.Confirmed' s.confirmed ∗ ⌜s.Wf⌝ := by
  iintro #Hf
  iNamed Hf
  iframe HLog HConfirmed
  ipureintro; exact HWf

end laws

end HraftCheck
end EtcdGrove
end Perennial
