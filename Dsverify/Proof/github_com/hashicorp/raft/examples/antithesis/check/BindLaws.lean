/-
Lean-first (no Rocq counterpart).

# Laws the proofs of `binding.go`'s functions share (#68 H1 P2, 2026-11-29)

Small facts about `Rep.lean`'s predicates the binding's proofs (group P2) use beyond `StateLaws.lean`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Ops
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Parts

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

/-- A fold whose step adds at most one element. -/
theorem foldl_length_le {α : Type} (f : SSet → α → SSet) (hf : ∀ o a, (f o a).length ≤ o.length + 1) :
    ∀ (l : List α) (init : SSet), (l.foldl f init).length ≤ init.length + l.length
  | [], init => by simp
  | a :: l, init => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_length_le f hf l (f init a)
    have := hf init a
    omega

/-- `Acked`'s set has at most one more element than there are servers (`IsQuorum`'s `len*2`). -/
theorem State.acked_length (s : State) (k : Nat) (t c : Int) :
    (s.acked k t c).length ≤ s.cfg.server.length + 1 := by
  unfold State.acked
  refine Nat.le_trans (foldl_length_le _ ?_ _ _) (by simp; omega)
  intro o a
  split
  · omega
  · split
    · exact WOps.setAdd_length _ _
    · omega

/-- A pending request of a state within budget `b` (`k` a position): its numbers within `b`. -/
theorem State.Within.pending_at {b : Nat} {s : State} {k : Nat} {m : Fact} (h : s.Within b)
    (hk : k < s.pending.length) (hp : s.pending[k]! = some m) : m.NumsIn b :=
  h.pending _ (hp ▸ getElem!_mem hk) m rfl

/-- `Installing` holds: the pending request's entries are as many as the report's index. -/
theorem State.installing_len {s : State} {k : Nat} {ev : Event} {m : Fact} {x : Int}
    (h : s.installing k ev = .ok true) (hp : s.pending[k]! = some m) (hx : ev.index_ = .ok x) :
    (m.entries.length : Int) = x := by
  unfold State.installing at h
  rw [hp] at h
  simp only at h
  split at h
  · cases h
  obtain ⟨y, hy, h⟩ := bind_ok h
  rw [hx] at hy; cases hy
  split at h
  · cases h
  rename_i hne
  simpa using hne

/-- `a..b`, its first element. -/
theorem intRange_cons {a b : Int} (h : a ≤ b) : intRange a b = a :: intRange (a + 1) b := by
  unfold intRange
  have : (b - a + 1).toNat = (b - (a + 1) + 1).toNat + 1 := by omega
  rw [this, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · omega
  · apply List.map_congr_left; intro i _; simp only [Function.comp]; omega

/-- `a..b`, empty. -/
theorem intRange_nil {a b : Int} (h : b < a) : intRange a b = [] := by
  unfold intRange
  rw [show (b - a + 1).toNat = 0 by omega]
  rfl

/-- `SnapReq`'s request starts at the log's start. -/
theorem State.snapReq_prevLogIndex {s : State} {q r : Req} (h : s.snapReq q = .ok r) :
    r.prevLogIndex = 0 := by
  unfold State.snapReq at h
  revert h
  cases q.term_ with
  | error e => intro h; cases h
  | ok t =>
    cases q.index_ with
    | error e =>
      cases hh : s.ledLog.has t <;> cases hg : s.ledLog.get t <;>
        simp [bind, Except.bind, andM, Pure.pure, Except.pure, hh, hg]
    | ok i =>
      cases hh : s.ledLog.has t <;> cases hg : s.ledLog.get t <;>
        simp [bind, Except.bind, andM, Pure.pure, Except.pure, hh, hg]
      · intro h; cases h; rfl
      · intro h; cases h; rfl
      · split
        · cases subSeq _ 1 i <;> simp
          intro h; cases h; rfl
        · intro h; cases h; rfl

/-- `wp_auto` with `goose.wp.extras` (composite literals, `len`), if it makes progress. The binding's
proofs run with `goose.wp.extras false` otherwise, so that `wp_auto` stops at a method call (with the
extras it would unfold the callee's body) and the callee's spec applies. -/
macro "wpx" : tactic => `(tactic| ((try iintro -) <;> (try (set_option goose.wp.extras true in wp_auto))))

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- The nil slice holds the empty log (a `Fact`'s `Entries` left zero). -/
theorem logRO_nil : ⊢ logRO (GF := GF) slice.nil [] := by
  iunfold logRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

/-- The nil slice holds no facts. -/
theorem factsRO_nil : ⊢ factsRO (GF := GF) slice.nil [] := by
  iunfold factsRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  iapply BigSepL2.bigSepL2_nil.2
  iempintro

/-- The nil slice holds no votes. -/
theorem votesRO_nil : ⊢ votesRO (GF := GF) slice.nil [] := by
  iunfold votesRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

/-- Element `k` of a slice, as a points-to (to read a field of a struct element: split it with
`typedPointsto_split`), with `k` in bounds. -/
theorem sliceAt_elem {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (sl : GoSlice) (k : w64) (x : V)
    (hk : 0 ≤ sint.Z k) :
    sliceAt (GF := GF) sl k x ⊢ ⌜sint.Z k < sint.Z sl.len⌝ ∗ sliceIndexRef V (sint.Z k) sl ↦□ x := by
  iintro #H
  iunfold sliceAt at H
  icases H with ⟨%xs, #Hs, %Hx⟩
  ihave %Hl := ownSlice_len $$ Hs
  have hlt : sint.Z k < sint.Z sl.len := by
    have := (List.getElem?_eq_some_iff.1 Hx).1
    rw [Hl.1] at this; word
  icases ownSlice_elem_acc (sint.Z k) x sl _ xs hk Hx $$ Hs with ⟨#He, -⟩
  isplitr
  · ipureintro; exact hlt
  iexact He

/-- Go's `==` on two `Entry`s is the Lean's `=` of the entries they hold. -/
theorem entryRel_eq_iff {g1 g2 : G.Entry} {x1 x2 : Entry} (h1 : entryRel g1 x1) (h2 : entryRel g2 x2) :
    g1 = g2 ↔ x1 = x2 := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  cases g1; cases g2; cases x1; cases x2
  simp only at a1 b1 c1 a2 b2 c2
  subst b1 c1 b2 c2
  constructor
  · intro h; cases h; simp only [Entry.mk.injEq, and_true]; omega
  · intro h; cases h
    have := (sint_eq_iff _ _).2 (a1.trans a2.symm)
    subst this; rfl

/-- Go's field-by-field `==` on two `Entry`s (`Term`, `Type`, `Value`, in order) is the Lean's `==`. -/
theorem entryRel_beq {g1 g2 : G.Entry} {x1 x2 : Entry} (h1 : entryRel g1 x1) (h2 : entryRel g2 x2) :
    (x1 == x2) = (decide (g1.Term' = g2.Term') && decide (g1.Type' = g2.Type') &&
      decide (g1.Value' = g2.Value')) := by
  have hiff := entryRel_eq_iff h1 h2
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  rw [← hiff]
  cases g1; cases g2
  simp only [github_com.hashicorp.raft.examples.antithesis.check.Entry.mk.injEq, and_assoc]

/-- A built `*Req` frozen. -/
theorem reqPtrOwn_persist (p : Loc) (r : Req) : reqPtrOwn (GF := GF) p r ⊢ |==> reqPtrRO p r := by
  iintro Hp
  iunfold reqPtrOwn at Hp
  icases Hp with ⟨%g, Hg, #Hr⟩
  ipersist Hg
  imodintro
  iunfold reqPtrRO
  iexists g
  iframe Hg Hr

end laws

end HraftCheck
end EtcdGrove
end Perennial
