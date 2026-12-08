/-
The writer right's camera (R4-A, `boltWr`): `FracAuth Nat` at the name `B.wr`. The writer slot
(`Inv/WrSlot.lean`) holds the authority `●F n`, `n` the writers begun since the last `DB.Sync`; a share
`q` of the right is a fragment `◯F{q} k`, synced when `k = 0` (`boltWrDef`).
-/
module

public import Proof.go_etcd_io.bbolt.Inv.State
public import Iris.Algebra.Lib.FracAuth
public import Iris.Algebra.Numbers

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Iris Iris.BI Iris.ProofMode OFE FracAuth

/-- The writer right's camera: a fractional authority over the count of writers begun. -/
abbrev WrA := FracAuth (A := Nat)

section wr
variable {GF : BundledGFunctors} [AllG GF]

/-- **A share `q` of the writer right, synced (`s`) or not** (`boltWr`'s body). -/
def boltWrDef (B : BNs) (q : Qp) (s : Bool) : IProp GF :=
  iprop(∃ k : Nat, own B.wr (◯F{q} k : WrA) ∗ ⌜s = true → k = 0⌝)

instance boltWrDef_timeless (B : BNs) (q : Qp) (s : Bool) : Timeless (boltWrDef (GF := GF) B q s) := by
  unfold boltWrDef; infer_instance

theorem wr_nat_op (a b : Nat) : ORA.op a b = a + b := rfl

theorem wrFrag_op (γ : GName) (q1 q2 : Qp) (k1 k2 : Nat) :
    own (GF := GF) γ (◯F{q1 + q2} (k1 + k2) : WrA) ⊣⊢
      own γ (◯F{q1} k1 : WrA) ∗ own γ (◯F{q2} k2 : WrA) := by
  rw [← wr_nat_op, frag_op]; exact own_op γ _ _

theorem boltWrDef_split (B : BNs) (q1 q2 : Qp) (s : Bool) :
    boltWrDef (GF := GF) B (q1 + q2) s ⊢ boltWrDef B q1 s ∗ boltWrDef B q2 s := by
  unfold boltWrDef
  iintro ⟨%k, H, %hk⟩
  rw [show k = k + 0 from rfl] at *
  ihave ⟨H1, H2⟩ := (wrFrag_op B.wr q1 q2 k 0).1 $$ H
  isplitl [H1]
  · iexists k; iframe; ipureintro; exact hk
  · iexists 0; iframe; ipureintro; intro; rfl

theorem boltWrDef_combine (B : BNs) (q1 q2 : Qp) (s1 s2 : Bool) :
    boltWrDef (GF := GF) B q1 s1 ∗ boltWrDef B q2 s2 ⊢ boltWrDef B (q1 + q2) (s1 && s2) := by
  unfold boltWrDef
  iintro ⟨⟨%k1, H1, %h1⟩, ⟨%k2, H2, %h2⟩⟩
  ihave H := (wrFrag_op B.wr q1 q2 k1 k2).2 $$ [H1 H2]
  · iframe
  iexists k1 + k2; iframe; ipureintro
  intro h; simp only [Bool.and_eq_true] at h; rw [h1 h.1, h2 h.2]

theorem boltWrDef_unsync (B : BNs) (q : Qp) (s : Bool) :
    boltWrDef (GF := GF) B q s ⊢ boltWrDef B q false := by
  unfold boltWrDef
  iintro ⟨%k, H, -⟩
  iexists k; iframe; ipureintro; intro h; cases h

/-- The whole fragment is the authority's count. -/
theorem wr_agree (γ : GName) (n k : Nat) :
    own (GF := GF) γ (●F n : WrA) ∗ own γ (◯F{1} k : WrA) ⊢ ⌜n = k⌝ := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  ipureintro; exact agree h

/-- A fragment's count is at most the authority's. -/
theorem wr_le (γ : GName) (n k : Nat) (q : Qp) :
    own (GF := GF) γ (●F n : WrA) ∗ own γ (◯F{q} k : WrA) ⊢ ⌜k ≤ n⌝ := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  ipureintro
  obtain ⟨z, hz⟩ := (CommMonoidLike.included_iff).1 (included_total h)
  omega

/-- Two fragments, one whole, are not valid together. -/
theorem wr_frag_excl (γ : GName) (q : Qp) (k k' : Nat) :
    own (GF := GF) γ (◯F{1} k : WrA) ∗ own γ (◯F{q} k' : WrA) ⊢ False := by
  iintro ⟨H1, H2⟩
  ihave H := (wrFrag_op γ 1 q k k').2 $$ [H1 H2]
  · iframe
  ihave %h := own_valid $$ H
  ipureintro
  have := (frag_valid.1 h).1
  simp only [Qp.val_add, Qp.val_one] at this
  have := q.2; grind

/-- A writer begins: the authority and one fragment raised by one. -/
theorem wr_raise (γ : GName) (n k : Nat) (q : Qp) :
    ⊢ own (GF := GF) γ (●F n : WrA) -∗ own γ (◯F{q} k : WrA) ==∗
      own γ (●F (n + 1) : WrA) ∗ own γ (◯F{q} (k + 1) : WrA) := by
  iintro H1 H2
  ihave H := (own_op γ (●F n : WrA) (◯F{q} k : WrA)).2 $$ [H1 H2]
  · iframe
  ihave >H : |==> own (GF := GF) γ (ORA.op (●F (n + 1) : WrA) (◯F{q} (k + 1) : WrA)) $$ [H]
  · iapply own_update γ _ _
      (update (CommMonoidLike.leftCancelAdd_local_update (by show n + (k + 1) = n + 1 + k; omega))) $$ H
  ihave ⟨H1, H2⟩ := (own_op γ _ _).1 $$ H
  imodintro; iframe

/-- `DB.Sync`: the whole right reset to `0`. -/
theorem wr_reset (γ : GName) (n k : Nat) :
    ⊢ own (GF := GF) γ (●F n : WrA) -∗ own γ (◯F{1} k : WrA) ==∗
      own γ (●F 0 : WrA) ∗ own γ (◯F{1} 0 : WrA) := by
  iintro H1 H2
  ihave H := (own_op γ (●F n : WrA) (◯F{1} k : WrA)).2 $$ [H1 H2]
  · iframe
  ihave >H : |==> own (GF := GF) γ (ORA.op (●F 0 : WrA) (◯F{1} 0 : WrA)) $$ [H]
  · iapply own_update γ _ _ (update_full trivial) $$ H
  ihave ⟨H1, H2⟩ := (own_op γ _ _).1 $$ H
  imodintro; iframe

/-- A new writer right: the authority and the whole fragment at `n`. -/
theorem wr_alloc (n : Nat) :
    ⊢ |==> ∃ γ, own (GF := GF) γ (●F n : WrA) ∗ own γ (◯F{1} n : WrA) := by
  imod own_alloc (GF := GF) (ORA.op (●F n : WrA) (◯F{1} n : WrA)) (valid trivial) with ⟨%γ, H⟩
  ihave ⟨H1, H2⟩ := (own_op γ _ _).1 $$ H
  imodintro; iexists γ; iframe

end wr

end bbolt
end EtcdGrove
end Perennial
