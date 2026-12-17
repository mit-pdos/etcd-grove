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

/-- The writer count's part of a share `q`, synced (`s`) or not. -/
def boltWrK (B : BNs) (q : Qp) (s : Bool) : IProp GF :=
  iprop(∃ k : Nat, own B.wr (◯F{q} k : WrA) ∗ ⌜s = true → k = 0⌝)

/-- The failed remaps' part of a share `q` (2026-12-17, defrag plan step 2: the mapping flag `m`): `m`
says no remap failed since the right was last whole with an intact mapping (`l = 0`); meaningful at
`q = 1` (the slot ties its count at `0` to an intact mapping). -/
def boltWmK (B : BNs) (q : Qp) (m : Bool) : IProp GF :=
  iprop(∃ l : Nat, own B.wm (◯F{q} l : WrA) ∗ ⌜m = true → l = 0⌝)

/-- **A share `q` of the writer right, synced (`s`) or not, mapping-intact (`m`) or not**
(`boltWrM`'s body; `boltWr` is `m = false`). -/
def boltWrDef (B : BNs) (q : Qp) (s : Bool) (m : Bool := false) : IProp GF :=
  iprop(boltWrK B q s ∗ boltWmK B q m)

instance boltWrK_timeless (B : BNs) (q : Qp) (s : Bool) : Timeless (boltWrK (GF := GF) B q s) := by
  unfold boltWrK; infer_instance

instance boltWmK_timeless (B : BNs) (q : Qp) (m : Bool) : Timeless (boltWmK (GF := GF) B q m) := by
  unfold boltWmK; infer_instance

instance boltWrDef_timeless (B : BNs) (q : Qp) (s m : Bool) : Timeless (boltWrDef (GF := GF) B q s m) := by
  unfold boltWrDef; infer_instance

theorem wr_nat_op (a b : Nat) : ORA.op a b = a + b := rfl

theorem wrFrag_op (γ : GName) (q1 q2 : Qp) (k1 k2 : Nat) :
    own (GF := GF) γ (◯F{q1 + q2} (k1 + k2) : WrA) ⊣⊢
      own γ (◯F{q1} k1 : WrA) ∗ own γ (◯F{q2} k2 : WrA) := by
  rw [← wr_nat_op, frag_op]; exact own_op γ _ _

/-- A fragment's part, split (the count with the first share, `0` with the second). -/
theorem frag_split (γ : GName) (q1 q2 : Qp) (b : Bool) :
    (∃ k : Nat, own (GF := GF) γ (◯F{q1 + q2} k : WrA) ∗ ⌜b = true → k = 0⌝) ⊢
      (∃ k : Nat, own γ (◯F{q1} k : WrA) ∗ ⌜b = true → k = 0⌝) ∗
      (∃ k : Nat, own γ (◯F{q2} k : WrA) ∗ ⌜b = true → k = 0⌝) := by
  iintro ⟨%k, H, %hk⟩
  rw [show k = k + 0 from rfl] at *
  ihave ⟨H1, H2⟩ := (wrFrag_op γ q1 q2 k 0).1 $$ H
  isplitl [H1]
  · iexists k; iframe; ipureintro; exact hk
  · iexists 0; iframe; ipureintro; intro; rfl

/-- Two fragments' parts, combined (the flags' conjunction). -/
theorem frag_combine (γ : GName) (q1 q2 : Qp) (b1 b2 : Bool) :
    (∃ k : Nat, own (GF := GF) γ (◯F{q1} k : WrA) ∗ ⌜b1 = true → k = 0⌝) ∗
      (∃ k : Nat, own γ (◯F{q2} k : WrA) ∗ ⌜b2 = true → k = 0⌝) ⊢
      (∃ k : Nat, own γ (◯F{q1 + q2} k : WrA) ∗ ⌜(b1 && b2) = true → k = 0⌝) := by
  iintro ⟨⟨%k1, H1, %h1⟩, ⟨%k2, H2, %h2⟩⟩
  ihave H := (wrFrag_op γ q1 q2 k1 k2).2 $$ [H1 H2]
  · iframe
  iexists k1 + k2; iframe; ipureintro
  intro h; simp only [Bool.and_eq_true] at h; rw [h1 h.1, h2 h.2]

theorem boltWrDef_split (B : BNs) (q1 q2 : Qp) (s m : Bool) :
    boltWrDef (GF := GF) B (q1 + q2) s m ⊢ boltWrDef B q1 s m ∗ boltWrDef B q2 s m := by
  unfold boltWrDef boltWrK boltWmK
  iintro ⟨Hk, Hl⟩
  icases frag_split B.wr q1 q2 s $$ Hk with ⟨Hk1, Hk2⟩
  icases frag_split B.wm q1 q2 m $$ Hl with ⟨Hl1, Hl2⟩
  iframe

theorem boltWrDef_combine (B : BNs) (q1 q2 : Qp) (s1 s2 m1 m2 : Bool) :
    boltWrDef (GF := GF) B q1 s1 m1 ∗ boltWrDef B q2 s2 m2 ⊢ boltWrDef B (q1 + q2) (s1 && s2) (m1 && m2) := by
  unfold boltWrDef boltWrK boltWmK
  iintro ⟨⟨Hk1, Hl1⟩, ⟨Hk2, Hl2⟩⟩
  isplitl [Hk1 Hk2]
  · iapply frag_combine B.wr q1 q2 s1 s2; iframe
  · iapply frag_combine B.wm q1 q2 m1 m2; iframe

theorem boltWrDef_unsync (B : BNs) (q : Qp) (s m : Bool) :
    boltWrDef (GF := GF) B q s m ⊢ boltWrDef B q false m := by
  unfold boltWrDef boltWrK
  iintro ⟨⟨%k, H, -⟩, Hl⟩
  iframe Hl; iexists k; iframe; ipureintro; intro h; cases h

/-- The mapping flag forgotten. -/
theorem boltWrDef_unmap (B : BNs) (q : Qp) (s m : Bool) :
    boltWrDef (GF := GF) B q s m ⊢ boltWrDef B q s false := by
  unfold boltWrDef boltWmK
  iintro ⟨Hk, ⟨%l, H, -⟩⟩
  iframe Hk; iexists l; iframe; ipureintro; intro h; cases h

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
