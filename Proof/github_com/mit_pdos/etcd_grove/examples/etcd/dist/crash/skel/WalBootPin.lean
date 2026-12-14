/- Lean-first (no Rocq counterpart).

**The boot pin of the at-rest WAL** (I-W; G5 shape (B), ledger 3c2c6399c1c, step 2; E #92 7648765170/7648772446).
`dataOpen` finds the WAL at rest, at `w` (`NodeInv`'s slice `WDOk` holds of it), and its realization allocates under the generation's name `γf` a persistent
one-shot pin `walBootPin γf w` of it. `walOpen`'s realization (the keep) reads it back at its own at-rest `w`
(`walBootPin_agree`) and allocates its commit bound at `w`'s durable commit, so `WLb`'s boot disjunct
(`∃ w0, walBootPin γf w0 ∗ ⌜walDurCommitGe (αw w0) j ∧ (0 < j → walSyncedPos (αw w0))⌝`, raftcrash's instance) is
checked against the keep's bound at a crash. The facade's `ImgR.WB` is instantiated by it.

`γf` carries the pin's own name: `γf = gnEnc (gnPair γb c) k` for the pin's `γb` (the born data store's names `DataGB`
are coded with `γB` first, `m1/DataBorn.lean`), so two pins at one `γf` are one ghost variable and agree.

Also home of `gnEnc` (moved from `m1/DataUBase.lean`, unchanged), the encoding of a generation's names into one
`GName`, so that this module, which raftcrash's `real/` keep imports, does not import the M1 realization.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Perennial.Ghost.DGhostVar
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalAbsCountable

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove.Robust

/-! ## Names coded into one `GName` -/

/-- `2^k * (2c + 1)`: every positive number in exactly one way. -/
def gnEnc (c k : Nat) : Nat := 2 ^ k * (2 * c + 1)

theorem gnEnc_inj : ∀ (k k' c c' : Nat), gnEnc c k = gnEnc c' k' → k = k' ∧ c = c'
  | 0, 0, c, c', h => by simp [gnEnc] at h; omega
  | 0, k' + 1, c, c', h => by
      exfalso
      have e : 2 ^ (k' + 1) * (2 * c' + 1) = 2 * (2 ^ k' * (2 * c' + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
      simp only [gnEnc, Nat.pow_zero, Nat.one_mul] at h
      rw [e] at h
      omega
  | k + 1, 0, c, c', h => by
      exfalso
      have e : 2 ^ (k + 1) * (2 * c + 1) = 2 * (2 ^ k * (2 * c + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      simp only [gnEnc, Nat.pow_zero, Nat.one_mul] at h
      rw [e] at h
      omega
  | k + 1, k' + 1, c, c', h => by
      have e1 : 2 ^ (k + 1) * (2 * c + 1) = 2 * (2 ^ k * (2 * c + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      have e2 : 2 ^ (k' + 1) * (2 * c' + 1) = 2 * (2 ^ k' * (2 * c' + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
      simp only [gnEnc] at h
      rw [e1, e2] at h
      have h' : gnEnc c k = gnEnc c' k' := by simp only [gnEnc]; omega
      obtain ⟨h1, h2⟩ := gnEnc_inj k k' c c' h'
      exact ⟨by omega, h2⟩

theorem gnEnc_ge (c k : Nat) : k < gnEnc c k := by
  have h1 : k < 2 ^ k := Nat.lt_pow_self (by decide)
  have h2 : 2 ^ k ≤ 2 ^ k * (2 * c + 1) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [gnEnc]; omega

/-- A pair of naturals as one (injective; the names' code of a born data store, `γB` first). -/
def gnPair (a b : Nat) : Nat := (Pos.Countable.encode (a, b)).toNat

theorem gnPair_inj {a b a' b' : Nat} (h : gnPair a b = gnPair a' b') : a = a' ∧ b = b' := by
  have h' := Pos.encode_inj (Pos.Pos_toNat_inj h)
  simp only [Prod.mk.injEq] at h'
  exact h'

/-- (I-S; ledger 87151a29347) **`γrc` is the recorded-receipt map's name the code `γf` carries**: the second slot of
`γf`'s code (`DataGB.code = gnPair γB (gnPair γrc …)`), so the WAL's snapshot hook (`srvSnapSd`), given `γf` only,
names the data store's receipts. -/
def rcAtF (γf γrc : GName) : Prop := ∃ b c k, γf = gnEnc (gnPair b (gnPair γrc c)) k

/-- Two receipt names at one `γf` agree. -/
theorem rcAtF_agree {γf a a' : GName} (h : rcAtF γf a) (h' : rcAtF γf a') : a = a' := by
  obtain ⟨b, c, k, rfl⟩ := h
  obtain ⟨b', c', k', h'⟩ := h'
  exact (gnPair_inj (gnPair_inj (gnEnc_inj _ _ _ _ h').2).2).1

/-! ## The pin -/

section pin
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- **The boot pin** (I-W): `γf` names the ghost variable `γb`, which holds the at-rest WAL `w` `dataOpen` found,
discarded (persistent, never changed). -/
def walBootPin (γf : GName) (w : WalAbs) : IProp GF :=
  iprop(∃ γb : GName, ⌜∃ c k, γf = gnEnc (gnPair γb c) k⌝ ∗ dghostVar γb DFrac.discard w)

instance walBootPin_persistent (γf : GName) (w : WalAbs) : Persistent (walBootPin (GF := GF) γf w) := by
  unfold walBootPin; infer_instance

instance walBootPin_timeless (γf : GName) (w : WalAbs) : Timeless (walBootPin (GF := GF) γf w) := by
  unfold walBootPin; infer_instance

/-- **Two pins at one `γf` agree** (`walOpen` reads the WAL `dataOpen` pinned). -/
theorem walBootPin_agree (γf : GName) (w1 w2 : WalAbs) :
    ⊢ walBootPin (GF := GF) γf w1 -∗ walBootPin γf w2 -∗ ⌜w1 = w2⌝ := by
  iintro H1 H2
  iunfold walBootPin at H1 H2
  icases H1 with ⟨%γb1, %h1, H1⟩
  icases H2 with ⟨%γb2, %h2, H2⟩
  obtain ⟨c1, k1, rfl⟩ := h1
  obtain ⟨c2, k2, h⟩ := h2
  obtain ⟨rfl, -⟩ := gnPair_inj (gnEnc_inj _ _ _ _ h).2
  iapply dghostVar_agree γb1 w1 _ w2 _ $$ H1 H2

/-- **Allocating the pin**: a fresh ghost variable `γb` holding `w`, discarded; any `γf` that carries `γb` then pins
`w` (`walBootPin_of`). -/
theorem walBootPin_alloc (w : WalAbs) : ⊢ |==> ∃ γb : GName, dghostVar (GF := GF) γb DFrac.discard w := by
  imod dghostVar_alloc (GF := GF) w with ⟨%γb, H⟩
  imod dghostVar_persist γb 1 w $$ H with H
  imodintro
  iexists γb
  iexact H

theorem walBootPin_of {γf γb : GName} (w : WalAbs) (h : ∃ c k, γf = gnEnc (gnPair γb c) k) :
    ⊢ dghostVar (GF := GF) γb DFrac.discard w -∗ walBootPin γf w := by
  iintro H
  iunfold walBootPin
  iexists γb
  iframe H
  ipureintro; exact h

end pin

end Skel
end etcd_dist
end EtcdGrove
end Perennial
