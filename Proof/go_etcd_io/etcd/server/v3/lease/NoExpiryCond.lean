/-
The no-expiry condition of the expiry path (#90 lease timing, D1 (a) P3a1, the coordinator's ruling: one shared
path, no duplicated expiry chain). `Remaining`'s no-expiry bit `nx = true` is justified by either
- `leasesNoExpiry` (the single-member examples' deployment premise, their `Hexp`; `Remaining`'s axiom
  `lease.leasesNoExpiryUntil.wp_proof`), or
- the run bound with the TTL cap (`ClockStepSat (etcdLeaseRS start) ∧ cap = true`; `lease.Remaining_pos`, no axiom),
  with the expiry's anchor (`remRunTie`).
Untrusted (a defs module).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__RemainingRun

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- **The no-expiry condition**: the deployment premise `leasesNoExpiry` (left), or the run bound of a boot at
`start` with the cluster's TTL cap set (right). The expiry loop's `findExpiredLeases` passes `nx := decide (cond)`;
a lease it finds expired refutes it. -/
def lease.noExpiryCond (start : Nat) (cap : Bool) : Prop :=
  leasesNoExpiry ∨ (ClockStepSat (etcdLeaseRS start) ∧ cap = true)

theorem lease.noExpiryCond_left {start : Nat} {cap : Bool} (h : leasesNoExpiry) :
    lease.noExpiryCond start cap := Or.inl h

theorem lease.not_leasesNoExpiry_of_not_noExpiryCond {start : Nat} {cap : Bool}
    (h : ¬ lease.noExpiryCond start cap) : ¬ leasesNoExpiry := fun h' => h (Or.inl h')

/-- At `cap = false` the condition is the deployment premise. -/
theorem lease.noExpiryCond_false {start : Nat} :
    lease.noExpiryCond start false ↔ leasesNoExpiry := by
  unfold lease.noExpiryCond; simp

/-- (#90 D1 (a) P3b) **The no-expiry condition with the boot's start existential**: `leasesNoExpiry`, or the run
bound of a boot at some start with the cap set. What the lessor's callers name (no `start`): `revokeExpiredLeases`
case-splits on the run bound and finds expired leases at its start (`noExpiryCond s cap`), or at `0 false`. -/
def lease.noExpiryCondE (cap : Bool) : Prop :=
  leasesNoExpiry ∨ ((∃ s, ClockStepSat (etcdLeaseRS s)) ∧ cap = true)

theorem lease.noExpiryCondE_of {s : Nat} {cap : Bool} (h : lease.noExpiryCond s cap) :
    lease.noExpiryCondE cap := by
  rcases h with h | ⟨hs, hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨s, hs⟩, hc⟩

/-- A lease found expired at the run bound's start `s` refutes the condition: `ClockStepSat (etcdLeaseRS s)` makes
`¬ noExpiryCond s cap` force `cap = false`. -/
theorem lease.not_noExpiryCondE_of_sat {s : Nat} {cap : Bool} (hs : ClockStepSat (etcdLeaseRS s))
    (h : ¬ lease.noExpiryCond s cap) : ¬ lease.noExpiryCondE cap := by
  rintro (h' | ⟨-, hc⟩)
  · exact h (Or.inl h')
  · exact h (Or.inr ⟨hs, hc⟩)

/-- Without the run bound, a lease found expired at `0 false` refutes the condition. -/
theorem lease.not_noExpiryCondE_of_unsat {cap : Bool} (hs : ¬ ∃ s, ClockStepSat (etcdLeaseRS s))
    (h : ¬ lease.noExpiryCond 0 false) : ¬ lease.noExpiryCondE cap := by
  rintro (h' | ⟨hs', -⟩)
  · exact h (Or.inl h')
  · exact hs hs'

theorem lease.not_leasesNoExpiry_of_not_noExpiryCondE {cap : Bool} (h : ¬ lease.noExpiryCondE cap) :
    ¬ leasesNoExpiry := fun h' => h (Or.inl h')

end defs

section idefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **What a `Remaining` call at the bit `nx` needs**, by the disjunct of `noExpiryCond` that holds: nothing past
`leasesNoExpiry` itself (left), or the run bound's anchor `remRunTie` (right, which is `⌜nx = false⌝` when the
bit is off). -/
def lease.remCondTie (cap nx : Bool) (oe : Option (DFrac × _root_.Perennial.time.Time)) : IProp GF :=
  iprop(⌜leasesNoExpiry⌝ ∨ remRunTie cap nx oe)

/-- The tie of a caller whose bit is justified by `leasesNoExpiry` alone (the single-member path, and every
`nx = false` call). -/
theorem lease.remCondTie_simple (cap nx : Bool) (oe : Option (DFrac × _root_.Perennial.time.Time))
    (h : nx = true → leasesNoExpiry) : ⊢ lease.remCondTie (GF := GF) cap nx oe := by
  unfold lease.remCondTie remRunTie
  cases nx
  · iright; ileft; ipureintro; rfl
  · ileft; ipureintro; exact h rfl

/-- **The right disjunct's tie source** for a reader of the lessor's map at share `q` (the expiry loop's
`findExpiredLeases`): under the run bound and the cap, and with `leasesNoExpiry` false, a reader holding `le.mu`'s
time share `lessorTimeMuT γl M dc q` while primary (`dc ≠ nil`) and a lease's record `xexpFrag γl id q (xv e)` (both
given back) gets, after an update and two steps (the TTL record's saved predicate is under the invariant's later; #90 D1 (a) P3a2h), `remRunTie` at the bit on for the share `Lease.expired` lends (the
anchor and TTL of the history's last entry, `xhistLb_ext_ttl`; its `m` by the expiry tie `xTie`, or the record's wall
by `xMonoCap`). (#90 D1 (a) P3a2g) Made by `runTieSrc_of_mu` (`RunTieSrc.lean`) from the lessor's invariant, its TTL
pin with the law at `cap` and `lessorCap γl cap`; at `cap = false` trivially (`runTieSrc_false`). -/
def lease.runTieSrc (γl : GName) (q : Qp) (start : Nat) (cap : Bool) : IProp GF :=
  iprop(□ (⌜ClockStepSat (etcdLeaseRS start) ∧ cap = true⌝ -∗ ⌜¬ leasesNoExpiry⌝ -∗
    ∀ (M : GMap w64 Loc) (dc : GoChan) (id : w64) (e : _root_.Perennial.time.Time),
      ⌜dc ≠ chan.nil⌝ -∗ lessorTimeMuT γl M dc q -∗ xexpFrag γl id q (xv e) -∗
        |={⊤}=> ▷ ▷ (lessorTimeMuT γl M dc q ∗ xexpFrag γl id q (xv e) ∗
          remRunTie cap true (some (DFrac.own q.half, e)))))

instance lease.runTieSrc_persistent (γl : GName) (q : Qp) (start : Nat) (cap : Bool) :
    Persistent (lease.runTieSrc (GF := GF) γl q start cap) := by
  unfold lease.runTieSrc; infer_instance

theorem lease.runTieSrc_false (γl : GName) (q : Qp) (start : Nat) :
    ⊢ lease.runTieSrc (GF := GF) γl q start false := by
  unfold lease.runTieSrc
  imodintro
  iintro %h
  exact absurd h.2 (by decide)

end idefs

end EtcdGrove
end Perennial
