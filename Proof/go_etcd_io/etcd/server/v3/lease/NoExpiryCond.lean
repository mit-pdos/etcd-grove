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

end defs

section idefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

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
`findExpiredLeases`): under the run bound and the cap, and with `leasesNoExpiry` false, every lease's state
`leaseMetaAt` (kept) gives `remRunTie` at the bit on, for the share `Lease.expired` lends.
(#90 lease-timing, D1a G1) OPEN: addSec keeps mono under TTL ≤ cap and the wall clock ≤ 2125 (ReadingCond;
packet §4, fix12); G2, the cap tie at the lessor (`lessorTtlPin`). P3a2 proves it from the lessor's invariant
(`xhistLb_ext`, `xTie`); until then only `cap = false` supplies it (`runTieSrc_false`). -/
def lease.runTieSrc (γl : GName) (q : Qp) (start : Nat) (cap : Bool) : IProp GF :=
  iprop(□ (⌜ClockStepSat (etcdLeaseRS start) ∧ cap = true⌝ -∗ ⌜¬ leasesNoExpiry⌝ -∗
    ∀ (id : w64) (l : Loc) (e : _root_.Perennial.time.Time) (oa : Option Clock.ClockAnchor),
      leaseMetaAt γl id l q e oa -∗
        leaseMetaAt γl id l q e oa ∗ remRunTie cap true (some (DFrac.own q.half, e))))

theorem lease.runTieSrc_false (γl : GName) (q : Qp) (start : Nat) :
    ⊢ lease.runTieSrc (GF := GF) γl q start false := by
  unfold lease.runTieSrc
  imodintro
  iintro %h
  exact absurd h.2 (by decide)

end idefs

end EtcdGrove
end Perennial
