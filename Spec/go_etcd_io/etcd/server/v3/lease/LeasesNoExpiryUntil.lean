/-
The deployment premise `leasesNoExpiry` at the one place the code observes it: `time.Until` of a
lease's expiry (`(*Lease).Remaining`, `server/lease/lease.go:117-124`). Lean-first. The trust
boundary that replaced `Lease.expired`'s axiom (S5 stage A, 2026-12-06,
`notes/lease-timing-s5.md` §11): that axiom's timing content is now proved over the clock specs
(`time.Until.atomicSpec`), and what is left of it is this, which says nothing of the clock.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- **Under `leasesNoExpiry`, `time.Until` of a lease's set expiry is positive**: `leasesNoExpiry`
says that no lease of a lessor the program creates expires while the program runs, i.e. that its
`Remaining()` is positive whenever it is called; `Remaining` computes it as `time.Until(l.expiry)`
for a non-zero `l.expiry` (`MaxInt64` for the zero one). The share of `l.expiry` (a field of a
`Lease`, which only the lessor makes) is what ties the `Time` to a lease. -/
abbrev lease.leasesNoExpiryUntil.spec : Prop :=
  leasesNoExpiry → ∀ (l : Loc) (dq : DFrac) (e : _root_.Perennial.time.Time),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ lsF go!"expiry" l ↦{dq} e ∗
      ⌜¬ (e.wall' = W64 0 ∧ e.ext' = W64 0)⌝ }}
    (App (Val (@! time.Until)) (Val #e))
  {{ (d : w64), RET #d; lsF go!"expiry" l ↦{dq} e ∗ ⌜0 < sint.Z d⌝ }}

end spec

end EtcdGrove
end Perennial
