/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M0; branch `robust-scaffold/2026-12-09`, not for landing).** The member invariant of the
coupling revision (`/shared/tmp/zeldovich-proving-3/etcd-robust-coupling.md` §4.1), with the **pending birth** made
explicit (risk (a), adopted 2026-12-09): from the first `Save`'s write on, a crash may leave the member born, so the
not-born arm at `pending` already holds what the born state needs of the data side (`bornCerts`).

Generic over the components' exports (`CompExports`): the WAL's `walFresh` halves and persistent `walSaved`, the data
directory's `dataFresh` halves and persistent `dataBorn`, the data-side certificates a born member needs
(`bornCerts`: the backend's index floor and image certificates the first `Save`'s records name), and the protocol
state a not-born member keeps (`unborn`: raft's `RaftState.init` and its crash token). The components realize the
record (n4b's `WalStore`, n2os's `DataRep`); nothing here is file-level.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.Facade

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Perennial.EtcdGrove.Robust

section inv
attribute [local instance] GooseGlobalGS.gooseInvGS
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **What the components export to the member** (coupling revision §§3.1-3.2), over their ghost names. -/
structure CompExports (GF : BundledGFunctors) where
  walFresh : GName → Qp → WalFresh → IProp GF
  walSaved : GName → WalMeta → IProp GF
  dataFresh : GName → Qp → DbFresh → IProp GF
  dataBorn : GName → IProp GF
  /-- What a born member needs of the data side, required from the first `Save`'s write on. -/
  bornCerts : GName → GName → IProp GF
  /-- The protocol state of a member not born (raft's initial durable state, its crash token). -/
  unborn : IProp GF

/-- The member invariant's namespace. -/
abbrev memberN : Namespace := nroot .@ "etcdMemberPhase"

/-- The not-born arm's extra resource: at a pending birth, the born state's data-side certificates. -/
def pendingCerts (X : CompExports GF) (γw γd : GName) : WalFresh → IProp GF
  | .pending _ => X.bornCerts γw γd
  | _ => iprop(emp)

/-- **The member invariant** (§4.1, with the pending birth): not born (the two lifecycle halves at a `phaseOk`
phase, the pending birth's certificates, the protocol state of a fresh member), or born (persistent facts only:
nothing opens the invariant again), or crashed (its token). -/
def memberInvR (X : CompExports GF) (C : CoupleCtx) (γw γd γt : GName) : IProp GF :=
  inv memberN iprop(
    (∃ (k : WalFresh) (b : DbFresh), X.walFresh γw (1 : Qp).half k ∗ X.dataFresh γd (1 : Qp).half b ∗ ⌜phaseOk C k b⌝ ∗
        pendingCerts X γw γd k ∗ X.unborn) ∨
    (∃ md, X.walSaved γw md ∗ X.dataBorn γd) ∨
    (crashed ∗ token (GF := GF) γt))

end inv

end Robust
end etcd_dist
end EtcdGrove
end Perennial
