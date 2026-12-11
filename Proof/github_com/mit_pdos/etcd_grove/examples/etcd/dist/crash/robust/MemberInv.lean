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
  /-- (F12 T6, F2; #84 7579284874) **The WAL store's named mark minted at this generation's boot** (persistent;
  `walBootF` mints it on a durably named blank WAL), at the store's mark name. -/
  walBootNamed : GName → IProp GF
  /-- (F12 T6, F2) **This generation's `wal.Create` ended** (persistent; the handle's one-shot shot at `Create`'s end,
  after its parent fsync, wal.go:269), at the store's handle name. -/
  walCreated : GName → IProp GF
  /-- (F12 T6, F2) **The generation's backend-removed flag at `s`** (whole at `false`; persistent at `true`, shot at
  `removeBackendDurably`'s commit, bootstrap.go:93). -/
  walRmSt : GName → Bool → IProp GF

/-- The member invariant's namespace. -/
abbrev memberN : Namespace := nroot .@ "etcdMemberPhase"

/-- The not-born arm's extra resource: at a pending birth, the born state's data-side certificates. -/
def pendingCerts (X : CompExports GF) (γw γd : GName) : WalFresh → IProp GF
  | .pending _ => X.bornCerts γw γd
  | _ => iprop(emp)

/-- (F12 T6, F2; #84 7579251487, approved 7579284874) **The unnamed window of an unsaved WAL, tied to the backend**: at
`k = .unsaved`, the boot's durably named WAL not yet removed (the store's mark with the backend-removed flag `s`
unshot: from the removal on, `Discard` and the new `Create` follow, bootstrap.go:93-96), or this generation's `Create`
ended (its parent fsync done, wal.go:269), or the backend at a phase `.none` admits (`Create`'s rename done, its
parent fsync not; `NewServer` commits the backend only after `Create` returns, bootstrap.go). Its use:
`compCrash_unbornF`'s `.none` outcome at an unsaved WAL. -/
def phaseTie (X : CompExports GF) (C : CoupleCtx) (KBn KBs : IProp GF) (γnm γhw : GName) (s : Bool) :
    WalFresh → DbFresh → IProp GF
  | .none, _ => KBn
  | .unsaved _, b => iprop((X.walBootNamed γnm ∗ ⌜s = false⌝ ∗ KBs) ∨ (X.walCreated γhw ∗ KBs) ∨
      (⌜phaseOk C .none b⌝ ∗ KBn))
  -- (#92 P15 (i), E #92 7616155606) the shot side kept from the first `Save` on (no discard follows a `Save`,
  -- bootstrap.go:89-99): the γc mark of a commit at `kbIcLaw` reads the pin's agreement with it
  | .pending _, _ => KBs

/-- **The member invariant** (§4.1, with the pending birth): not born (the two lifecycle halves at a `phaseOk`
phase, (F12 T6) the backend-removed flag and the unsaved WAL's tie, the pending birth's certificates, the protocol
state of a fresh member), or born (the persistent exports and, #92 P15 (i), E #92 7616155606, the shot side `KBs`, which
a restart's re-key and the γc mark read; nothing else opens the invariant again), or crashed (its token).
(F12 T6) `γnm`, `γhw`, `γds`: the generation's WAL store's mark, handle and backend-removed flag names. -/
def memberInvR (X : CompExports GF) (C : CoupleCtx) (KBn KBs : IProp GF) (γw γd γt γnm γhw γds : GName) : IProp GF :=
  inv memberN iprop(
    (∃ (k : WalFresh) (b : DbFresh) (s : Bool), X.walFresh γw (1 : Qp).half k ∗ X.dataFresh γd (1 : Qp).half b ∗
        ⌜phaseOk C k b⌝ ∗ X.walRmSt γds s ∗ phaseTie X C KBn KBs γnm γhw s k b ∗ pendingCerts X γw γd k ∗ X.unborn) ∨
    (∃ md, X.walSaved γw md ∗ X.dataBorn γd ∗ KBs) ∨
    (crashed ∗ token (GF := GF) γt))

end inv

end Robust
end etcd_dist
end EtcdGrove
end Perennial
