/- Lean-first (no Rocq counterpart).

**The payload's update at `wal.Create`'s rename** (#92 defect D3, proposal P3; etcd-grove-d4 hSC helper, 2026-12-10):
`Create`'s twin of `btfDiscUpd` (`BootFirstComp.lean`), its witness at the keep's real payload
`compWalLife γwf g.γbn g.γpn g.γwt` over the member invariant, and `walCreateUsF`'s variant over it.

Two differences from `wal.Discard`'s twin, both forced by the code:
* **An accessor, not one fancy update.** `Create`'s rename is served through `walCreateX`, an `osAUncX`
  (`wal.createUs`, `BootWalK.lean`), whose commit (`β x o ={∅, M}=∗ Q x o`, `osAUncXPre`) gets no `notCrashed`: the
  token is given out at the opening, with the disk's state. (`Discard`'s second AU, `walDiscAU2`, takes `notCrashed`
  back in its `COMM`; `Create`'s end update does too, but the rename does not.) Without `notCrashed` the member
  invariant's crashed arm (`crashed ∗ token γt`) cannot be refuted, so the member invariant is opened at the
  rename's *opening*, where `notCrashed` is at hand, and closed by the abort (unchanged) or the commit (at
  `.unsaved md`), the same pattern as the store's own invariant in `walStoreF_rename`. The accessor is persistent
  (`□`): `osAUncX`'s coiteration returns the client's resources at an abort, and the opening may run again.
* **No data-side frame.** At `.unsaved md`, `phaseOk` is `True` (`phaseOk_create`), `pendingCerts` is `emp`, and
  `phaseTie` is re-established from the arm itself: from `k = .none`, its third disjunct
  `⌜phaseOk C .none b⌝ ∗ KBn` is exactly the arm's `phaseOk C .none b` and `phaseTie .none b = KBn` (the unnamed
  window: `Create`'s rename done at wal.go:227, its parent's fsync at :269 not, the backend not yet committed;
  `NewServer` commits after `Create` returns); from gap 4's `k = .unsaved md0`, `phaseTie (.unsaved md0) b` does not
  depend on `md0`. `b` is not read, so nothing of the data store is borrowed (`btfDiscUpd`'s `Fd` was needed there
  for `b = .absent`, `phaseOk .none b`'s requirement).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFirstComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The payload's update at `wal.Create`'s rename** (D3/P3, `btfDiscUpd`'s twin; see the file header for why an
accessor): at the mask the rename's store commit runs at (`walAuMask` less the store's `walStoreN`), from the checked
phase `w0` (`.none`, or gap 4's unnamed `.made md0 [] 0`) and `notCrashed` (given back), open to the mask less
`memberN`, and close either unchanged (the rename's abort) or at the renamed blank WAL `.made md [] 0` (its
commit). Persistent. -/
abbrev btfCreUpd (X : WalAbs → IProp GF) : IProp GF :=
  iprop(□ ∀ (w0 : WalAbs) (md : WalMeta), ⌜w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0⌝ -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ X w0 ={WalFs.walAuMask \ ↑walStoreN,
      (WalFs.walAuMask \ ↑walStoreN) \ ↑memberN}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ((|={(WalFs.walAuMask \ ↑walStoreN) \ ↑memberN, WalFs.walAuMask \ ↑walStoreN}=> X w0) ∧
       (|={(WalFs.walAuMask \ ↑walStoreN) \ ↑memberN, WalFs.walAuMask \ ↑walStoreN}=> X (.made md [] 0))))

/-- **The data side's law for `Create`'s update** (`dataDiscardUpdF.law`'s twin): the member's fact gives the update.
Discharged by `dataCreateUpdF_holds` for any data side whose `Pm` is `memberInvX`. -/
abbrev dataCreateUpdF.law (S : BtFData GF) : Prop :=
  ∀ (X : WalAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG) (γnm γhw γds : GName),
    S.Pm X cl dc g γnm γhw γds ⊢ btfCreUpd X

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

local instance : Inhabited WalFresh := ⟨.none⟩
local instance : Inhabited DbFresh := ⟨.absent⟩

instance memberInvR_persistent (X : CompExports GF) (C : CoupleCtx) (KBn KBs : IProp GF) (γw γd γt γnm γhw γds : GName) :
    Persistent (memberInvR X C KBn KBs γw γd γt γnm γhw γds) := by
  unfold memberInvR; infer_instance

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial
