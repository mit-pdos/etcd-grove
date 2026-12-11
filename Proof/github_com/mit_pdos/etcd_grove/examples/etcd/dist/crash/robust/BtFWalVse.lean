/- Lean-first (no Rocq counterpart).

**`ValidSnapshotEntries` on the WAL side after `Unsaved`'s `(false, nil)`, with `tornLawF.law` discharged** (#92 D22
part 3, item 6; hSCF's open-hypothesis list, row F18). `walWh_vse` (`BtFWalOps.lean`) takes `tornLawF.law` as a
hypothesis and reads its pre-crash element from the store: `walTornIds` gives the area's start fact `walPreOk`, which
`walPreOk_lone` (`WalRestart.lean`) reads as `walPreLone` (`walPreH a.dir H0 ∗ ⌜snapLone H0⌝`) at an opened WAL
invariant. `tornLawF_holds` (`WalFreshTornF.lean`) proves the law from `ValidSnapshotEntries`' spec, so the triple
holds over that callee spec alone. Its client is the data side's backend step on the torn `haveWAL` path
(`btfTornOpen.law`, F15's `hHB`), whose `recoverSnapshot` calls `ValidSnapshotEntries` at the WAL side `walWh`.

Defs tier: the callee spec is a hypothesis.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshTornF

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section vse
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **`walWh_vse` over `ValidSnapshotEntries`' spec** (F18): area D's `snapLone` from the store's `walPreOk`
(`walTornIds`, `walPreOk_lone`, inside `walWh_vse`), the law from `tornLawF_holds`. -/
theorem walWh_vse_holds
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (lg : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walWh cfg a X γw γk γhw γhw2 γnm γds γtw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); walWh cfg a X γw γk γhw γhw2 γnm γds γtw ∗
        (⌜err ≠ GoInterface.nil⌝ ∨
         ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
           ⌜snaps ≠ [] ∧ ∀ s ∈ snaps, s.1 = W64 0⌝) }} :=
  walWh_vse (tornLawF_holds hVSE) cfg a X γw γk γhw γhw2 γnm γds γtw lg

end vse

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
