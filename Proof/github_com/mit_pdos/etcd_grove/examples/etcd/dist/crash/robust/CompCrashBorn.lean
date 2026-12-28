/- Lean-first (no Rocq counterpart).

**`I_comp_crash`'s pieces, born and small** (H7-restcrash, 2026-12-09; plan
`logs/h7/restcrash/comp-crash-plan.md`, steps 1-2):

* `dataBorn_fresh`, `walClosedK_unborn`: the refutations the case split of `I_comp_crash` uses (the data body's phase
  against the member's lifecycle; the WAL store's closed arm at a not-born state).
* `compCrash_walLentCode`: a lent WAL's crash whose history comes back from the code (slot arm (ii)'s `walHistH` and
  synced mark, with `walOkFrom`), not from raft's durability invariant.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberWalBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepR walRep walRepC WalAbs DataAbs DataPh WalFresh DbFresh WalMeta walSaved
  dataFresh dataBorn)

section small
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `walRestartHist` of the empty history. -/
theorem walRestartHist_nil : walRestartHist ([] : WalHist) = [] := by
  simp [walRestartHist, walNeedsDrop, walNeedsDropFrom]

end small

end Robust
end etcd_dist
end EtcdGrove
end Perennial
