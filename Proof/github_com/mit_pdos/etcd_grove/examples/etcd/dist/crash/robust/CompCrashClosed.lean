/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3; H7-crashY, branch `robust-scaffold-crashy/2026-12-09`, not for landing).** The crash of a
member whose run's keep slot is in arm (ii) with the WAL store **closed** (`walHdlP`: no `srvWalKeep`), route (α) of the
assembly plan (`logs/h7/crashbody/assembly-plan.md`, item (Y)): the WAL store's closed arm (`walClosedK`, holding the
area's crash token) and the area's persistent invariants (`walAreaInv`, beside the store) crash the WAL area themselves.

* `walAreaInv_of_ok`: the new generation's `walAreaOk` (what `walBootCrash` gives) holds the area's `walAreaInv`.
* `compCrash_treeClosed`: `compCrash_tree` for the closed store. In place of `srvWalKeep h`, its pieces: `walAreaInv a`
  (the WAL invariant, the roots' shared invariant) and the closed arm's crash token. The WAL area is crashed as in
  `memberWal_crashBoot` (`walInv_crash`, `crashRest_treeS'`, `walBootCrash`), and the closed arm's files crash to
  `walRepC` at the NEW generation `L'` (`walClosed_crash_core` at `⟨G, atCtx L'⟩`, given the WAL directory's call
  permission's half there). Out: the new disk's WAL conjuncts (`walRepC {a with W := W'} w'` at a `walAbsCrash`
  successor, `walCrashTok W'`, `walAreaInv {a with W := W'}`, `W'.roots = a.R`), the other half of the WAL directory's
  call permission, and the data side exactly as `compCrash_tree` gives it.
* `compCrash_dataClosed`: `compCrash_treeClosed` composed with `dataBody_crash` at three credits (as `compCrash_data`).

(Why not `walRepR_closed_crashA`: its wand takes the call permission and gives `walRepC` at the OLD generation's
`hG`, the one its `crashed` pins; the new disk needs both at `L'`. Its `walInv_crash` step is redone here, and its core
`walClosed_crash_core`, which takes no `crashed`, is used at `L'`; the closed arm's WAL ghost pieces name only `a.W`.)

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

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepC walAbsCrash WalAbs DataAbs DataPh dataBodyAt dataH)

section closed
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The area's invariants out of `walAreaOk`** (the new disk's `walAreaInv a'`, from what `walBootCrash` gives at the
new generation): `walAreaOk` holds the WAL invariant and the roots' shared invariant; (Q3) the area root's durability
at the new names is the old copy carried across the crash (`dirDurable_crash_keep`). -/
theorem walAreaInv_of_ok (L : GooseLocalGS GF) (a : WalA GF) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walAreaOk (L := atCtx L) (W := a.W) walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable (W := a.W) a.r ⊢
      Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold WalFs.walAreaOk Perennial.EtcdGrove.Robust.walAreaInv
  iintro ⟨⟨#Hi, -, #Hs, -⟩, #Hd⟩
  iframe Hi Hs Hd

end closed

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
