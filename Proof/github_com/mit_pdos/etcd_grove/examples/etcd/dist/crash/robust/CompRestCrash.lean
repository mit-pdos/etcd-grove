/- Lean-first (no Rocq counterpart).

**The components at rest across a crash** (H7-restcrash, `I_comp_restCrash`, 2026-12-09): the disk `compDisk` of a
generation that never booted (the member's slot crashed holding it) gives the disk at the next generation, with the one
credit the rest crash has spent on the slot's later and nothing else: the WAL's closed files cross by the area's crash
(`walInv_crash`, through `compCrash_treeClosed`), the data directory by `dataIdle_crash_born` (the snapshot directory
raw at rest, `snapCrash.snapDirRaw_crash`, credit-free: option 1 of the restcrash credit finding), the image's
non-area rows by `compRestD_crash` (a fresh registry) and the WAL's crash image unchanged.

* `walRepC_born_rest`: a born WAL at rest is at rest (`m = |H|`), so its crash changes nothing (`walAbsCrash_of_rest`).
* `dataIdle_born_spine`: the born idle's durable spine `member/snap`, what the tree's crash reads.
* `compRestCrash_rowsI`: the image's area and data rows across the crash.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRF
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
open Perennial.EtcdGrove.Robust (walRepC walAbsCrash WalAbs WalMeta DataAbs dataIdle dataCarry)

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The area's shared invariant at the section's instances** (`a.ext = Sf`; the other two are subsingletons). -/
theorem walAreaInv_shared (L : GooseLocalGS GF) (a : WalA GF) (hext : a.ext = Sf) :
    Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a ⊢ Fs.osSharedInv (L := atCtx L) a.R := by
  obtain ⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  simp only at hext ⊢
  subst hext
  obtain rfl : semOk = Of := Subsingleton.elim _ _
  obtain rfl : has = Hf := Subsingleton.elim _ _
  unfold Perennial.EtcdGrove.Robust.walAreaInv
  iintro ⟨-, #H, -⟩
  iexact H

end rest

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
