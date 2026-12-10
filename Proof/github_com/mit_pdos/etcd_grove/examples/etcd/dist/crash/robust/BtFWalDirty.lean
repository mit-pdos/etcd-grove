/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92; H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore").** `walDiscDirtyF.law` (H7-discard2's
hypothesis of `walDiscardF'_holds`, `BtFWalOps.lean`) proved from the WAL store's window state for a torn unnamed WAL
(`WalFreshDiscardDirty.lean`): `Discard`'s first update moves the store to the window (the checked pin at the tag
`(i+1, (2, 1))`, `walDiscAU1D`), carrying the frame `Fd` and the payload's update; the second fires the payload's update
and checks the store at `.none`, `i + 2` (`walDiscAU2D`).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshDiscardDirty

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section dirty
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **`walDiscDirtyF.law` holds** (H7-tornstore): `Q₁` is code's witness at the window's pin with the frame and the
payload's update (`walDiscAU1D`); `AU₂` from it is `walDiscAU2D`. -/
theorem walDiscDirtyF_holds : walDiscDirtyF.law (GF := GF) := by
  intro a X _ γw γk γhw γhw2 γnm γds γtw Fd w i t ic h1 hw
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have hw' : w = .none ∨ ∃ md, w = .made md [] 0 := by
    rcases hw with h | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  iintro ⟨#Hs, -⟩ #Hrm Hc HFd Hu
  iexists (fun _ : WalDur =>
    iprop(walRWF γw γk γhw γhw2 w (some (i + 1, true, (W64 2, W64 1))) ∗ (Fd ∗ btfDiscUpd X Fd)))
  isplitl [Hc HFd Hu]
  · ihave HR : iprop(Fd ∗ btfDiscUpd X Fd) $$ [HFd Hu]
    · isplitl [HFd]
      · iexact HFd
      · iexact Hu
    iapply walDiscAU1D a X γw γk γhw γhw2 γnm γds γtw w i t ic h1 hw iprop(Fd ∗ btfDiscUpd X Fd) $$ Hs Hrm Hc HR
  · iintro %d ⟨Hr, HFd, Hu⟩ Hnc
    iapply walDiscAU2D a X γw γk γhw γhw2 γnm γds γtw w hw' i Fd $$ Hs Hr Hnc HFd Hu

end dirty

end Robust
end etcd_dist
end EtcdGrove
end Perennial
