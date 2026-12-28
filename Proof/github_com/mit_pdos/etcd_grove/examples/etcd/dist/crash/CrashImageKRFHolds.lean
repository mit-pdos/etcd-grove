/- Lean-first (no Rocq counterpart).
# B4-R item 5: `srvKeepRF_crash.law` holds (2026-12-05)

The assembly of `srvKeepRF_crash.law` (`CrashImageKRF.lean`) from its steps (`notes/etcd-crash-b4r.md`, item 5): the
WAL row's crash (`srvWalRowT_crash`: the kept files `walFilesK` back at the new generation's first incarnation, at
the history `Hs` or its restart form, read-equivalent), the tree's split with the WAL area kept (`treeSplitKW`), the
backend row's next image (`bkRowK_next`: the settled and the opened phase), the snapshot directory
(`snapDir_crash_law_holds`), raft's vacancy (`nodeCrash`), the restart's facts at a fresh registry (`restartFactsK`),
the image rows (`imageRowsK`) and the snapshot row (`snapRowB2_ofK`).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.go_etcd_io.etcd.server.v3.storage.WalCrashRead
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK
open Iris Iris.BI Fs backend bkImage memberCrash go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The WAL row across a crash -/

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The crash image's WAL contents are a read's (kept). -/
theorem crashImageR_facts (cl : Cluster) (S : RaftState) (σ : StorContents) :
    wal.crashImageR (GF := GF) cl S σ ⊢ wal.crashImageR cl S σ ∗ ⌜walReadFacts σ⌝ := by
  unfold wal.crashImageR
  iintro ⟨%h, H1, H2⟩
  iframe H1 H2
  ipureintro; exact ⟨h, h.2⟩

end rows

end crashK
end EtcdGrove
end Perennial
