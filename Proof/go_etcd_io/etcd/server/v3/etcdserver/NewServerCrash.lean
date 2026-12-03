/-
`NewServer(cfg)` on a data directory a crash left: `NewServer.wp_proofC`, the proof of
`NewServer.specC` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerCrash.lean`; etcd-dist D6, T4,
2026-11-24, `notes/etcd-dist-d6.md` §4). **WIP: one labeled `sorry`, not linked.**

Over `NewServer.specRAt` (`NewServerRAt.lean`: the graceful restart's proof `NewServer.wp_proofRG`,
`bootstrap`'s contract at the image), taken as a callee. Two cases on the image (`srvCrashImageAt_disk`):

* the image is a graceful one (`σ.b ≤ i ≤ σ.commit`, `bootLen ≤ i`, the stored `confState` the index's):
  proved until bootstrap restart S5 (2026-12-03), **now WIP**: the crash contract's files are `srvFilesRTA`
  with the WAL area's share, which the graceful image does not carry (see the proof). The crash image is then turned into the graceful one (the vacancy armed,
  `wal.stopImage`), and the crash contract at it, with the WAL's read facts the image carries, is the
  restart contract's instance (`bootstrapAtR_of_crash`).
* otherwise: **`sorry` (WIP)**. Since T10's restatement of `srvCrashImageAt` (2026-11-25) this case
  holds, beside the one below, the received-snapshot window (`i < σ.b`, `snapRowB2`: `bootstrap`'s
  `.snap.db` recovery, the contract's second case), a backend index inside the bootstrap batch
  (`i < bootLen`). (A stored `confState` one conf change ahead, `confRowW`'s second case, is no longer
  here: T10s3b B8, `srvCrashImageAt_disk` shows it is the index's, raft's `confAt_committed`.) The case
  `σ.commit < i` (the backend ahead of the WAL's commit, which a power loss can leave): Not an instance of the graceful proof: raft restarts at the WAL's commit, below the
  backend's log `A` (`|A| = i`), and the graceful restart's construction needs `|A| ≤ σ.commit`
  throughout: `NodeStartSpecR`'s premise and `rnBootPre`'s (`bootstrappedRaft.newRaftNode.spec` at
  `.restart`), `replaySeed_facts` (the replayed terms read from the WAL's entries up to `|A|`, which
  may be past the WAL's last index), and `isRaftNode`'s restart data `rnRestartOk`
  (`snap0 ≤ |a0| ≤ commit0`), whose `|a0| ≤ commit0` the running server uses in `raftNode.start`
  (`rnRestartOk_a0_le`: the stop's image, `rnStopImage`) and in the apply thread's snapshot window
  (`rnRestartOk_winAbove`: a `Ready`'s snapshot above the backend's log). The last is false after a
  crash: a leader's snapshot at an index in `(σ.last, i]` is restorable by raft (its entry not in the
  restarted log) and the apply thread installs it (`applySnapshot` checks only `> appliedi`), so the
  backend goes back to that index. `notes/etcd-dist-d6.md` §4 (T4) has the plan.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewServer(cfg)` on a crash image** (`NewServer.specC`), over the restart at one image
(`NewServer.specRAt`). WIP, **unlinked** (no `Link` passes it, so no exported result reaches it:
checked with `tcb-report --collection` on every collection at row 3's landing, 2026-11-29). Proved until S5
(2026-12-03): the graceful-image case (`bootstrapAtR_of_crash`, gone with the crash contract's restated files).
`sorry`: that case, the received-snapshot window (`i < σ.b`), a
backend index inside the bootstrap batch (`i < bootLen`) and the backend ahead of the WAL's commit
(`σ.commit < i`) (see the file header). Retired by T10 / etcd-dist D6 (`notes/etcd-dist-d6.md` §4, T4),
scheduled after row 3. -/
theorem NewServer.wp_proofC (hRAt : NewServer.specRAt (GF := GF) (hG := hG)) :
    NewServer.specC (GF := GF) (hG := hG) := by
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hkcmp Hcbl
    Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hlbc Hbco Hfnc
    Hdwd Hbwb HM0 HD0
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ Hpre HΦ
  iNamed Hpre
  imod srvCrashImageAt_disk γ ρo id cfg.DataDir' S σ i A D mb M ⊤ (by simp) (by simp) $$ [Himg] with
    (⟨Himg, %Hw, HcT⟩ | ⟨Himg, %hng⟩)
  · isplitr
    · rw [← HρRaft]; iexact Hsrl
    iexact Himg
  · -- WIP (bootstrap restart S5, 2026-12-03): proved until S5 through `bootstrapAtR_of_crash`, gone since the
    -- crash contract takes the files as `srvFilesRTA` at a named area with the area's share (G1/G2), which the
    -- graceful image `srvDiskImageAt` (`srvFilesCH`) does not carry: the crash image must carry them (etcd-grove-03's
    -- rows), then this case goes through the crash contract directly. `notes/bootstrap-restart-s5.md`, Packet.
    sorry
  · -- WIP (etcd-dist D6 T4): the image not a graceful one; see the file header.
    sorry

end proof

end EtcdGrove
end Perennial
