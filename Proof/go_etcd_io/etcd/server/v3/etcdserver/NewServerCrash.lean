/-
`NewServer(cfg)` on a data directory a crash left: `NewServer.wp_proofC`, the proof of
`NewServer.specC` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerCrash.lean`; etcd-dist D6, T4,
2026-11-24, `notes/etcd-dist-d6.md` §4). **WIP: two labeled `sorry`s, not linked** (the second, AR-10 graceful
rows, 2026-12-03: the crash image's WAL area share and its data and member directories, which
`srvCrashImageAt_disk` takes as premises until etcd-grove-03's crash image carries them, `srvCrashRows_areaHeld`,
`srvCrashRows_restartDirs`).

Over `NewServer.specRAt` (`NewServerRAt.lean`: the graceful restart's proof `NewServer.wp_proofRG`,
`bootstrap`'s contract at the image), taken as a callee. Two cases on the image (`srvCrashImageAt_disk`):

* the image is a graceful one (`σ.b ≤ i ≤ σ.commit`, `bootLen ≤ i`, the stored `confState` the index's):
  **proved**. The crash image is then turned into the graceful one (the vacancy armed,
  `wal.stopImage`), and the graceful contract (`specC`'s `#HbootG`, since bootstrap restart S5, 2026-12-03:
  until then the crash contract, through `bootstrapAtR_of_crash`) at it is `bootstrapAtR_of_restart`'s
  instance.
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
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRestartBranch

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
checked with `tcb-report --collection` on every collection at row 3's landing, 2026-11-29). Proved: the
graceful-image case (`bootstrapAtR_of_restart` of `#HbootG`; until S5 `bootstrapAtR_of_crash`). (Bootstrap restart
S5, 2026-12-03, twelfth session) Over `bootstrap.specCrashContract` (`hCC`, the server Link's
`wp_bootstrapCrashContract`), from which it has the crash contract (`#HbootC`), no longer `specC`'s premise. `sorry`: the received-snapshot window (`i < σ.b`), a
backend index inside the bootstrap batch (`i < bootLen`) and the backend ahead of the WAL's commit
(`σ.commit < i`) (see the file header). A second `sorry` (AR-10 graceful rows, 2026-12-03, coordinator-E OK #50
7392527396): the WAL area's share at the crash image's files' area, `srvCrashImageAt_disk`'s premise, which the
crash image does not carry yet (etcd-grove-03's `srvCrashRows_areaHeld` supplies it), and (the same block,
coordinator-E #50 7394149881) its data and member directories (`srvRestartDirs`, `srvCrashRows_restartDirs`). Retired by T10 / etcd-dist D6 (`notes/etcd-dist-d6.md` §4, T4),
scheduled after row 3. -/
theorem NewServer.wp_proofC (hRAt : NewServer.specRAt (GF := GF) (hG := hG))
    (hCC : ∀ [MemStorReg GF], bootstrap.specCrashContract (GF := GF) (hG := hG)) :
    NewServer.specC (GF := GF) (hG := hG) := by
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hkcmp Hcbl
    Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hlbc Hbco Hfnc
    Hdwd Hbwb HM0 HD0 Hvsb Hpsne Hpsnd Hps0 Hidps Hblog Hid HidOk Hdir
  letI : MemStorReg GF := ⟨γ.reg⟩
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨Nat.le_trans Hrb (Nat.pow_le_pow_right (by decide) (by decide))⟩
  iintro %Φ Hpre HΦ
  iNamed Hpre
  -- (bootstrap restart S5, 2026-12-03, twelfth session) `bootstrap`'s crash contract, from the package's
  -- initialization (`bootstrap.specCrashContract`, in place of the former premise `#HbootC`)
  ihave #HbootC := (hCC cfg U γ id N dir γ.vs rfl Hvsb Hpsne Hpsnd Hps0 Hidps Hblog Hid HidOk Hdir) $$ Hpkg
  ihave Hsh : iprop((∀ (Hs : WalHist) (a : WalA GF), srvFilesCHA cfg.DataDir' id σ Hs D a -∗
      |={⊤}=> srvFilesRTA cfg.DataDir' id σ Hs D a) ∗
      (∀ (Hs : WalHist) (a : WalA GF), srvFilesRTA cfg.DataDir' id σ Hs D a -∗
      |={⊤}=> srvFilesRTA cfg.DataDir' id σ Hs D a ∗ ∃ qp, walAreaHeld a qp) ∗
      (|={⊤}=> srvRestartDirs cfg.DataDir')) $$ []
  · -- WIP (AR-10 graceful rows, coordinator-E OK #50 7392527396): the crash image's WAL area share;
    -- etcd-grove-03's srvCrashRows_areaHeld supplies it. (Review C2, `notes/axiom-review/walarea-share-laws.md`:
    -- this wand, the share from the files alone at any area, cannot be discharged as stated; once the crash image
    -- carries the share at its post-crash area, `srvCrashImageAt_disk`'s premise is to read it from the image.)
    -- (AR-10 graceful rows, 2026-12-03, coordinator-E #50 7394149881) and the data and member directories, which the
    -- crash image does not carry yet either; etcd-grove-03's srvCrashRows_restartDirs supplies them.
    -- (AR-10 graceful rows, step 4, 2026-12-03) and the files nothing purged (`srvFilesRTA`, the graceful image's
    -- files row); etcd-grove-03's srvCrashRows_filesRT supplies them (03's order: filesRT, areaHeld, restartDirs).
    sorry
  icases Hsh with ⟨Hrt, Hsh, Hrd⟩
  imod srvCrashImageAt_disk γ ρo id cfg.DataDir' S σ i A D mb M ⊤ (by simp) (by simp) HM0 $$ [Himg Hrt Hsh Hrd] with
    (⟨Himg, %Hw, HcT⟩ | ⟨Himg, %hng⟩)
  · isplitr
    · rw [← HρRaft]; iexact Hsrl
    iframe Himg Hrt Hsh Hrd
  · have hA : ⊢ |={⊤}=> ∃ γl : GName, ⌜γl ∉ ([] : List GName)⌝ ∗
        ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl :=
      lease.lessorSlot_alloc (Gg := hG.goose_globalGS) ⊤ []
    imod hA with ⟨%γl, -, Hl, Hslot⟩
    have h' := hRAt cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M γl HρRaft HrN Hrule Hnsm Hc0 Hch0
      Hlog0 Hkcmp Hcbl Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc
      Hdirs Hlbc Hbco Hfnc Hdwd Hbwb
    ihave #HbootR := bootstrapAtR_of_restart cfg U γ id N dir σ i A D M $$ HbootG
    icases HcT with ⟨HcT, HsK⟩
    iapply h' $$ [-HΦ HcT HsK]
    · isplitl [Hl Hslot]
      · isplitl [Hl]
        · iexact Hl
        iexact Hslot
      iframe
      iframe %Hγn
      iframe %Haufit
      iframe %Hbuq
      iframe %Hdisk
      iframe %Hmmap
      iframe #
    inext
    iintro %srv %err Hq
    iapply HΦ
    iframe HcT HsK
    icases Hq with (Hq | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %Hq, Hrest⟩)
    · ileft; iexact Hq
    iright
    isplitr
    · ipureintro; exact He
    iframe Htok
    iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D'
    isplitr
    · ipureintro; exact ⟨Hq.1, Hq.2.1, Hq.2.2.1⟩
    iexact Hrest
  · -- WIP (etcd-dist D6 T4): the image not a graceful one; see the file header.
    sorry

end proof

end EtcdGrove
end Perennial
