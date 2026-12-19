/-
**A restart's `NewServer` at one image** (etcd-dist D6, T4, 2026-11-24; `notes/etcd-dist-d6.md` §4):
the hinge between the graceful restart's `NewServer.specR` and the crash restart's `NewServer.specC`.

`NewServer.specRAt` is `NewServer.specR` with `bootstrap`'s restart contract (`bootstrapRestartContract`,
over every image) replaced by its instance at the image's witnesses `σ i A D M` (`bootstrapAtR`): the
only use `NewServer.wp_proofRG` makes of the contract. Both contracts give that instance:

* the graceful one directly (`bootstrapAtR_of_restart`), so `specR` follows (`NewServer.specR_of_RAt`);
* the crash one (`bootstrapCrashContract`) gave it too (`bootstrapAtR_of_crash`) until bootstrap restart S5
  (2026-12-03) restated its files (`srvFilesRTA` at a named area, with the area's share): no longer.

With the crash image turned into the graceful one when it is one (`srvCrashImageAt_disk`: the backend's
index at or below the WAL's commit and at or above its snapshot and the bootstrap log, the stored
`confState` the index's; the vacancy armed, `wal.stopImage` from `wal.crashImageR`), `specRAt` gives
`specC` in that case (`NewServer.wp_proofC`). The other cases (the backend ahead of the WAL's commit,
T10's weakened rows) are not instances of the graceful proof: see the proof file.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrap`'s restart contract at one image** (`bootstrapRestartContract`'s body at the image's
witnesses `σ i L D M`). (R3-34 S2, 2026-11-29) With its second case at `σ i D M`, every snapshot file
`j Ls Ds`: the `.snap.db` recovery, which both the graceful contract (since R3-35) and the crash contract
state in the same words; (AR-7, 2026-12-02) its file sealed (`storage.snapHeld` with the taker's `R'`,
returned on success), so that only `OpenSnapshotBackend`'s proof opens it. -/
def bootstrapAtR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec) : IProp GF :=
  iprop((□ ∀ (Hs : WalHist) (a : WalA GF)
      (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (g : Bool) (C : IProp GF),
    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      -- (B4) a base at index 0 has term 0 (`bootstrapRaft`'s; the crash contract's)
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧
      -- (G13) the bootstrap log not empty; (G12c) the cluster's bootstrap log the server's (the crash contract's)
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      -- (2026-11-03, the final whole-`bootOk` review's M1) bbolt opens the backend file (else
      -- `newBackend`'s `lg.Panic`); (AR-10 graceful, 2026-12-04) and a torn restart's revival opens a `.snap.db`
      -- (`snapOpensOk`, the crash contract's: the files' form, `srvFilesRTA`, does not say they are not torn)
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      -- (restart S6, 2026-11-13, CP2) the image's committed log's cluster requests are ones `Recover` accepts
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧
      -- (A-1, 2026-11-28) the hard state's term is non-zero when the index is
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (B2, bootstrap restart S5, 2026-12-03) the thread bound within the backend's reader pool
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the stored term is the committed term of the stored index (T10's `bkTermRow`)
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        -- (AR-10 graceful, 2026-12-03/04) the registered storages' cells: the rebuilt storage is not one of them
        -- (`bootRaftBuiltR_fresh`), given back on success
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        -- the files at the named area `a`, nothing purged, maybe torn (`srvFilesRTA`), the area's share, and the
        -- cluster's positive committed terms (`bootstrapBackend`'s)
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- the data and member directories, lent (`bootOkR`'s `HrDirs` gives them back)
        srvRestartDirs cfg.DataDir' ∗
        -- (AR-10 graceful, 2026-12-04; the crash contract's) the member's snapshot directory's handle, at its images
        -- and removal counter `γm`, the counter's authority at most the backend's index plus one: what a torn
        -- restart's revival takes a `.snap.db` with; given back on success
        (⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗
          -- (F1 option 2, 2026-12-04) the prefix's handle (a crash image's) or the open one (a graceful stop's)
          -- (row 6b-2, 2026-12-19) a crash image's pinned handle with the caller's publication `C` (`g = false`),
          -- or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        -- (B2) the boot thread's token, lent and given back
        threadTok ∗
        -- (d6 round (B) B2, part 1) the caller's link (its boot part) and row, as `bootstrapRestartContract`
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (rd := rd) (Ir := Ir) ∗
          memStorCells M ∗ monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }}) ∗
  -- the `.snap.db` recovery (R3-34; `bootstrapCrashContract.recover`'s, with the changes of the first case)
  (□ ∀ (Hs : WalHist) (j : w64) (Ls : List EntryModel) (Ds : backend.Data) (R' : IProp GF) (a : WalA GF)
      (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (g : Bool) (C : IProp GF),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      -- (G14) the old backend's meta keys at its stored term: `bootstrapBackend` opens it before the recovery
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧
      -- (G12b) the bootstrap log inside the snapshot
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (G7) the backend file exists
      D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    -- (G14) the old backend's stored pair committed, or its index `0`
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the snapshot file's stored term is the committed term of its index
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- (AR-7) the snapshot's file, sealed with the taker's `R'` (returned on success)
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        srvRestartDirs cfg.DataDir' ∗
        -- (AR-10 graceful, 2026-12-04) the handle as the first case's, the counter at most the WAL's base plus one
        -- (the revival takes above it); given back on success
        (⌜γ.snapLoc id = some γd ∧ c ≤ σ.b + 1⌝ ∗
          -- (F1 option 2, 2026-12-04) the prefix's handle (a crash image's) or the open one (a graceful stop's)
          -- (row 6b-2, 2026-12-19) a crash image's pinned handle with the caller's publication `C` (`g = false`),
          -- or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b (Lk := Lk) (rd := rd) (Ir := Ir) ∗ R' ∗
          memStorCells M ∗ monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }}))

instance bootstrapAtR_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec) :
    Persistent (bootstrapAtR (GF := GF) cfg U γ id N dir σ i L D M) := by
  unfold bootstrapAtR; infer_instance

/-- `bootstrap`'s restart contract is persistent (as `bootstrapContract`; moved here from
`NewServerR.lean`). -/
instance bootstrapRestartContract_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) :
    Persistent (bootstrapRestartContract (GF := GF) cfg U γ id N dir) := by
  unfold bootstrapRestartContract; infer_instance

/-- `bootstrap`'s crash contract is persistent. -/
instance bootstrapCrashContract_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) :
    Persistent (bootstrapCrashContract (GF := GF) cfg U γ id N dir) := by
  unfold bootstrapCrashContract bootstrapCrashContract.kept bootstrapCrashContract.recover; infer_instance

/-- The graceful contract at an image. -/
theorem bootstrapAtR_of_restart (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec) :
    bootstrapRestartContract (GF := GF) cfg U γ id N dir ⊢ bootstrapAtR cfg U γ id N dir σ i L D M := by
  unfold bootstrapRestartContract bootstrapAtR
  iintro ⟨#H, #H2⟩
  isplitl
  · imodintro
    iintro %Hs %a %γd %γm %c %Lk %Ir %rd %g %C %Hp Hst Hpr
    ihave Hc := H $$ %σ %Hs %i %L %D %M %a %γd %γm %c %Lk %Ir %rd %g %C [] [Hst]
    · ipureintro; exact Hp
    · iexact Hst
    ihave Hc2 := Hc $$ Hpr
    iintro %Φ
    ihave Hc3 := Hc2 $$ %Φ
    icases Hc3 with #Hc3
    iintro !> Hpre HΦ
    iapply Hc3 $$ [Hpre] HΦ
    · icases Hpre with ⟨P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13⟩
      iframe P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13
  · imodintro
    iintro %Hs %j %Ls %Ds %R' %a %γd %γm %c %Lk %Ir %rd %g %C %Hp HpD Hst Hpr
    ihave Hc := H2 $$ %σ %Hs %i %D %j %Ls %Ds %M %R' %a %γd %γm %c %Lk %Ir %rd %g %C [] [HpD]
      [Hst]
    · ipureintro; exact Hp
    · iexact HpD
    · iexact Hst
    ihave Hc2 := Hc $$ Hpr
    iintro %Φ
    ihave Hc3 := Hc2 $$ %Φ
    icases Hc3 with #Hc3
    iintro !> Hpre HΦ
    iapply Hc3 $$ [Hpre] HΦ
    · icases Hpre with ⟨P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13, P14⟩
      iframe P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14

/- (bootstrap restart S5, 2026-12-03) `bootstrapAtR_of_crash` (the crash contract's instance at an image, in
`bootstrapAtR`'s graceful form) is gone: the crash contract now takes the files as `srvFilesRTA` at a named area
with the area's share and `srvTermPos` (G1/G2/G4, `notes/bootstrap-restart-s5.md`, Packet), which `bootstrapAtR`'s
`srvFilesCH` does not give. The crash route (`NewServer.wp_proofC`) needs the crash image to carry the files in
that form (etcd-grove-03's rows). -/

end boot

section image
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A crash image that is a graceful one** (and its records meet the WAL's read facts): with the
backend's index at or below the WAL's commit, at or above its snapshot (`snapRowB2`'s first case) and the
bootstrap log, that log not empty (D3, 2026-12-07: so the index is not `0`, where the image may lack the alarm
bucket), the stored `confState` the index's (`confRowW`'s first case; its second case, a `confState`
one conf change ahead, is the same one: (T10s3b B8) both configurations are recorded over the committed
log, `confAt_committed`, so both are the boot one under the server's raft-log invariant,
`srv_confAt_eq_simple`), the vacancy armed
(`nodeVacant_arm`: its crash token returned, for `specC`'s post; and the snapshot directory's crash
token, `srvSnapKeep`, D-T7-2: the graceful image keeps only the handle), the WAL's slot `wal.stopImage` from
`wal.crashImageR`; the rest is the same. Otherwise the crash image is returned with the reason (T10's
restatement, 2026-11-25, weakened those rows). -/
theorem srvCrashImageAt_disk (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) (E : CoPset) (hC : ↑srvConfN ⊆ E) (hL : ↑srvLogN ⊆ E)
    -- (AR-10 graceful, 2026-12-03) the crash image's registry empty (`NewServer.specC`'s premise), so
    -- that the graceful image's cells (`memStorCells`) are the empty map's
    (hM : M = ∅) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ∗ srvCrashImageAt (GF := GF) γ ρ id dd S σ i A D m M ∗
      -- (AR-10 graceful rows, step 4, 2026-12-03) the crash image's files nothing purged, maybe torn (`srvFilesRTA`,
      -- the graceful image's files row), which the crash image does not carry yet (etcd-grove-03's
      -- `srvCrashRows_filesRT` supplies it once it does): the caller's
      (∀ (Hs : WalHist) (a : WalA GF), srvFilesCHA dd id σ Hs D a -∗ |={E}=> srvFilesRTA dd id σ Hs D a) ∗
      -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7392527396, 7392699907) the WAL area's share at
      -- the crash image's files' area, which the crash image does not carry yet (etcd-grove-03's
      -- `srvCrashRows_areaHeld` supplies it once it does): the caller's
      (∀ (Hs : WalHist) (a : WalA GF), srvFilesRTA dd id σ Hs D a -∗
        |={E}=> srvFilesRTA dd id σ Hs D a ∗ ∃ qp, walAreaHeld a qp) ∗
      -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7394149881) the data and member directories as a
      -- restart's `TouchDirAll`s take them, which the crash image does not carry yet either (etcd-grove-03's
      -- `srvCrashRows_restartDirs` supplies them once it does): the caller's
      (|={E}=> srvRestartDirs dd) ⊢
      |={E}=> (srvDiskImageAt γ ρ id dd S σ i A D m M ∗ ⌜walReadFacts σ⌝ ∗
        (∃ x, nodeCrashTok γ.cl id x) ∗ srvSnapKeep γ id dd) ∨
      (srvCrashImageAt γ ρ id dd S σ i A D m M ∗
        ⌜¬ (uint.nat i ≤ σ.commit ∧ σ.b ≤ uint.nat i ∧ γ.cl.bootLen ≤ uint.nat i ∧ 0 < γ.cl.bootLen)⌝) := by
  by_cases hg : uint.nat i ≤ σ.commit ∧ σ.b ≤ uint.nat i ∧ γ.cl.bootLen ≤ uint.nat i ∧ 0 < γ.cl.bootLen
  rotate_left
  · iintro ⟨-, Himg, -, -⟩
    imodintro
    iright
    iframe Himg
    ipureintro; exact hg
  obtain ⟨hc, hb, hbl, hbp⟩ := hg
  unfold srvCrashImageAt srvDiskImageAt wal.crashImageR snapRowB2
  iintro ⟨#Hsrl, ⟨Hvac, HrS, %Hρ, #HA, %Himp, Hmv, #Hpair, #Hconf, Hcrow, ⟨%Hw, #Hcert, Hl⟩, Hreg, Hfiles,
    ⟨%γd, %γm, %c, %Hsl, Hrow, Hsdi, Hpre, Hmn⟩⟩, Hrt, Hsh, Hrd⟩
  -- (D3, 2026-12-07) the image's index is past the bootstrap log, so not `0`: the image has all its buckets
  replace Himp : uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∧ imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
      claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) =
        kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A) := by
    obtain ⟨h1, h2 | ⟨h0, -⟩, h3⟩ := Himp
    · exact ⟨h1, h2, h3⟩
    · subst h0; simp at hbl; omega
  -- (T10s3b B8) the stored `confState` is the index's in both cases of `confRowW`: the configurations
  -- at `i` and `i + 1` are both the boot one
  ihave Hcs : |={E}=> ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs m⌝ $$ [Hcrow]
  · iunfold confRowW at Hcrow
    icases Hcrow with (%H | ⟨%m', #Hm', %H⟩ | %H)
    · imodintro; ipureintro; exact H
    rotate_left
    · -- (F12) the boot-pending case: refuted by `bootLen ≤ i`
      iexfalso; ipureintro; have := H.1; omega
    icases confAt_committed γ.cl (uint.nat i) m $$ Hconf with ⟨%l, #Hl1, %Hl1⟩
    icases confAt_committed γ.cl (uint.nat i + 1) m' $$ Hm' with ⟨%l', #Hl2, %Hl2⟩
    imod srv_confAt_eq_simple ⟨γ, [], W64 0⟩ l (uint.nat i) m Hl1 E hC hL $$ [$Hsrl $Hl1 $Hconf] with %Hm
    imod srv_confAt_eq_simple ⟨γ, [], W64 0⟩ l' (uint.nat i + 1) m' Hl2 E hC hL $$ [$Hsrl $Hl2 $Hm']
      with %Hm2
    imodintro; ipureintro
    rw [Hm, ← Hm2]; exact H
  imod Hcs with %hcs
  icases Hrow with (%Hrow | ⟨%j, %Hj, -, -⟩)
  rotate_left
  · iexfalso; ipureintro; omega
  imod nodeVacant_arm γ.cl id E $$ Hvac with ⟨%x, Hvac, Hct⟩
  ihave Hws := wal.stopImage_intro γ.cl S σ i Hw.1 hc Hw.2 $$ [Hcert Hl]
  · iframe Hcert Hl
  ihave HMc : memStorCells (GF := GF) M $$ []
  · subst hM; iapply memStorCells_empty
  -- (AR-10 graceful rows) the files at their area, with the area's share (the premise's)
  icases Hfiles with ⟨%Hs, Hfch, #Hdg⟩
  icases (srvFilesCH_A dd id σ Hs D).1 $$ Hfch with ⟨%a, Hfa⟩
  -- (AR-10 graceful rows, step 4) nothing purged (the premise's)
  imod Hrt $$ %Hs %a Hfa with Hfa
  imod Hsh $$ %Hs %a Hfa with ⟨Hfa, Harea⟩
  ihave Hfiles : iprop(∃ (Hs : WalHist) (a : WalA GF), srvFilesRTA dd id σ Hs D a ∗
      (∃ qp, walAreaHeld a qp) ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs) $$ [Hfa Harea]
  · iexists Hs, a; iframe Hfa Harea Hdg
  -- (AR-10 graceful rows) the data and member directories (the premise's)
  imod Hrd
  imodintro
  ileft
  isplitl [Hvac HrS Hmv Hws Hreg HMc Hfiles Hrd Hmn Hpre]
  · iframe Hvac HrS HA Hmv Hpair Hconf Hws Hreg HMc Hfiles Hrd
    isplitr
    · ipureintro; exact Hρ
    isplitr
    · ipureintro; exact Himp
    isplitr
    · ipureintro; exact hbl
    isplitr
    · ipureintro; exact hcs
    iexists γd, γm, c
    -- (F1 option 2, 2026-12-04) the prefix's handle kept: the restart cleans the directory under the crash
    -- route's law (`bootstrapSnapDirClean.spec`)
    ihave Hpre : iprop((∃ C : IProp GF, snapDirPre (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) C) ∨
      snapDirInvH (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snap.defragTmpOwn (config.snapDirOf dd)) $$ [Hpre]
    · ileft; iexact Hpre
    iframe Hpre Hmn
    isplitr
    · ipureintro; exact Hsl
    ileft; ipureintro; exact Hrow
  isplitr
  · ipureintro; exact Hw.2
  isplitl [Hct]
  · iexists x
    iexact Hct
  iunfold srvSnapKeep
  iexists γd, γm
  iframe Hsdi
  ipureintro; exact Hsl

end image

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewServer(cfg)` at a restart, `bootstrap`'s contract at the image** (see the file header):
`NewServer.specR` with `#HbootR` the contract's instance at the image's witnesses (`bootstrapAtR`). -/
abbrev NewServer.specRAt : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    -- the stopped member's image, at its witnesses (`srvDiskImage`'s)
    (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data)
    (mb : Membership) (M : GMap Loc MemStorNamesRec)
    -- ("M2 decisions" (b), 2026-12-06) the lessor at the caller's name, as `NewServer.specGAt`'s
    (γl : GName)
    -- (no-mode N3 m5a, 2026-12-06) the auth names, fresh (`srvAuthNamesFresh`), as `NewServer.specGAt`'s with auth on
    (γa : auth.AuthNames),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  -- the restarted names the stopped ones where the cluster sees them
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  -- (auth-lease S4, 2026-11-16) a cluster outside raft's no-snapshot mode (`RestartNode`'s)
  ¬ clusterNoSnap γ.cl →
  -- (no-mode N3 m5a) every server runs the auth applier (`kvInv`'s chain); the restart in the stop's scope, a
  -- deployment that never enables auth (`srvStop.scope`)
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false → ρ.rd.kv.au = false →
  ρ.rd.kv.lm ≠ .revocable →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  -- the auto-compactor's configuration against the cluster's retention (`v3compactor.bootCfg`: off, or on in
  -- revision or periodic mode; M6b-1 step 4, 2026-12-10: until then off, retention 0)
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
  E₀.Nx = srvApi.kvNx ρ.rd →
  threadBound GF ≤ backend.rdPoolN →
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  γ.boot.length ≤ 2 ^ 60 →
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  netDirOk dir →
  peerURLsDir dir id U.peer →
  -- (fmt stage 1, 2026-11-24) the URLs within etcd's URL bounds (`NewServer.spec`'s)
  etcdURLsFit U.peer → etcdURLsFit U.client →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  -- (no-mode N3 m5a) the auth store's token configuration, as `NewServer.specGAt`'s with auth on (every server
  -- runs the auth applier); `time.Duration(cfg.TokenTTL) * time.Second`
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  -- what the restart contract covers: no forced new cluster, the WAL in the data directory's
  -- dedicated WAL directory (wal-link P2)
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ -- ("M2 decisions" (b)) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
      -- (what `lease.NewLessor.specAt` takes)
      "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      -- (no-mode N3 m5a) the auth names' fresh authorities
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- `bootstrap`'s contract on the stopped member's data directory
      "#HbootR" ∷ bootstrapAtR cfg U γ id N dir σ i A D M ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      -- the stopped member's image, in the configuration's data directory
      "Himg" ∷ srvDiskImageAt γ ρo id cfg.DataDir' S σ i A D mb M ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      -- this incarnation's names, fresh (the caller allocates them per incarnation)
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      -- the cluster's KV invariant (the caller has it at `ρo`: `kvInv_restartNames`)
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      -- (lease 7(b) Phase B, 2026-12-11) every listed peer URL answering the raft protocol (`peerAddrsOk`;
      -- `rafthttp.memberNet`'s), for the request path's `srvPeersOk`
      "#Hpao" ∷ peerAddrsOk γn ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data) (k0 : Nat),
          -- (R3-34 S2, 2026-11-29) the restarted apply state and backend data: the image's, or, after the
          -- `.snap.db` recovery (a revived WAL snapshot above the image's index), the snapshot file's, a
          -- longer committed log
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length)) ∧ mvcc.api.mvccLeases E.γ = γl⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part's restart form, at the restart's apply state (the KV model of `A`)
          srvBuiltR γa srv γA ci TM E ρ ρ.rd k0
            (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk))
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
          -- the lease subsystem's part, its lessor's history from the snapshot `NewLessor` recovers
          -- of the image's `lease` bucket (CP2 review finding 2: a first start's is empty)
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          -- (no-mode N3 m5a) the auth store, as a first start's (`MemberDir.srvServed`'s)
          □ srvAuthStoreOn srv E.authMode E.RD ∗ srvRootAuthAt srv E.authMode ∗
          srvStop.keep srv cfg E γrn γk }}

/-- **The graceful restart's spec from `specRAt`**: the restart contract's instance at the image. -/
theorem NewServer.specR_of_RAt (h : NewServer.specRAt (GF := GF) (hG := hG)) :
    NewServer.specR (GF := GF) (hG := hG) := by
  -- ("M2 decisions" (b)) the lessor's slot allocated first (`lease.lessorSlot_alloc`), as `NewServer.wp_proofG`'s
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M γa HρRaft HrN Hrule Hnsm Hc0 Hch0 Hau Hlmr Hlog0 Hcbl
    Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hfnc
    Hdwd Hbwb
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ Hpre HΦ
  iNamed Hpre
  have hA : ⊢ |={⊤}=> ∃ γl : GName, ⌜γl ∉ ([] : List GName)⌝ ∗
      ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl :=
    lease.lessorSlot_alloc (Gg := hG.goose_globalGS) ⊤ []
  imod hA with ⟨%γl, -, Hl, Hslot⟩
  have h' := h cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M γl γa HρRaft HrN Hrule Hnsm Hc0 Hch0 Hau Hlmr Hlog0
    Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hmtc Hdirs Hauthcfg Hlbc
    Hbco Hfnc Hdwd Hbwb
  ihave #HbootA := bootstrapAtR_of_restart cfg U γ id N dir σ i A D M $$ HbootR
  iapply h' $$ [-HΦ]
  · isplitl [Hl Hslot]
    · isplitl [Hl]
      · iexact Hl
      iexact Hslot
    iframe
    iframe %Hγn
    iframe %Hbuq
    iframe %Hdisk
    iframe %Hmmap
    iframe #
  inext
  iintro %srv %err Hpost
  iapply HΦ
  icases Hpost with (Hl | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %k0, %Hq, Hrest⟩)
  · ileft; iexact Hl
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D', k0
  isplitr
  · ipureintro; exact ⟨Hq.1, Hq.2.1, Hq.2.2.1⟩
  iexact Hrest

end spec

end EtcdGrove
end Perennial
