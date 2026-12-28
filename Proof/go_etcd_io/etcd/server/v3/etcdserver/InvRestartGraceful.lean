/-
**`bootstrap`'s contract at a graceful restart** (2026-12-28): what `NewServer.specR` takes of `bootstrap`.

`bootstrapRestartContract` (`InvRestart.lean`; the statement of the axiom `bootstrap.wp_proofRestart`) asks more of
`bootstrap` than a graceful restart needs, in two places where the more is not proved:

* its files may be torn (`srvFilesRTA`), whose proof needs `wal.ValidSnapshotEntries.tornLaw`; a stop's are not
  (`srvFilesRA`): `Close` recorded the WAL's incarnation clean (`WAL.Close.specClean`, `walFilesAt_walFilesR`), and the
  stopped member's image says so (`srvDiskImageAt`);
* its meta-read mode `rd` is any, whose proof at `rd = false` needs `bootstrapBackendMetaSnap.spec`; a graceful
  restart's is `true`, where that law is proved (`metaSnap_rdTrue`).

* `bootstrapAtR`: the contract at one image; `bootstrapGracefulContract`: at every image (`bootstrapAtR_of_graceful`);
* `bootstrapGracefulContract_of_restart`: the axiom's contract gives it.

Proved from the core's two cases at the files not torn: `bootstrapGracefulContract_of_core`
(`Proof/.../BootGracefulCore.lean`), linked as `wp_bootstrapRestartGraceful`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart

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
witnesses `σ i L D M`, at the files not torn, `srvFilesRA`, and the read mode `true`: 2026-12-28). (R3-34 S2, 2026-11-29) With its second case at `σ i D M`, every snapshot file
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
      -- `newBackend`'s `lg.Panic`), and a `.snap.db` (`snapOpensOk`, the crash contract's)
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
    -- (2026-12-28) the boot's meta-read mode: a graceful restart's is `true` (`NewServer.specR`'s `ρ.rd.kv.au = false`)
    ⌜rd = true⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk D⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the stored term is the committed term of the stored index (T10's `bkTermRow`)
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        -- (AR-10 graceful, 2026-12-03/04) the registered storages' cells: the rebuilt storage is not one of them
        -- (`bootRaftBuiltR_fresh`), given back on success
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        -- the files at the named area `a`, nothing purged, not torn (`srvFilesRA`), the area's share, and the
        -- cluster's positive committed terms (`bootstrapBackend`'s)
        srvFilesRA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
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
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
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
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }}) ∗
  -- the `.snap.db` recovery (R3-34; `bootstrapCrashContract.recover`'s, with the changes of the first case)
  (□ ∀ (Hs : WalHist) (j : w64) (Ls : List EntryModel) (Ds : backend.Data) (R' : IProp GF) (a : WalA GF)
      (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (g : Bool) (C : IProp GF),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      -- (G14) the old backend's meta keys at its stored term: `bootstrapBackend` opens it before the recovery
      (metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D) ∧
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
    -- (2026-12-28) the boot's meta-read mode: a graceful restart's is `true` (`NewServer.specR`'s `ρ.rd.kv.au = false`)
    ⌜rd = true⌝ -∗
    -- (G14) the old backend's stored pair committed, or its index `0`
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk Ds⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the snapshot file's stored term is the committed term of its index
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        srvFilesRA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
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
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b (Lk := Lk) (rd := rd) (Ir := Ir) ∗ R' ∗
          memStorCells M ∗ monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }}))

instance bootstrapAtR_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec) :
    Persistent (bootstrapAtR (GF := GF) cfg U γ id N dir σ i L D M) := by
  unfold bootstrapAtR; infer_instance

/-- **`bootstrap`'s contract at a graceful restart** (see the file header): `bootstrapAtR` at every image. -/
def bootstrapGracefulContract (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(∀ (σ : StorContents) (i : w64) (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec),
    bootstrapAtR cfg U γ id N dir σ i L D M)

instance bootstrapGracefulContract_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) :
    Persistent (bootstrapGracefulContract (GF := GF) cfg U γ id N dir) := by
  unfold bootstrapGracefulContract; infer_instance

/-- The graceful contract at an image. -/
theorem bootstrapAtR_of_graceful (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec) :
    bootstrapGracefulContract (GF := GF) cfg U γ id N dir ⊢ bootstrapAtR cfg U γ id N dir σ i L D M := by
  unfold bootstrapGracefulContract
  iintro H
  iapply H

/-- **The axiom's contract gives the graceful one at an image** (the files maybe torn, any read mode). -/
theorem bootstrapAtR_of_restart (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec) :
    bootstrapRestartContract (GF := GF) cfg U γ id N dir ⊢ bootstrapAtR cfg U γ id N dir σ i L D M := by
  unfold bootstrapRestartContract bootstrapAtR
  iintro ⟨#H, #H2⟩
  isplitl
  · imodintro
    iintro %Hs %a %γd %γm %c %Lk %Ir %rd %g %C %Hp - Hst Hpr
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
      ihave P6 := srvFilesRA_RTA _ _ _ _ _ _ $$ P6
      iframe P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13
  · imodintro
    iintro %Hs %j %Ls %Ds %R' %a %γd %γm %c %Lk %Ir %rd %g %C %Hp - HpD Hst Hpr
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
      ihave P6 := srvFilesRA_RTA _ _ _ _ _ _ $$ P6
      iframe P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14

/-- **The axiom's contract gives the graceful one.** -/
theorem bootstrapGracefulContract_of_restart (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) :
    bootstrapRestartContract (GF := GF) cfg U γ id N dir ⊢ bootstrapGracefulContract cfg U γ id N dir := by
  unfold bootstrapGracefulContract
  iintro H %σ %i %L %D %M
  iapply bootstrapAtR_of_restart cfg U γ id N dir σ i L D M $$ H

end boot

end EtcdGrove
end Perennial
