/-
**A restart's `NewServer` at one image** (etcd-dist D6, T4, 2026-11-24; `notes/etcd-dist-d6.md` §4):
the hinge between the graceful restart's `NewServer.specR` and the crash restart's `NewServer.specC`.

`NewServer.specRAt` is `NewServer.specR` with `bootstrap`'s restart contract (`bootstrapRestartContract`,
over every image) replaced by its instance at the image's witnesses `σ i A D M` (`bootstrapAtR`): the
only use `NewServer.wp_proofRAt_keeps` makes of the contract. Both contracts give that instance:

* the graceful one directly (`bootstrapAtR_of_restart`), so `specR` follows (`NewServer.specR_of_RAt`);
* the crash one (`bootstrapCrashContract`) gave it too (`bootstrapAtR_of_crash`) until bootstrap restart S5
  (2026-12-03) restated its files (`srvFilesRTA` at a named area, with the area's share): no longer.

With the crash image turned into the graceful one when it is one (`srvCrashImageAt_disk`: the backend's
index at or below the WAL's commit and at or above the bootstrap log, in either case of the snapshot row
(CS-25), the stored `confState` the index's; the vacancy armed, `wal.stopImage` from `wal.crashImageR`), `specRAt` gives
`specC` in that case (`NewServer.wp_proofC`). The other cases (the backend ahead of the WAL's commit, or
inside the bootstrap batch) are not instances of the graceful proof: see the proof file.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataDir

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
returned on success), so that only `OpenSnapshotBackend`'s proof opens it. (CS-21, packet §3 tie 7, decided by
etcd-grove-03 2026-12-02) Its first case takes the files at a named WAL area `a` with the image's row `P a` there, and
gives `bootOkR`'s relay `Kw a`: `emp` by default (the graceful contract), `srvCrashRows` and its relay from the crash
contract (`bootstrapAtR_of_crash`, T7-M2: over S5's contract with its relay). (CS-22, tie 7b) Its second case the same. -/def bootstrapAtR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec)
    (P : WalA GF → IProp GF := fun _ => iprop(emp))
    (Kw : WalA GF → WalA GF → IProp GF := fun _ _ => iprop(emp)) : IProp GF :=
  iprop((□ ∀ (Hs : WalHist) (a : WalA GF), (⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ uint.nat i ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      clusterVerLogOk L ∧ walReadFacts σ ∧
      -- (A-1) as `bootstrapRestartContract`'s
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (B2, bootstrap restart S5, 2026-12-03) the thread bound within the backend's reader pool, which
      -- `bootstrap` now builds (`bootNewPool`; `NewServer.specR`'s premise)
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the stored term is the committed term of the stored index (the contracts'; the image's row)
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        srvFilesCHA cfg.DataDir' id σ Hs D a ∗ P a ∗ threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b (Kw := Kw a)) }})) ∗
  (□ ∀ (Hs : WalHist) (j : w64) (Ls : List EntryModel) (Ds : backend.Data) (R' : IProp GF) (a : WalA GF),    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      clusterVerLogOk Ls ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (B2, bootstrap restart S5, 2026-12-03) as case 1's
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        srvFilesCHA cfg.DataDir' id σ Hs D a ∗ P a ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗ threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b (Kw := Kw a) ∗ R') }}))
instance bootstrapAtR_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec) (P : WalA GF → IProp GF)
    (Kw : WalA GF → WalA GF → IProp GF) :
    Persistent (bootstrapAtR (GF := GF) cfg U γ id N dir σ i L D M P Kw) := by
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
    iintro %Hs %a %Hp Hst Hpr
    ihave Hc := H $$ %σ %Hs %i %L %D %M [] [Hst]
    · ipureintro; exact Hp
    · iexact Hst
    ihave #Hc := Hc $$ Hpr
    imodintro
    iintro %Φ ⟨Hz, Hf, Hv, Hcr, Hreg, Hfa, -, Htk⟩ HΦ
    iapply Hc $$ [Hz Hf Hv Hcr Hreg Hfa Htk] HΦ
    iframe
    iapply (srvFilesCH_A cfg.DataDir' id σ Hs D).2
    iexists a; iexact Hfa
  · imodintro
    iintro %Hs %j %Ls %Ds %R' %a %Hp Hst Hpr
    ihave Hc := H2 $$ %σ %Hs %i %D %j %Ls %Ds %M %R' [] [Hst]
    · ipureintro; exact Hp
    · iexact Hst
    ihave #Hc := Hc $$ Hpr
    imodintro
    iintro %Φ ⟨Hz, Hf, Hv, Hcr, Hreg, Hfa, -, Hsn, Htk⟩ HΦ
    iapply Hc $$ [Hz Hf Hv Hcr Hreg Hfa Hsn Htk] HΦ
    iframe
    iapply (srvFilesCH_A cfg.DataDir' id σ Hs D).2
    iexists a; iexact Hfa

/-- (T7-M2, 2026-12-03, 2026-12-03) **The crash restart's missing rows** (the crash image does not carry them yet;
S5's contract takes them: `notes/etcd-crash-t7.md` § T7-M2). One `sorry` per row, each a producer obligation of the crash
image (`srvCrashImageAt` / the crash law), stated beside what the image does give at the area (`srvFilesCHA` and
`srvCrashRows`). WIP. -/
theorem srvCrashRows_filesRT (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) :
    srvFilesCHA (GF := GF) dd id σ Hs D a ∗ srvCrashRows dd a ⊢ srvFilesRTA dd id σ Hs D a ∗ srvCrashRows dd a := by
  -- WIP (T7-M2): nothing purged (`d.cut = 0`, `MaxWALFiles = 0`), the crash image's files as `walFilesRT`
  sorry

theorem srvCrashRows_areaHeld (dd : GoString) (a : WalA GF) :
    srvCrashRows (GF := GF) dd a ⊢ srvCrashRows dd a ∗ ∃ qp, walAreaHeld a qp := by
  -- WIP (T7-M2): the WAL area's share (`walAreaHeld`), a row the crash image must carry
  sorry

theorem srvCrashRows_termPos (dd : GoString) (a : WalA GF) (cl : Cluster) :
    srvCrashRows (GF := GF) dd a ⊢ srvCrashRows dd a ∗ srvTermPos cl := by
  -- WIP (T7-M2): the cluster's positive committed terms (`srvTermPos_of_cluster.law`, from the cluster's invariant)
  sorry

theorem srvCrashRows_restartDirs (dd : GoString) (a : WalA GF) :
    srvCrashRows (GF := GF) dd a ⊢ srvCrashRows dd a ∗ srvRestartDirs dd := by
  -- WIP (T7-M2): the data and member directories with their `.touch` claims (`srvRestartDirs`)
  sorry

/-- (T7-M4, S6's form of the contract's first case) The snapshot directory's handle at the member's names, images and
removal counter, the counter at most the backend's index plus one (`snapRowB2`'s first case). WIP. -/
theorem srvCrashRows_snapDirInvH (dd : GoString) (a : WalA GF) (γ : SrvRaft) (id i : w64) :
    srvCrashRows (GF := GF) dd a ⊢ srvCrashRows dd a ∗
      ∃ (γd γm : GName) (c : Nat), ⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗
        snapDirInvH (config.snapDirOf dd) γd (srvImageM γ.authOn γ)
          (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
        monoNatAuthOwn γm 1 c := by
  -- WIP (T7-M2, T7-M4): the image's snapshot row (`srvCrashImageAt`'s `snapDirKeep`, `snapRowB2` and the counter's
  -- authority) gives it; not yet split off without losing the keep the crash arm returns
  sorry

/-- (T7-M4, S6's form of the contract's second case) The handle with `snapRowB2`'s second case whole: the snapshot of
index `j` saved and the counter at most `σ.b`, or `σ.b + 1` with `<j>.snap.db` outside the directory. WIP. -/
theorem srvCrashRows_snapDirInvHR (dd : GoString) (a : WalA GF) (γ : SrvRaft) (id j : w64) (σ : StorContents) :
    srvCrashRows (GF := GF) dd a ⊢ srvCrashRows dd a ∗
      ∃ (γd γm : GName) (c : Nat), ⌜γ.snapLoc id = some γd⌝ ∗
        snapDirInvH (config.snapDirOf dd) γd (srvImageM γ.authOn γ)
          (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
        monoNatAuthOwn γm 1 c ∗ snapSaved γd j ∗
        (⌜c ≤ σ.b⌝ ∨ ⌜c = σ.b + 1⌝ ∗ ∃ Ds' : backend.Data,
          backend.fileAt (snap.snapDBPath (config.snapDirOf dd) j) Ds' ∗ □ srvImageM γ.authOn γ j Ds') := by
  -- WIP (T7-M4): as `srvCrashRows_snapDirInvH`, at the image's `snapRowB2` second case
  sorry

/-- (T7-M2, 2026-12-03; was CS-21's over the contract before S5) **The crash contract at an image, relaying the
crash rows** (`srvCrashRows` at the files' area `a`, back through `bootOkR`'s `Kw` at the opened WAL's area, S5's
contract's relay): in `bootstrapAtR`'s form, with `P := srvCrashRows dd` and the relay `⌜a' = a⌝ ∗ srvCrashRows dd a`.
The contract's premises beyond `bootstrapAtR`'s are the hypotheses (B4 `hB4`, G13 `hpos`, AR-10 `hM`, G14 `hmeta`
and the old pair `HpairD`, G7 `hD`, G5 `hso`); its resources beyond the files and `srvCrashRows` come from the
`srvCrashRows_*` rows (WIP `sorry`s). -/
theorem bootstrapAtR_of_crash (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (i : w64)
    (L : List EntryModel) (D : backend.Data) (M : GMap Loc MemStorNamesRec)
    (hB4 : σ.b = 0 → σ.base.term' = W64 0) (hpos : 0 < γ.cl.bootLen) (hM : M = ∅)
    -- (T7-M4, S6's G12c) the cluster's bootstrap log the server's (`srvRaftLogInv_bootLen_eq`); (G12b) the image's index
    -- at or above it (`srvCrashImageAt_disk`'s graceful case), so `bootLen ≤ σ.b` in the second case
    (hBootLenEq : γ.cl.bootLen = γ.boot.length) (hbl : γ.cl.bootLen ≤ uint.nat i)
    (hmeta : uint.nat i < σ.b → metaIs D (i, metaTermOf D)) (hD : uint.nat i < σ.b → D ≠ ∅)
    (hso : storage.snapOpensOk) :
    bootstrapCrashContract (GF := GF) cfg U γ id N dir ∗ (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ⊢
      bootstrapAtR cfg U γ id N dir σ i L D M
      (srvCrashRows cfg.DataDir') (fun a a' => iprop(⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)) := by
  unfold bootstrapCrashContract bootstrapCrashContract.kept bootstrapCrashContract.recover bootstrapAtR
  iintro ⟨⟨#H, #H2⟩, #HpairD⟩
  isplitl
  · imodintro
    iintro %Hs %a %Hp Hst Hpr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := Hp
    ihave Hc := H $$ %σ %Hs %i %L %D %M %a %(fun a' => iprop(⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)) [] [Hst]
    · ipureintro
      exact ⟨h1, h2, h11, Nat.le_trans h3 h2, hB4, h3, hpos, hBootLenEq, h4, h5, h6, h7, hso, h8, h9, h10, h12, hM, h13⟩
    · iexact Hst
    ihave #Hc := Hc $$ Hpr
    imodintro
    iintro %Φ ⟨Hz, Hf, Hv, Hcr, Hreg, Hfa, Hrows, Htk⟩ HΦ
    ihave ⟨Hfa, Hrows⟩ := srvCrashRows_filesRT cfg.DataDir' id σ Hs D a $$ [Hfa Hrows]
    · iframe Hfa Hrows
    ihave ⟨Hrows, Hah⟩ := srvCrashRows_areaHeld cfg.DataDir' a $$ Hrows
    ihave ⟨Hrows, Htp⟩ := srvCrashRows_termPos cfg.DataDir' a γ.cl $$ Hrows
    ihave ⟨Hrows, Hdirs⟩ := srvCrashRows_restartDirs cfg.DataDir' a $$ Hrows
    ihave ⟨Hrows, Hsd⟩ := srvCrashRows_snapDirInvH cfg.DataDir' a γ id i $$ Hrows
    iapply Hc $$ [Hz Hf Hv Hcr Hreg Hfa Hah Htp Hdirs Hsd Htk Hrows] HΦ
    iframe Hz Hf Hv Hcr Hreg Hfa Hah Htp Hdirs Hsd Htk
    dsimp only
    isplitl []
    · ipureintro; rfl
    iexact Hrows
  · imodintro
    iintro %Hs %j %Ls %Ds %R' %a %Hp Hst Hpr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := Hp
    ihave Hc := H2 $$ %σ %Hs %i %D %j %Ls %Ds %M %R' %a
      %(fun a' => iprop(⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)) [] HpairD [Hst]
    · ipureintro
      exact ⟨h1, h2, hmeta h1, h4, h5, hBootLenEq, Nat.le_of_lt (Nat.lt_of_le_of_lt hbl h1), hB4, h6, h7, h8, h9, hso,
        h10, h11, h12, h13, hD h1, hM, h14⟩
    · iexact Hst
    ihave #Hc := Hc $$ Hpr
    imodintro
    iintro %Φ ⟨Hz, Hf, Hv, Hcr, Hreg, Hfa, Hrows, Hsn, Htk⟩ HΦ
    ihave ⟨Hfa, Hrows⟩ := srvCrashRows_filesRT cfg.DataDir' id σ Hs D a $$ [Hfa Hrows]
    · iframe Hfa Hrows
    ihave ⟨Hrows, Hah⟩ := srvCrashRows_areaHeld cfg.DataDir' a $$ Hrows
    ihave ⟨Hrows, Htp⟩ := srvCrashRows_termPos cfg.DataDir' a γ.cl $$ Hrows
    ihave ⟨Hrows, Hdirs⟩ := srvCrashRows_restartDirs cfg.DataDir' a $$ Hrows
    ihave ⟨Hrows, Hsd⟩ := srvCrashRows_snapDirInvHR cfg.DataDir' a γ id j σ $$ Hrows
    iapply Hc $$ [Hz Hf Hv Hcr Hreg Hfa Hah Htp Hsn Hdirs Hsd Htk Hrows] HΦ
    iframe Hz Hf Hv Hcr Hreg Hfa Hah Htp Hsn Hdirs Hsd Htk
    dsimp only
    isplitl []
    · ipureintro; rfl
    iexact Hrows
end boot

section image
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A crash image that is a graceful one** (and its records meet the WAL's read facts): with the
backend's index at or below the WAL's commit and at or above the bootstrap log (CS-25, 2026-12-03: in either case
of the snapshot row `snapRowB2`, which the image keeps as it is: below the WAL's snapshot, the received-snapshot
window, is the graceful image's second case, `bootstrap`'s `.snap.db` recovery, which the graceful restart's proof
already covers; until CS-25 the lemma also asked `σ.b ≤ i`), the stored `confState` the index's (`confRowW`'s first case; its second case, a `confState`
one conf change ahead, is the same one: (T10s3b B8) both configurations are recorded over the committed
log, `confAt_committed`, so both are the boot one under the server's raft-log invariant,
`srv_confAt_eq_simple`), the vacancy armed
(`nodeVacant_arm`: its crash token returned, for `specC`'s post; and the snapshot directory's crash
token, `srvSnapKeep`, D-T7-2: the graceful image keeps only the handle), the WAL's slot `wal.stopImage` from
`wal.crashImageR`; the rest is the same; (CS-17, 2026-12-02, the packet's §3 tie) the crash token stays
in the image's vacancy row, tied to the arm (`ct := nodeCrashTok γ.cl id`); (CS-21, tie 7) what the crash left
at the WAL area stays in the files row, tied to the files (`P := srvCrashRows dd`). Otherwise the crash image is returned with the reason (T10's
restatement, 2026-11-25, weakened those rows). -/
theorem srvCrashImageAt_disk (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) (E : CoPset) (hC : ↑srvConfN ⊆ E) (hL : ↑srvLogN ⊆ E)
    -- (AR-10 graceful, 2026-12-03) the crash image's registry empty (`NewServer.specC`'s premise), so
    -- that the graceful image's cells (`memStorCells`) are the empty map's
    (hM : M = ∅) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ∗ srvCrashImageAt (GF := GF) γ ρ id dd S σ i A D m M ⊢
      |={E}=> (srvDiskImageAt γ ρ id dd S σ i A D m M (nodeCrashTok γ.cl id) (srvCrashRows dd) ∗
        ⌜walReadFacts σ⌝ ∗ ⌜γ.cl.bootLen ≤ uint.nat i⌝ ∗
        srvSnapKeep γ id dd) ∨
      (srvCrashImageAt γ ρ id dd S σ i A D m M ∗
        ⌜¬ (uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ uint.nat i)⌝) := by
  by_cases hg : uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ uint.nat i
  rotate_left
  · iintro ⟨-, Himg⟩
    imodintro
    iright
    iframe Himg
    ipureintro; exact hg
  obtain ⟨hc, hbl⟩ := hg
  unfold srvCrashImageAt srvDiskImageAt wal.crashImageR snapRowB2
  iintro ⟨#Hsrl, Hvac, HrS, %Hρ, #HA, %Himp, Hmv, #Hpair, #Hconf, Hcrow, ⟨%Hw, #Hcert, Hl⟩, Hreg, Hfiles,
    ⟨%γd, %γm, %c, %Hsl, Hrow, Hsdi, Hmn⟩⟩
  -- (T10s3b B8) the stored `confState` is the index's in both cases of `confRowW`: the configurations
  -- at `i` and `i + 1` are both the boot one
  ihave Hcs : |={E}=> ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs m⌝ $$ [Hcrow]
  · iunfold confRowW at Hcrow
    icases Hcrow with (%H | ⟨%m', #Hm', %H⟩)
    · imodintro; ipureintro; exact H
    icases confAt_committed γ.cl (uint.nat i) m $$ Hconf with ⟨%l, #Hl1, %Hl1⟩
    icases confAt_committed γ.cl (uint.nat i + 1) m' $$ Hm' with ⟨%l', #Hl2, %Hl2⟩
    imod srv_confAt_eq_simple ⟨γ, [], W64 0⟩ l (uint.nat i) m Hl1 E hC hL $$ [$Hsrl $Hl1 $Hconf] with %Hm
    imod srv_confAt_eq_simple ⟨γ, [], W64 0⟩ l' (uint.nat i + 1) m' Hl2 E hC hL $$ [$Hsrl $Hl2 $Hm']
      with %Hm2
    imodintro; ipureintro
    rw [Hm, ← Hm2]; exact H
  imod Hcs with %hcs
  icases snapDirKeep_handle _ _ _ _ $$ Hsdi with ⟨#Hsdh, Hsdi⟩
  imod nodeVacant_arm γ.cl id E $$ Hvac with ⟨%x, Hvac, Hct⟩
  ihave Hws := wal.stopImage_intro γ.cl S σ i Hw.1 hc Hw.2 $$ [Hcert Hl]
  · iframe Hcert Hl
  ihave HMc : memStorCells (GF := GF) M $$ []
  · subst hM; iapply memStorCells_empty
  imodintro
  ileft
  isplitl [Hvac Hct HrS Hmv Hws Hreg HMc Hfiles Hmn Hrow]
  · iframe HrS HA Hmv Hpair Hconf Hws Hreg HMc Hfiles
    -- (CS-17, the packet's §3 tie) the vacancy with raft's crash token at its arm
    isplitl [Hvac Hct]
    · iexists x; iframe Hvac Hct
    isplitr
    · ipureintro; exact Hρ
    isplitr
    · ipureintro; exact Himp
    isplitr
    · ipureintro; exact hbl
    isplitr
    · ipureintro; exact hcs
    iexists γd, γm, c
    iframe Hsdh Hmn Hrow
    ipureintro; exact Hsl
  isplitr
  · ipureintro; exact Hw.2
  isplitr
  · ipureintro; exact hbl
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
    -- (CS-17, 2026-12-02, the packet's §3 tie) what the image's vacancy carries at its arm: `emp` after a
    -- graceful stop (`specR`), raft's crash token after a crash (`srvCrashImageAt_disk`)
    (ct : CrashNames → IProp GF)
    -- (CS-21, tie 7) what the image's files row carries at the WAL area, and `bootstrap`'s relay of it:
    -- `emp` after a graceful stop, `srvCrashRows` and its relay after a crash (`bootstrapAtR_of_crash`)
    (P : WalA GF → IProp GF) (Kw : WalA GF → WalA GF → IProp GF),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  -- the restarted names the stopped ones where the cluster sees them
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  -- (auth-lease S4, 2026-11-16) a cluster outside raft's no-snapshot mode (`RestartNode`'s)
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain false false false →
  ρ.rd.kv.log0 = [[], []] →
  ρ.rd.kv.cmp = false →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' false ρ.rd.kv.cret →
  E₀.cmp = false →
  E₀.Nx = srvApi.kvNx ρ.rd false →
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
  raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  -- what the restart contract covers: no forced new cluster, the WAL in the data directory's
  -- dedicated WAL directory (wal-link P2)
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- `bootstrap`'s contract on the stopped member's data directory
      "#HbootR" ∷ bootstrapAtR cfg U γ id N dir σ i A D M P Kw ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      -- the stopped member's image, in the configuration's data directory
      "Himg" ∷ srvDiskImageAt γ ρo id cfg.DataDir' S σ i A D mb M ct P ∗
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
      -- the cluster's KV invariant (the caller has it at `ρo`: `kvInv_restartNames`)
      "#Hkvinv" ∷ kvInvM false ρ.rd.raft ρ.rd.kv ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Haufit" ∷ ⌜authRecordsFit⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      -- (CS-17, 2026-12-02, the packet's §3 tie) the image's `ct`, at some arm (the restarted node's, or the
      -- image's vacancy's on an error before the node starts): `specC`'s raft crash token at `ct :=
      -- nodeCrashTok γ.cl id`
      (∃ x, ct x) ∗
      ((⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data),
          -- (R3-34 S2, 2026-11-29) the restarted apply state and backend data: the image's, or, after the
          -- `.snap.db` recovery (a revived WAL snapshot above the image's index), the snapshot file's, a
          -- longer committed log
          ⌜envAgree E E₀ ∧ E.authOn = false ∧
            ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length))⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part's restart form, at the restart's apply state (the KV model of `A`)
          srvBuiltR srv γA ci TM E ρ ρ.rd
            (srvErM false ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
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
            lease.srvInvAt false srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          srvStop.keep srv cfg E γrn γk) }}

/-- (CS-23, 2026-12-02) **`NewServer.specRAt` with the restart's keep** (`NewServer.wp_proofRAt_keeps`): on success
the built part in keep mode (`srvBuiltRK`) and the raw keep pieces (`srvKeepRaw`: raft's crash-aware durability
with `ct` at the restarted node's arm and the stop's token, the WAL area's facts, `bootstrap`'s relay at the opened
WAL's area); on an error `ct` at some arm. `specRAt` is its corollary (`NewServer.specRAt_of_RAtK`); the crash
restart instantiates it at the crash image's `ct`/`P`/`Kw` (`specArmC`). -/
abbrev NewServer.specRAtK : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    -- the stopped member's image, at its witnesses (`srvDiskImage`'s)
    (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data)
    (mb : Membership) (M : GMap Loc MemStorNamesRec)
    -- (CS-17, 2026-12-02, the packet's §3 tie) what the image's vacancy carries at its arm: `emp` after a
    -- graceful stop (`specR`), raft's crash token after a crash (`srvCrashImageAt_disk`)
    (ct : CrashNames → IProp GF)
    -- (CS-21, tie 7) what the image's files row carries at the WAL area, and `bootstrap`'s relay of it:
    -- `emp` after a graceful stop, `srvCrashRows` and its relay after a crash (`bootstrapAtR_of_crash`)
    (P : WalA GF → IProp GF) (Kw : WalA GF → WalA GF → IProp GF),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  -- the restarted names the stopped ones where the cluster sees them
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  -- (auth-lease S4, 2026-11-16) a cluster outside raft's no-snapshot mode (`RestartNode`'s)
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain false false false →
  ρ.rd.kv.log0 = [[], []] →
  ρ.rd.kv.cmp = false →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' false ρ.rd.kv.cret →
  E₀.cmp = false →
  E₀.Nx = srvApi.kvNx ρ.rd false →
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
  raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  -- what the restart contract covers: no forced new cluster, the WAL in the data directory's
  -- dedicated WAL directory (wal-link P2)
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- `bootstrap`'s contract on the stopped member's data directory
      "#HbootR" ∷ bootstrapAtR cfg U γ id N dir σ i A D M P Kw ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      -- the stopped member's image, in the configuration's data directory
      "Himg" ∷ srvDiskImageAt γ ρo id cfg.DataDir' S σ i A D mb M ct P ∗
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
      -- the cluster's KV invariant (the caller has it at `ρo`: `kvInv_restartNames`)
      "#Hkvinv" ∷ kvInvM false ρ.rd.raft ρ.rd.kv ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Haufit" ∷ ⌜authRecordsFit⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      -- (CS-23) on an error, the image's `ct` at some arm (the image's vacancy's, or the restarted node's)
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ (∃ x, ct x)) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data),
          -- (R3-34 S2, 2026-11-29) the restarted apply state and backend data: the image's, or, after the
          -- `.snap.db` recovery (a revived WAL snapshot above the image's index), the snapshot file's, a
          -- longer committed log
          ⌜envAgree E E₀ ∧ E.authOn = false ∧
            ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length))⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part's restart form, at the restart's apply state (the KV model of `A`)
          -- (CS-23) in keep mode: the stop's token is the keep's (`srvBuiltRK_unkeep`)
          srvBuiltRK srv γA ci TM E ρ ρ.rd
            (srvErM false ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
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
            lease.srvInvAt false srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          srvStop.keep srv cfg E γrn γk ∗
          -- (CS-23) the restart's raw keep for its next crash: `ct` at the restarted node's arm, the relay `Kw` of
          -- the files' area `a` at the opened WAL's area
          (∃ a, srvKeepRaw γ id (srvWalDirOf cfg.DataDir') ct (Kw a) γrn) }}

/-- (CS-23) **`specRAt` from `specRAtK`**: the keep dropped but for the stop's token, which recombines the keep-mode
built part into `srvBuiltR` (`srvBuiltRK_unkeep`), and `ct` at the node's arm. -/
theorem NewServer.specRAt_of_RAtK (h : NewServer.specRAtK (GF := GF) (hG := hG)) :
    NewServer.specRAt (GF := GF) (hG := hG) := by
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M ct P Kw HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hkcmp Hcbl
    Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hlbc Hbco Hfnc
    Hdwd Hbwb
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ Hpre HΦ
  iapply (h cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M ct P Kw HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0
    Hkcmp Hcbl Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hlbc
    Hbco Hfnc Hdwd Hbwb) $$ Hpre
  inext
  iintro %srv %err Hq
  iapply HΦ
  icases Hq with (⟨%He, Htok, Hct⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %Hq,
    Hstk, Hwb, Hbuilt, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hsk, %a, Hkr⟩)
  · iframe Hct
    ileft
    iframe Htok
    ipureintro; exact He
  icases srvKeepRaw_stop (GF := GF) _ _ _ _ _ _ $$ Hkr with ⟨Hst, Hct⟩
  iframe Hct
  iright
  iframe Htok
  isplitr
  · ipureintro; exact He
  iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D'
  ihave Hbuilt := srvBuiltRK_unkeep (GF := GF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $$ [Hst Hbuilt]
  · iframe Hst Hbuilt
  iframe Hstk Hwb Hbuilt H1 H2 H3 H4 H5 H6 H7 H8 H9 Hsk
  ipureintro; exact Hq

/-- **The graceful restart's spec from `specRAt`**: the restart contract's instance at the image. -/
theorem NewServer.specR_of_RAt (h : NewServer.specRAt (GF := GF) (hG := hG)) :
    NewServer.specR (GF := GF) (hG := hG) := by
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hkcmp Hcbl
    Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hlbc Hbco Hfnc
    Hdwd Hbwb
  letI : MemStorReg GF := ⟨γ.reg⟩
  have h' := h cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M (fun _ => iprop(emp)) (fun _ => iprop(emp))
    (fun _ _ => iprop(emp)) HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0
    Hkcmp Hcbl Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hlbc
    Hbco Hfnc Hdwd Hbwb
  iintro %Φ Hpre HΦ
  iNamed Hpre
  ihave #HbootA := bootstrapAtR_of_restart cfg U γ id N dir σ i A D M $$ HbootR
  iapply h' $$ [-HΦ]
  · iframe
    iframe %Hγn
    iframe %Haufit
    iframe %Hbuq
    iframe %Hdisk
    iframe %Hmmap
    iframe #
  -- (CS-17) the image's `ct` is `emp` here
  inext
  iintro %srv %err ⟨-, Hq⟩
  iapply HΦ $$ Hq

end spec

end EtcdGrove
end Perennial
