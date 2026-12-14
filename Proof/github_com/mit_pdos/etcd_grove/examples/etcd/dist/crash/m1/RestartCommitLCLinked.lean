/-
Isolated end-to-end test of the `£ 1` route for Interval 2 (#92 7707145973):
* `cmtLastLawRLC_restartPrePub`: instantiates `CommitLCTest.cmtLastLawRLC` directly with
  `restartPrePubInv_obsInX_hkSavedRows` (covering Stage 0 `preNewImageWit`, Stage 1 pending-writer
  `TimerSlot` across `u = true` `hCLF`, and Stage 2 `kvStoreInv` + `SnapshotRow.timer`), consuming
  the `£ 1` supplied by `batchTx.commit`'s real pure step ONLY on successful commit.
* `restart_interval2_commit_lc_normal_stop_test`: drives real Go `batchTx.commit`
  (`CommitLCTest.batchTx_commit_wp_proofG_crash_lc`) for BOTH `stop = false` (normal) and
  `stop = true` (stop, both `pend = 0` and `pend ≠ 0`) with ZERO caller later credits.

Separate additive test module: zero edits to `RestartInterval2Linked.lean` or any shared backend file.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitLCTest.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartInterval2Linked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api srvApi

section commit_lc_test
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open Classical in
/-- Instantiate `CommitLCTest.cmtLastLawRLC` directly with `restartPrePubInv_obsInX_hkSavedRows`,
consuming the `£ 1` supplied by `batchTx.commit`'s real pure step ONLY on a successful commit to
drive the 3-stage pre-publication observer (Stage 0 `preNewImageWit`, Stage 1 pending-writer
`TimerSlot` across `u = true` `hCLF`, Stage 2 `kvStoreInv` + `SnapshotRow.timer`). -/
theorem cmtLastLawRLC_restartPrePub
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName) (γs : KVSNames)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D : Data)
    (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0))
    (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF)
    (hStep : ∀ (Dl Dn S : Data),
      KB Dl Dn ∗ Last Dn ∗ (srvRetired ρ ∨ hkSavedRows γr k0 S) ∗ □ Hk S ⊢
        |={(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN}=> KB (if S = Dn then Dl else Dn) S ∗ Last S) :
    let Pk := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
    restartPrePubInv γr π bk ρ γst γs D A0 ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      □ (∀ S : Data, Pr (rbData bk.P S) -∗
          Pr (rbData bk.P S) ∗ ⌜metaIdx S = metaIdx D⌝ ∗
            ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S)) ⊢
    backend.CommitLCTest.cmtLastLawRLC bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk Pr KB Hk Last := by
  intro Pk
  iintro ⟨#Hi, #HcertD, #HA0, #Hpr⟩
  iunfold backend.CommitLCTest.cmtLastLawRLC
  iintro !> %Dl %Dn %S %X HK Hlast Ho HPr #Hh Hlc
  icases Hpr $$ %S HPr with ⟨HPr, %hmi, #Hil⟩
  imod restartPrePubInv_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs path hns
      hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk $$ [$Hi $Hlc $HcertD $HA0 $Hil $Ho]
    with ⟨Ho, Hrow⟩
  imod hStep Dl Dn S $$ [$HK $Hlast $Hrow $Hh] with ⟨HK, Hlast⟩
  imodintro
  iframe HK Hlast Ho HPr

/-- End-to-end test driving real Go `batchTx.commit` (`batchTx_commit_wp_proofG_crash_lc`)
for **both `stop = false` (normal) and `stop = true` (stop)** over `cmtInvKcHLC` installed with
`cmtLastLawRLC_restartPrePub` — requiring **ZERO later credits from the caller**! -/
theorem restart_interval2_commit_lc_normal_stop_test
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Commit.spec (GF := GF) (hG := hG))
    (hStats : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Stats.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (bk : mvcc.KBReal) (Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t db : Loc) (st : BSess)
    (stop : Bool) (n : Nat) (F : IProp GF)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (hArm : armStep bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk bk.γB.db.ns F st.S n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG G bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk b Pr ∗
        backend.CommitLCTest.cmtInvKcHLC bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk Pk Pr
          i0 KB IC Out gic gout γt Hk ∗
        bModeTag bk.γB (some i0) ∗ bF go!"batchTx" b ↦□ t ∗ btW bk.γB t st ∗
        ownDB db bk.γB.db st.C ∗ txDB st.tx bk.γB.db db ∗
        sync.ownRWMutex (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗
        dghostVar bk.γB.opn (DFrac.own (1 : Qp).half.half) false ∗
        (if stop then iprop(stopPay bk.γB ∗ F) else iprop(F ∗ cntLb bk.γB n)) ∗
        certKR bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk Pr F st.S Hk ∗
        fkRd bk.γB bk.P (st.S, ⟨∅, W64 0⟩) ∗
        ⌜st.pend = W64 0 → st.S = st.C⌝ }}
      (App (Val (btOf t @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTx.ty @!! go!"commit")) (Val #stop))
    {{ RET #(); sync.ownRWMutex (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗
        ((⌜st.pend = W64 0 ∧ stop = false⌝ ∗ btW bk.γB t st ∗ ownDB db bk.γB.db st.C ∗
            txDB st.tx bk.γB.db db ∗
            dghostVar bk.γB.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗
            cntLb bk.γB (n + 1) ∗ bSynced bk.γB st.S) ∨
         (⌜¬ (st.pend = W64 0 ∧ stop = false)⌝ ∗ ownDB db bk.γB.db st.S ∗ pendOf t ↦ W64 0 ∗
          ∃ tx' : Loc, txFOf t ↦ tx' ∗
            (if stop then iprop(bStopped bk.γB ∗ (∃ t, bModeTag bk.γB t ∗ stopOutM bk.γB t st.S) ∗ F)
             else iprop(ownWTx tx' bk.γB.db st.S st.S ∗ txDB tx' bk.γB.db db ∗
               dghostVar bk.γB.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗
               cntLb bk.γB (n + 1) ∗ bSynced bk.γB st.S)))) }} :=
  backend.CommitLCTest.batchTx_commit_wp_proofG_crash_lc hCommit hStats hSeconds hError hFatal hBegin
    G bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk Pk Pr Hk b t db st stop n F i0 KB hKBt IC Out gic gout γt hArm

end commit_lc_test

end Perennial.EtcdGrove.etcd_dist.Skel
