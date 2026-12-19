/-
Isolated end-to-end tests for `RestartCommitWireLinked` (kept separate from production):
1. `restart_wire_full_lifecycle_uTrue_test`: exercises the full `w := some lw` restart lifecycle
   from `restartWireInv_alloc` -> Option B `cmtInvLastR_alloc` (with `restartCommitLaw_wired_lc`) ->
   real `mvcc.New` (`mvccApi_New_wp_proofT`, `u = true` resumed compaction, `restartWireInv_handoff`) ->
   `restartWireInv_to_kvs` -> `restartWireInv_crPublish` (`□ restartPublished (some lw)` + split
   `lendHalf` shares).
2. `restart_wire_direct_access_test`: exercises `restartPrePubInv_obs_wired_lc` directly over
   unmodified `RestartInterval2Linked.restartPrePubInv ... (some lw)` + `restartPrePubInv_access`
   at Option B's `£ 1`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCommitWireLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api srvApi

section tests
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Isolated end-to-end `w := some lw` lifecycle test:
1. Allocates `restartWireInv` in Stage 0 (`restartWireInv_alloc`) with `dghostVar lw (1/4) none`.
2. Builds Option B's real `cmtLastLawRLC` (`restartCommitLaw_wired_lc`) and allocates the real
   backend commit invariant `cmtInvLastR` (`cmtInvLastR_alloc`) at `Pkh` (`rtMeta ... ∗ heldAt ...`),
   `srvPrI`, `wireKB`, `openSeedHkI`, and `savedLast`.
3. Runs real `mvcc.New` (`mvccApi_New_wp_proofT`) at **`u = true`** (`compactLockfree`) using
   `restartWireInv_handoff`.
4. Transitions Stage 1 -> Stage 2 (`restartWireInv_to_kvs`).
5. Transitions Stage 2 -> Published (`restartWireInv_crPublish`), yielding
   `□ restartPublished (some lw) γr bk ρ γs` and the split `lendHalf` (`1/4` + `1/4`) shares. -/
theorem restart_wire_full_lifecycle_uTrue_test [HasExt reflectExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ReceiptBoundLe GF (2 ^ 48)]
    (lg : Loc) (le : GoInterface) (cfg : StoreConfig) (bk : mvcc.KBReal)
    (c : DataNU) (γc γb ρ γt : GName) (tag : Option Nat) (i0 : Fs.Ino)
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (γs : KVSNames) (lw γil : GName) (q : Qp) (s : ApplyState)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pk : IProp GF)
    (γl : GName) (rd0 : GoFunc) (Ls : List w64) (A0 : List EntryModel) (D : backend.Data)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (hm : metaIs D π0.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0))
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A0)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A0) ∧
      txn.NoDupKeysPerRev (kvModel γr.kv A0))
    (hcbl : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hreach : mvcc.api.MvccReachable ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩)
    (hpi : mvcc.pendItems (kvModel γr.kv A0) [] = ∅)
    (he : s.eff = s.p) (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A0.length) :
    let π := futPhys π0 bk.γB
    let tag' := openTag tag (uint.nat (metaIdx D))
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        zapLoggerOrNil lg ∗
        mvcc.preNewImageWit bk D ∗
        dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) ∗
        dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        dbCertS c.γ tag D ∗
        srvRLogLb γr.raft A0 ∗
        srvRaftLogInv γr.raft ∗
        bootClosed γb ∗
        inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
        savedLast π0.q (uint.nat (metaIdx D)) D ∗
        cmtFresh bk.γB bk.P D ∗
        (▷ (inoCur bk.γB.db (1 : Qp).half.half i0 ∗ dbCrashKeep bk.γB.db i0 D D ∗ wireKB c γc γb ρ tag γA π lw q D D) ∨ ▷ (crashed ∗ token γt)) ∗
        mvccStorageForPre bk Pk (kvModel γr.kv A0) (crevOf γr.kv A0) true D ∗
        lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗
        lease.leaseOwn γl Ls ∅ ∗
        backend.plHook bk.γB func.nil ∗
        newServerStoreFreshA γs ∗
        (⌜crevOf γr.kv A0 = -1⌝ ∨ kvCmpPermit γr.kv (crevOf γr.kv A0)) ∗
        dghostVar γil (DFrac.own (1 : Qp).half) false ∗
        applyThreadQ (γA.withPh π) q s ∗
        bootEnded (γA.withPh π) ∗
        lastWriteHalf π.q π.m0.1 ∗
        £ 1 ∗ £ 1 }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.New)) (Val #lg))
        (Val #(storageVal (etcdStorage bk))))
        (Val #le)) (Val #cfg))
    {{ (ws : Loc), RET #(interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws);
        ∃ (γm : MvccName) (g_t : GName),
          cmtInvLastR bk.γB bk.P (mvccW bk.gx) Pk Pkh (srvPrI γr k0 π0.ls)
            (wireKB c γc γb ρ tag γA π lw q) γt (openSeedHkI γr k0 γA π0 bk.P bk.γB) ∗
          □ restartPublished (some lw) γr bk ρ γs ∗
          (∃ nm : SrvLate, latePub lw nm ∗
            ghostVar nm.γlend (1 : Qp).half.half false ∗
            ghostVar nm.γlend (1 : Qp).half.half false) ∗
          unbumpWit lw ∗ dghostVar γil DFrac.discard true ∗
          applyThreadQ (γA.withPh π) q s ∗
          ghostVar γs.cr (1 : Qp).half.half.half (crevOf γr.kv A0) ∗
          wStQ γs (1 : Qp).half.half.half (kvModel γr.kv A0) (crevOf γr.kv A0) ∗
          dghostVar π.ck (DFrac.own lpQ) (kvClaim γr.kv A0) ∗
          mvccOpen γm ∗
          mvccBackend γm TimerSlot.callerShare (etcdStorage bk) Pk ∗
          TimerSlot.observing γm bk g_t ∗
          backend.plHook bk.γB func.nil }} := by
  intro π tag' U Pkh
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  iintro %Φ ⟨#Hmvpkg, #Hbpkg, #Hsch, #Hzl, Hpre, Hck, Hlw1, Hlw2, #HcertD, #HA0, #Hraft, #Hcl, #Hinv,
      Hlast0, HfreshC, HinitC, Hfor, Hlrd, #Hle, Hro, Hlown, Hhook, HfreshS, #Hcp, Hgil, Hthr,
      #Hbe, HlastW, Hlc1, Hlc2⟩ HΦ
  -- Step 1: Allocate `restartWireInv` at `w := some lw`
  iapply fupd_wp
  imod restartWireInv_alloc γr π bk ρ γs D A0 lw ⊤ $$ [$Hpre $Hck $Hlw1] with ⟨%γst, #Hwi, Hst0⟩
  -- Step 2: Build Option B's real `cmtLastLawRLC` and allocate `cmtInvLastR`
  ihave #Hlaw := restartCommitLaw_wired_lc mvccApi_persistent_law_holds mvccApi_mvccState_reachable_law_holds
      c γc γb ρ tag γr k0 γA π0 bk γst γs lw γil q Ir Q path hns hP hbp hp hclaim hc hpin A0 D
      hm hA0len hDclm hStOk $$ [$Hwi $HcertD $HA0 $Hraft $Hcl $Hinv]
  imod fupd_mask_subseteq (E1 := ⊤) (E2 := ⊤ \ ↑(bN.@"rec")) (by exact CoPset.subseteq_top) with Hmask
  imod cmtInvLastR_alloc bk.γB bk.P (mvccW bk.gx) Pk Pkh (srvPrI γr k0 π0.ls) i0
      (wireKB c γc γb ρ tag γA π lw q) γt (openSeedHkI γr k0 γA π0 bk.P bk.γB) D
      $$ [Hlast0 HfreshC HinitC] with #HcmtInv
  · isplitr [HfreshC HinitC]
    · iexists savedLast π0.q (uint.nat (metaIdx D))
      isplitr; · ipureintro; intro _; infer_instance
      isplitl [Hlast0]; · iexact Hlast0
      iExactEq Hlaw; rfl
    · iframe HfreshC HinitC
  imod Hmask with -
  imodintro
  -- Step 3: Run real `mvcc.New` (`u = true`) with `restartWireInv_handoff`
  iapply wp_fupd
  ihave Hhandoff := restartWireInv_handoff γr π bk ρ γst γs D A0 lw $$ [$Hwi $Hst0]
  wp_apply +noauto (mvccApi_New_wp_proofT lg le cfg bk D Pk γl rd0
      ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩ true Ls (DFrac.own (1 : Qp).half) func.nil
      iprop(True) Pk iprop(True) iprop(True) iprop(True) (⊤ \ ↑restartPrePubN)
      (fun γm r_t => dghostVar γst (DFrac.own (1 : Qp).half) (some (some (γm, r_t)) : PrePubPhase)))
    $$ [Hfor Hlrd Hro Hlown Hhook Hhandoff]
    as %ws ⟨%γm, %r_t, %g_t, %Hγl, #HisKV, Hopn, HmB, Hobs, Hst1, #Hret, Hrds, HrevL, Hrdat,
      Hlown, #Hrc, Hupost⟩
  · iframe Hzl Hfor Hlrd Hle Hro Hlown Hhandoff
    isplitr; · ipureintro; exact ⟨hcbl, hreach, rfl⟩
    isplitr; · ipureintro; intro it lid hl; rw [hpi] at hl; simp at hl
    simp only [↓reduceIte]
    rw [etcdStorage_hook, etcdStorage_req]
    iframe Hhook
    isplitr; · ipureintro; trivial
    isplitr; · itrivial
    isplitr
    · iunfold mvcc.api.hookRun; simp only [↓reduceIte]; iintro ⟨H, -⟩; imodintro; iexact H
    isplitr; · iintro H; imodintro; iframe H
    isplitr; · itrivial
    ileft; iintro !> -; itrivial
  icases Hupost with ⟨Hhook', -, -⟩
  isimp only [etcdStorage_hook] at Hhook'
  -- Step 4: Stage 1 -> Stage 2 (`restartWireInv_to_kvs`)
  imod restartWireInv_to_kvs mvccApi_persistent_law_holds γr π bk ρ γst γs D A0 lw
      (interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws) γm Pk r_t g_t h0 hk
      $$ [$Hwi $Hlc1 $Hst1 $HisKV $HfreshS $HA0 $Hcp $Hrc $Hret]
    with ⟨Hst2, HkvS, #Htm, HwSt, HcrOwn, HretW⟩
  -- Step 5: Stage 2 -> Published (`restartWireInv_crPublish`)
  ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh π) TRow.triv (crLink γr lw k0 γil)) $$ []
  · iExactEq Hinv; rfl
  imod restartWireInv_crPublish mvccApi_persistent_law_holds γr (γA.withPh π) bk ρ γst γs D A0 lw
      q TRow.triv k0 γil s hz he hA
      $$ [$Hwi $Hlc2 $Hst2 $Hinv' $Hlw2 $Hgil $Hthr $Hbe $HA0 $HlastW $HcrOwn]
    with ⟨#HpubW, Hlend2, Hunb, #HgilD, Hthr, HcrOut, HwOut, HckOut⟩
  imodintro
  iapply HΦ
  iexists γm, g_t
  iframe HcmtInv HpubW Hlend2 Hunb HgilD Hthr HcrOut HwOut HckOut Hopn HmB Hobs Hhook'

/-- Isolated test exercising `restartPrePubInv_obs_wired_lc` directly over unmodified
`RestartInterval2Linked.restartPrePubInv ... (some lw)` (`restartPrePubInv_access` at Option B's `£ 1`,
branching before needing `metaIdx S = metaIdx D`). -/
theorem restart_wire_direct_access_test [HasExt reflectExt]
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName) (γs : KVSNames)
    (lw γil : GName) (q : Qp) (Ir : IProp GF) (Q : w64 → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D S : Data) (X : VData)
    (hm : metaIs D π.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0))
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    let E := (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN
    let G := iprop(
      (dghostVar π.wr (DFrac.own 1) false ∗
        ghostVar π.mt (1 : Qp).half.half π.m0.1 ∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false) ∨
      (ghostVar γA.cur q π ∗
        (dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∨
          (□ restartPublished (some lw) γr bk ρ γs ∗
            ∃ nm : SrvLate, latePub lw nm ∗ ghostVar nm.γlend (1 : Qp).half.half false))))
    restartPrePubInv γr π bk ρ γst γs D A0 (some lw) ∗
      (£ 1 : IProp GF) ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      srvRaftLogInv γr.raft ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      G ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ⊢
    |={E}=>
      G ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) :=
  restartPrePubInv_obs_wired_lc mvccApi_persistent_law_holds mvccApi_mvccState_reachable_law_holds
    c γr k0 tag tag' γA π bk ρ γst γs lw γil q Ir Q path hns hP hbp hclaim hc hpin A0 D S X
    hm hA0len hDclm hStOk hi0

/-- Isolated end-to-end test for **Branch A (recovery close/retire)** of the flat 4-arm
`restartOpenGateInv`:
`restartOpenGateInv_alloc` (`lw 1/8`) -> `restartOpenGateInv_beginClose` (releases `γpre = true`
so `bo.Close()` can run) -> `restartOpenGateInv_retire` (with `srvRetired ρ0` -> reclaims the exact
`dghostVar lw (1/8) none` share for the winning recovery open). -/
theorem restart_open_gate_recovery_test
    (γr : ReadNames) (γA : ApplyNames) (π0 : ApplyPhys) (γB : BNames) (P : BParams)
    (gx ρ γpre γcl lw : GName) (D : Data) (A0 : List EntryModel) :
    dghostVar (GF := GF) γpre (DFrac.own (1 : Qp).half) false ∗
      dghostVar γpre (DFrac.own (1 : Qp).half) false ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) (none : GateRel) ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) (none : GateRel) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
      bViewC γB 1 (sData P D) true ∗ fkCl γB P D ∗
      dghostVar (futPhys π0 γB).ck (DFrac.own (1 : Qp).half.half) (claimOfP P D) ∗
      srvRetired ρ ={⊤}=∗
    dghostVar γpre DFrac.discard true ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) := by
  iintro ⟨Hpre1, Hpre2, Hcl1, Hcl2, Hlw8, Hbv, Hfk, Hck, #Hret⟩
  imod restartOpenGateInv_alloc γr γA π0 γB P gx ρ γpre γcl lw D A0 ⊤ $$ [$Hpre1 $Hcl1 $Hlw8] with #Hgate
  imod restartOpenGateInv_beginClose γr γA π0 γB P gx ρ γpre γcl lw D A0 ⊤ (CoPset.subseteq_top)
    $$ [$Hgate $Hpre2 $Hcl2 $Hbv $Hfk $Hck] with ⟨#HpreDisc, Hcl2⟩
  imod restartOpenGateInv_retire γr γA π0 γB P gx ρ γpre γcl lw D A0 ⊤ (CoPset.subseteq_top)
    $$ [$Hgate $Hcl2 $Hret] with Hlw8
  imodintro; iframe HpreDisc Hlw8

/-- Isolated end-to-end test for **Branch B (selected open -> release -> `mvcc.New` `u = true` ->
`to_kvs` -> `crPublish` -> post-publication `restartLendInv_retire_postPub_lendRead` -> `lendHalf` for
`crSwap`)** of the flat 4-arm `restartOpenGateInv` + timeless `restartLendInv`. -/
theorem restart_open_gate_selected_uTrue_test [HasExt reflectExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ReceiptBoundLe GF (2 ^ 48)]
    (lg : Loc) (le : GoInterface) (cfg : StoreConfig) (bk : mvcc.KBReal)
    (c : DataNU) (γc γb ρ γt : GName) (tag : Option Nat) (i0 : Fs.Ino)
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (γs : KVSNames) (γpre γcl lw γil : GName) (q : Qp) (s : ApplyState)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pk : IProp GF)
    (γl : GName) (rd0 : GoFunc) (Ls : List w64) (A0 : List EntryModel) (D : backend.Data)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (hm : metaIs D π0.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0))
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A0)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A0) ∧
      txn.NoDupKeysPerRev (kvModel γr.kv A0))
    (hcbl : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hreach : mvcc.api.MvccReachable ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩)
    (hpi : mvcc.pendItems (kvModel γr.kv A0) [] = ∅)
    (he : s.eff = s.p) (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A0.length) :
    let π := futPhys π0 bk.γB
    let tag' := openTag tag (uint.nat (metaIdx D))
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        zapLoggerOrNil lg ∗
        dghostVar γpre (DFrac.own 1) false ∗
        dghostVar γcl (DFrac.own 1) (none : GateRel) ∗
        dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
        mvcc.preNewImageWit bk D ∗
        dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) ∗
        dbCertS c.γ tag D ∗
        srvRLogLb γr.raft A0 ∗
        srvRaftLogInv γr.raft ∗
        bootClosed γb ∗
        inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
        savedLast π0.q (uint.nat (metaIdx D)) D ∗
        cmtFresh bk.γB bk.P D ∗
        (▷ (inoCur bk.γB.db (1 : Qp).half.half i0 ∗ dbCrashKeep bk.γB.db i0 D D ∗ restartPendingKB c γc γb ρ tag γA π q D D) ∨ ▷ (crashed ∗ token γt)) ∗
        mvccStorageForPre bk Pk (kvModel γr.kv A0) (crevOf γr.kv A0) true D ∗
        lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗
        lease.leaseOwn γl Ls ∅ ∗
        backend.plHook bk.γB func.nil ∗
        newServerStoreFreshA γs ∗
        (⌜crevOf γr.kv A0 = -1⌝ ∨ kvCmpPermit γr.kv (crevOf γr.kv A0)) ∗
        dghostVar γil (DFrac.own (1 : Qp).half) false ∗
        applyThreadQ (γA.withPh π) q s ∗
        bootEnded (γA.withPh π) ∗
        lastWriteHalf π.q π.m0.1 ∗
        £ 1 ∗ £ 1 ∗ £ 1 }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.New)) (Val #lg))
        (Val #(storageVal (etcdStorage bk))))
        (Val #le)) (Val #cfg))
    {{ (ws : Loc), RET #(interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws);
        ∃ (γm : MvccName) (g_t : GName),
          cmtInvLastR bk.γB bk.P (mvccW bk.gx) Pk Pkh (srvPrI γr k0 π0.ls)
            (restartPendingKB c γc γb ρ tag γA π q) γt
            (fun S => iprop(openSeedHkI γr k0 γA π0 bk.P bk.γB S ∗ restartPreGate bk.P D γpre S)) ∗
          dghostVar γpre DFrac.discard true ∗
          □ restartPublished (some lw) γr bk ρ γs ∗
          (srvRetired ρ ={⊤}=∗ lendHalf lw false) ∗
          unbumpWit lw ∗ dghostVar γil DFrac.discard true ∗
          applyThreadQ (γA.withPh π) q s ∗
          ghostVar γs.cr (1 : Qp).half.half.half (crevOf γr.kv A0) ∗
          wStQ γs (1 : Qp).half.half.half (kvModel γr.kv A0) (crevOf γr.kv A0) ∗
          dghostVar π.ck (DFrac.own lpQ) (kvClaim γr.kv A0) ∗
          mvccOpen γm ∗
          mvccBackend γm TimerSlot.callerShare (etcdStorage bk) Pk ∗
          TimerSlot.observing γm bk g_t ∗
          (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
            srvRetired ρ -∗ TimerSlot.observing γm bk g_t ={N}=∗
            mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) ∗
          backend.plHook bk.γB func.nil }} := by
  intro π tag' U Pkh
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  iintro %Φ ⟨#Hmvpkg, #Hbpkg, #Hsch, #Hzl, HpreFull, HclFull, HlwHalf, Hpre, Hck, #HcertD, #HA0, #Hraft, #Hcl, #Hinv,
      Hlast0, HfreshC, HinitC, Hfor, Hlrd, #Hle, Hro, Hlown, Hhook, HfreshS, #Hcp, Hgil, Hthr,
      #Hbe, HlastW, Hlc0, Hlc1, Hlc2⟩ HΦ
  -- Split `γpre`, `γcl` into halves, and `lw (1/2)` into four `1/8` shares
  iapply fupd_wp
  icases dghostVar_halves γpre false $$ HpreFull with ⟨Hpre1, Hpre2⟩
  icases dghostVar_halves γcl (none : GateRel) $$ HclFull with ⟨Hcl1, Hcl2⟩
  have hsp1 := dghostVar_split (GF := GF) lw (none : Option SrvLate)
    (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)
  rw [DFrac.op_own, Qp.half_add_half] at hsp1
  icases hsp1 $$ HlwHalf with ⟨HlwA, HlwB⟩
  have hsp2 := dghostVar_split (GF := GF) lw (none : Option SrvLate)
    (DFrac.own (1 : Qp).half.half.half) (DFrac.own (1 : Qp).half.half.half)
  rw [DFrac.op_own, Qp.half_add_half] at hsp2
  icases hsp2 $$ HlwA with ⟨Hlw1, Hlw2⟩
  icases hsp2 $$ HlwB with ⟨Hlw3, Hlw4⟩
  -- Step 1: Allocate `restartOpenGateInv` (Arm 0) + Option B `cmtInvLastR` at `restartGate_commitLaw_rt_lc`
  imod restartOpenGateInv_alloc γr γA π0 bk.γB bk.P bk.gx ρ γpre γcl lw D A0 ⊤ $$ [$Hpre1 $Hcl1 $Hlw1] with #Hgate
  ihave #Hlaw := restartGate_commitLaw_rt_lc mvccApi_persistent_law_holds mvccApi_mvccState_reachable_law_holds
      c γc γb ρ tag γr k0 γA π0 bk γpre γcl lw γil q Ir Q path hns hP hbp hp hclaim hc hpin A0 D
      hm hA0len hDclm hStOk $$ [$Hgate $HcertD $HA0 $Hraft $Hcl $Hinv]
  imod fupd_mask_subseteq (E1 := ⊤) (E2 := ⊤ \ ↑(bN.@"rec")) (by exact CoPset.subseteq_top) with Hmask
  imod cmtInvLastR_alloc bk.γB bk.P (mvccW bk.gx) Pk Pkh (srvPrI γr k0 π0.ls) i0
      (restartPendingKB c γc γb ρ tag γA π q) γt
      (fun S => iprop(openSeedHkI γr k0 γA π0 bk.P bk.γB S ∗ restartPreGate bk.P D γpre S)) D
      $$ [Hlast0 HfreshC HinitC] with #HcmtInv
  · isplitr [HfreshC HinitC]
    · iexists savedLast π0.q (uint.nat (metaIdx D))
      isplitr; · ipureintro; intro _; infer_instance
      isplitl [Hlast0]; · iexact Hlast0
      iExactEq Hlaw; rfl
    · iframe HfreshC HinitC
  imod Hmask with -
  -- Step 2: Release Interval 1A gate (`restartOpenGateInv_release` -> Arm 3 + timeless `restartLendInv`)
  imod restartOpenGateInv_release γr γA π0 bk ρ γpre γcl lw γs D A0 ⊤ (CoPset.subseteq_top)
    $$ [$Hgate $Hpre2 $Hcl2 $Hpre $Hck $Hlw2 $Hlw3] with ⟨%γst, %γret, #HpreDisc, #HclDisc, #Hlend, Hst0, Htok⟩
  imodintro
  -- Step 3: Run real `mvcc.New` (`u = true`) with `restartOpenGateInv_handoff`
  iapply wp_fupd
  ihave Hhandoff := restartOpenGateInv_handoff γr γA π0 bk ρ γpre γcl γst γret lw γs D A0
    $$ [$Hgate $Hlc0 $HclDisc $Hst0]
  wp_apply +noauto (mvccApi_New_wp_proofT lg le cfg bk D Pk γl rd0
      ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩ true Ls (DFrac.own (1 : Qp).half) func.nil
      iprop(True) Pk iprop(True) iprop(True) iprop(True) (⊤ \ ↑restartPrePubN)
      (fun γm r_t => dghostVar γst (DFrac.own (1 : Qp).half) (some (some (γm, r_t)) : PrePubPhase)))
    $$ [Hfor Hlrd Hro Hlown Hhook Hhandoff]
    as %ws ⟨%γm, %r_t, %g_t, %Hγl, #HisKV, Hopn, HmB, Hobs, Hst1, #Hret, Hrds, HrevL, Hrdat,
      Hlown, #Hrc, Hupost⟩
  · iframe Hzl Hfor Hlrd Hle Hro Hlown Hhandoff
    isplitr; · ipureintro; exact ⟨hcbl, hreach, rfl⟩
    isplitr; · ipureintro; intro it lid hl; rw [hpi] at hl; simp at hl
    simp only [↓reduceIte]
    rw [etcdStorage_hook, etcdStorage_req]
    iframe Hhook
    isplitr; · ipureintro; trivial
    isplitr; · itrivial
    isplitr
    · iunfold mvcc.api.hookRun; simp only [↓reduceIte]; iintro ⟨H, -⟩; imodintro; iexact H
    isplitr; · iintro H; imodintro; iframe H
    isplitr; · itrivial
    ileft; iintro !> -; itrivial
  icases Hupost with ⟨Hhook', -, -⟩
  isimp only [etcdStorage_hook] at Hhook'
  -- Step 4: Stage 1 -> Stage 2 (`restartOpenGateInv_to_kvs`)
  imod restartOpenGateInv_to_kvs mvccApi_persistent_law_holds γr γA π0 bk ρ γpre γcl γst γret lw γs D A0
      (interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws) γm Pk r_t g_t h0 hk
      $$ [$Hgate $Hlc1 $HclDisc $Hst1 $HisKV $HfreshS $HA0 $Hcp $Hrc $Hret]
    with ⟨Hst2, HkvS, #Htm, HwSt, HcrOwn, HretW⟩
  -- Step 5: Stage 2 -> Published (`restartOpenGateInv_crPublish`, consuming `lastWriteHalf` + `lw4`)
  ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh π) TRow.triv (crLink γr lw k0 γil)) $$ []
  · iExactEq Hinv; rfl
  ihave #Hlend' : restartLendInv (GF := GF) (γA.withPh π) ρ γret lw $$ []
  · iExactEq Hlend; rfl
  ihave #Hgate' : restartOpenGateInv (GF := GF) γr (γA.withPh π) π0 bk.γB bk.P bk.gx ρ γpre γcl lw D A0 $$ []
  · iExactEq Hgate; rfl
  imod restartOpenGateInv_crPublish mvccApi_persistent_law_holds γr (γA.withPh π) π0 bk ρ γpre γcl γst γret lw γs D A0
      q TRow.triv k0 γil s hz he hA rfl
      $$ [$Hgate' $Hlend' $Hlc2 $HclDisc $Hst2 $Htok $Hinv' $Hlw4 $Hgil $Hthr $Hbe $HA0 $HlastW $HcrOwn]
    with ⟨#HpubW, ⟨%nm, #Hlp, Hgl1⟩, Htok, Hunb, #HgilD, Hthr, HcrOut, HwOut, HckOut⟩
  -- Step 6: Package `srvRetired ρ ={⊤}=∗ lendHalf lw false` (combining `restartLendInv_retire_postPub_lendRead`
  -- with the apply thread's quarter `Hgl1`, verifying full `crSwap` retirement compatibility!)
  imodintro
  iapply HΦ
  iexists γm, g_t
  iframe HcmtInv HpreDisc HpubW Hunb HgilD Hthr HcrOut HwOut HckOut Hopn HmB Hobs HretW Hhook'
  iintro #Hretρ
  imod restartLendInv_retire_postPub_lendRead (γA.withPh π) ρ γret lw nm ⊤ (CoPset.subseteq_top)
    $$ [$Hlend' $Htok $Hretρ $Hlp] with Hlr
  iunfold lendRead at Hlr
  icases Hlr with ⟨%nm', #Hlp', Hgl2⟩
  ihave %hnm : ⌜nm' = nm⌝ $$ []
  · ihave #H1 := Hlp; ihave #H2 := Hlp'
    iunfold latePub at H1 H2
    icases dghostVar_agree lw (some nm') _ (some nm) _ $$ H2 H1 with %h
    ipureintro; cases h; rfl
  subst hnm
  imodintro
  iapply lendHalf_of_quarters lw nm' $$ [$Hlp $Hgl1 $Hgl2]

end tests

end Perennial.EtcdGrove.etcd_dist.Skel
