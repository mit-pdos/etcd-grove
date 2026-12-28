/-
I-B, I-L, I-F. **Interval 2 restart handoff and `u = true` end-to-end verification** (#92 7705340581):
* `mvccApi_New_wp_proofT`: links the additive timer-handoff `mvcc.api.New.specT`
  (`compactLockfree.wp_proofQ` -> `NewStore.wp_proofT` -> `newWatchableStore.wp_proofT` ->
  `mvccNew.wp_proofT` -> `New.wp_proofT`) to the real `mvcc.Link` and `backend.Link` proofs.
* `obsInX_pendingWriter_hkSavedRows`: Interval 2B restart producer (from `NewStore`'s
  `writerReg_allocP` / `writerInv` allocation, across `u = true` `compactLockfree`, through
  `newWatchableStore`, `mvcc.New`, and `mvcc.api.New` return up to `restartStore_holds`):
  calls `TimerSlot.readRule` directly on `obsInX` at `(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN` with zero
  later credits to produce `hkSavedRows γr k0 S`.
* `restartPending_to_snapshotRow`: exact Interval 2B -> Interval 3 handoff at `restartStore_holds`,
  allocating `kvStoreInv` and `□ SnapshotRow.timer γm bk ρ` from the `TimerSlot` created inside
  `NewStore`, returning `wSt`, `crOwn`, and the `SnapshotRow.timer` retirement wand (feeding
  directly into `obsInX_postNewPrePub_hkSavedRows`).
* `restartPrePubInv` (`_alloc`, `_handoff`, `_to_kvs`, `_obsInX_hkSavedRows`): unified 3-stage
  pre-publication restart timer invariant covering Interval 1 + 2A (`preNewImageWit`), Interval 2B
  (pending-writer `TimerSlot` + `mvccState` across `u = true` `hCLF`), and Interval 3 (`kvStoreInv`
  + `SnapshotRow.timer`). Stage 0 needs 0 later credits; Stage 1/2 strip `▷` from post-open `inv`
  handles using `£ 1`.
* `restart_interval2_uTrue_test`: end-to-end `u = true` test executing `mvcc.New` via
  `mvccApi_New_wp_proofT` with `restartPrePubInv_handoff` and transitioning into Stage 2.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewTimer.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPrePubCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api srvApi

/-! ### 1. Interval 2B producer (`obsInX_pendingWriter_hkSavedRows`) and Interval 2B -> 3 handoff -/

section producers
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Mask helper: any top-level namespace distinct from `etcdBackendDb` and `backend` lies in
`(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN`. -/
private theorem top_ns_in_cmt_mask (bk : mvcc.KBReal) (path : GoString)
    (hns : bk.γB.db.ns = dbNs path) (s : String)
    (h1 : s ≠ "etcdBackendDb") (h2 : s ≠ "backend") :
    (↑(nroot .@ s) : CoPset) ⊆ (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN := by
  intro p hp
  rw [hns]
  have hd1 : (↑(nroot .@ s) : CoPset) ## ↑(dbNs path) :=
    ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot h1)
  have hd2 : (↑(nroot .@ s) : CoPset) ## ↑cmtN :=
    ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot h2)
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
    fun e => hd1 p ⟨hp, e⟩⟩, fun e => hd2 p ⟨hp, e⟩⟩

/-- I-B, I-L. **Interval 2B restart producer of `hkSavedRows γr k0 S`** (from `NewStore`'s
`writerReg_allocP` / `writerInv` allocation, across `u = true` `compactLockfree` while `lateW` is
pending OR registered, through `newWatchableStore`, `mvcc.New`, and `mvcc.api.New` return up to
`restartStore_holds`): calls `TimerSlot.readRule` directly on `obsInX` at mask `E` (`↑mvccN ⊆ E`)
with **zero later credits**, returning all linear resources and `obsInX` unchanged. -/
theorem obsInX_pendingWriter_hkSavedRows
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (E : CoPset) (hm : (↑mvcc.api.mvccN : CoPset) ⊆ E)
    (hP : ciKeys bk.P)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩)
    (γm : mvcc.api.MvccName) (r_t : GName)
    (A0 : List EntryModel) (D S : Data) (X : VData) (qk : Qp)
    (hmi : metaIdx S = metaIdx D) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0)) :
    let Pk := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
    □ TimerSlot.readRule γm bk r_t ∗
      TimerSlot.live r_t ∗
      mvccState γm ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩ ∗
      srvRLogLb γr.raft A0 ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      dghostVar π.ck (DFrac.own qk) (kvClaim γr.kv A0) ∗
      obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X ⊢
    |={E}=>
      TimerSlot.live r_t ∗
      mvccState γm ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩ ∗
      dghostVar π.ck (DFrac.own qk) (kvClaim γr.kv A0) ∗
      obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X ∗
      hkSavedRows γr k0 S := by
  intro Pk
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  iintro ⟨#Hread, Hlive, Hst, #HA0, #Hil, Hck, Ho⟩
  iunfold TimerSlot.readRule at Hread
  imod Hread $$ %(⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩ : MvccState) %Pk %S %X %E %hm
      [$Hlive $Hst $Ho] with ⟨⟨%u, #HmvS⟩, Hlive, Hst, Ho⟩
  have hrt := obs_rtMeta (GF := GF) c.cl tag' (γA.withPh π) π bk.γB bk.P hP (mvcc.api.mvccW bk.gx)
    iprop(True) (fun _ => iprop(True)) S X
  icases hrt.1 $$ Ho with ⟨Ho, #Hds⟩
  icases obsInX_metaClaim c.cl γA π bk hP iprop(True) (fun _ => iprop(True)) S X (kvClaim γr.kv A0) qk
      $$ [Ho Hck] with ⟨Ho, Hck, ⟨%hmetaS, %hclmS⟩⟩
  · iframe Ho Hck
  icases obsInX_ciPair c.cl γA π bk.γB bk.P hP (mvcc.api.mvccW bk.gx)
      iprop(True) (fun _ => iprop(True)) S X $$ Ho with ⟨Ho, #Hpair⟩
  ihave Ho : obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X $$ [Ho]
  · iapply hrt.2; iframe Ho Hds
  have hlenS : uint.nat (metaIdx S) = A0.length := by rw [hmi]; exact hA0len
  ihave %hzero : ⌜A0 = [] → restImgI γr k0 A0 S⌝ $$ []
  · by_cases hA0nil : A0 = []
    · have hmS0 : uint.nat (metaIdx S) = 0 := by rw [hlenS, hA0nil]; rfl
      ihave %hr0 := ilCertI_zero_restImgI γr k0 (uint.nat (metaIdx D)) bk S hz hmS0 $$ Hil
      ipureintro; intro _; subst hA0nil; exact hr0
    · ipureintro; intro h; exact absurd h hA0nil
  imodintro
  iframe Hlive Hst Hck Ho
  iunfold hkSavedRows
  isplitr
  · iexists A0, u
    iframe HA0 HmvS
    ipureintro; exact ⟨hlenS, hzero, hmetaS, hStOk, hclmS⟩
  · rw [hcl]
    icases Hpair with (%hzS | #HpS)
    · ileft; ipureintro; exact hzS
    · iright; iexact HpS

/-- Mask-generalized `restartStore_holds` at any mask `E` (`inv_alloc` works at any `E`). -/
theorem restartStore_holds_at [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF)) (E : CoPset)
    (kv : GoInterface) (γ : MvccName) (γr : ReadNames) (γs : KVSNames)
    (A : List EntryModel) (c : Int)
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A) ∧
      txn.NoDupKeysPerRev (kvModel γr.kv A)) (hc : c = crevOf γr.kv A) :
    isMvcc (GF := GF) kv γ ∗ mvccState γ (stAt (kvModel γr.kv A) c) ∗ newServerStoreFreshA γs ∗
      srvRLogLb γr.raft A ∗ (⌜c = -1⌝ ∨ kvCmpPermit γr.kv c) ∗ ⧖ (mvcc.logCh (kvModel γr.kv A))
      ={E}=∗ kvStoreInv kv γ γr false γs ∗ wSt γs (kvModel γr.kv A) c ∗ crOwn γs c := by
  haveI := Hp.1 kv γ
  rw [kvStoreInv_eq]
  iintro ⟨#Hm, Hs, Hf, #Hlb, #Hcp, #Hr⟩
  iunfold newServerStoreFreshA at Hf
  icases Hf with ⟨Hst, Hcr, Hsl, Hnl⟩
  imod (ghostVar_update (kvModel γr.kv A, (none : Option (List mvcc.Change))) γs.st _) $$ Hst with Hst
  imod (ghostVar_update c γs.cr _) $$ Hcr with Hcr
  imod (monoListAuthOwn_update (kvModel γr.kv A) h0) $$ Hsl with ⟨Hsl, -⟩
  imod (monoListAuthOwn_update (kvModel γr.kv A) h0) $$ Hnl with ⟨Hnl, -⟩
  ihave ⟨Hst, Hw1⟩ := (ghostVar_split_half γs.st 1 _).1 $$ Hst
  ihave ⟨Hcr, Hq⟩ := (ghostVar_split_half γs.cr 1 _).1 $$ Hcr
  ihave ⟨Hw2, Hc⟩ := (ghostVar_split_half γs.cr (1 : Qp).half _).1 $$ Hq
  ihave #Hnx : kvNx γr (kvModel γr.kv A) $$ []
  · iunfold kvNx; iexists A; iframe Hlb; ipureintro; exact ⟨rfl, hk⟩
  imod inv_alloc kvsN E iprop(∃ σ : MvccState, mvccState γ σ ∗
    ghostVar γs.st (1 : Qp).half (σ.log, σ.pending) ∗ ghostVar γs.cr (1 : Qp).half σ.crev ∗
    monoListAuthOwn γs.slog 1 σ.log ∗ monoListAuthOwn γs.nlog 1 σ.notifiedLog ∗
    kvNx γr σ.log ∗ kvNx γr σ.notifiedLog ∗ ⧖ (mvcc.logCh σ.notifiedLog) ∗ crevOk γr σ.crev)
    $$ [Hs Hst Hcr Hsl Hnl] with #Hinv
  · inext
    iexists (stAt (kvModel γr.kv A) c)
    simp only [show (stAt (kvModel γr.kv A) c).log = kvModel γr.kv A from rfl,
      show (stAt (kvModel γr.kv A) c).crev = c from rfl,
      show (stAt (kvModel γr.kv A) c).pending = none from rfl,
      show (stAt (kvModel γr.kv A) c).notifiedLog = kvModel γr.kv A from rfl]
    iframe Hs Hst Hcr Hsl Hnl Hnx Hr
    iunfold crevOk
    iapply kvCpAt_of_log γr A c (by intro _; rw [hc]; exact Int.le_refl _) $$ [Hcp Hlb]
    iunfold kvCpOk
    iframe Hlb Hcp
  imodintro
  iunfold kvStoreInvG; iunfold wSt; iunfold wStQ; iunfold crOwn
  iframe Hm Hinv Hw1 Hw2 Hc

/-- I-B, I-L. **Interval 2B -> Interval 3 handoff at `restartStore_holds`**: takes the pending-writer
`TimerSlot` `(r_t, g_t)` and `mvccState` created inside `NewStore`, allocates `kvStoreInv` and
`□ SnapshotRow.timer γm bk ρ`, and returns `wSt`, `crOwn`, and the exact `SnapshotRow.timer`
retirement wand (recovering `mvccBackend γm quarter` upon `srvRetired ρ`). -/
theorem restartPending_to_snapshotRow [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF)) (E : CoPset)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (γs : KVSNames)
    (bk : mvcc.KBReal) (Pk : IProp GF) (ρ r_t g_t : GName)
    (A : List EntryModel) (c : Int)
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A) ∧
      txn.NoDupKeysPerRev (kvModel γr.kv A)) (hc : c = crevOf γr.kv A) :
    isMvcc (GF := GF) kv γm ∗
      mvccState γm ⟨kvModel γr.kv A, c, none⟩ ∗
      newServerStoreFreshA γs ∗
      srvRLogLb γr.raft A ∗
      (⌜c = -1⌝ ∨ kvCmpPermit γr.kv c) ∗
      ⧖ (mvcc.logCh (kvModel γr.kv A)) ∗
      TimerSlot.live r_t ∗
      □ TimerSlot.readRule γm bk r_t ∗
      □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗
          TimerSlot.live r_t -∗ TimerSlot.observing γm bk g_t ={N}=∗
          mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) ={E}=∗
    kvStoreInv kv γm γr false γs ∗
      □ SnapshotRow.timer γm bk ρ ∗
      wSt γs (kvModel γr.kv A) c ∗
      crOwn γs c ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
          srvRetired ρ -∗ TimerSlot.observing γm bk g_t ={N}=∗
          mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) := by
  haveI := Hp.1 kv γm
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  iintro ⟨#Hmv, Hst, Hf, #Hlb, #Hcp, #Hrc, Hlive, #Hread, #Hret⟩
  imod restartStore_holds_at Hp E kv γm γr γs A c h0 hk hc $$ [$Hmv Hst $Hf $Hlb $Hcp $Hrc]
    with ⟨#HkvS, Hw, Hcr⟩
  · iExactEq Hst; rfl
  imod (token_alloc (GF := GF)) with ⟨%t, Ht⟩
  imod inv_alloc SnapshotRow.timerN E iprop(TimerSlot.live r_t ∨ srvRetired ρ ∗ token t)
    $$ [Hlive] with #Hi
  · inext; ileft; iexact Hlive
  imodintro
  iframe HkvS Hw Hcr
  isplitr
  · iintro !>; iunfold SnapshotRow.timer; iexists r_t, t; iframe Hread Hi
  · iintro %N %hn %hm #Hretired Hobs
    imod inv_acc hn $$ Hi with ⟨Hr, Hclose⟩
    imod Hr with (Hr | ⟨-, Ht'⟩)
    · imod Hclose $$ [Ht] with -
      · inext; iright; iframe Hretired Ht
      iapply Hret $$ %N %hm Hr Hobs
    · iexfalso; icases token_exclusive t $$ Ht Ht' with ⟨⟩

/-! ### 3. Unified 3-stage pre-publication restart timer invariant (`restartPrePubInv`) -/

abbrev restartPrePubN : Namespace := nroot .@ "server_restart_prepub"

/-- Phase tag for `restartPrePubInv`:
* `none`: Stage 0 (Interval 1 + 2A, `preNewImageWit bk D`)
* `some (some (γm, r_t))`: Stage 1 (Interval 2B, pending-writer `TimerSlot` pinned at `(γm, r_t)`)
* `some none`: Stage 2 (Interval 3, `kvStoreInv` + `SnapshotRow.timer`). -/
abbrev PrePubPhase := Option (Option (MvccName × GName))

def restartPrePubBody (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) : IProp GF :=
  iprop(
    (dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) ∗
      mvcc.preNewImageWit bk D ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0)) ∨
    (∃ (γm : MvccName) (r_t : GName),
      dghostVar γst (DFrac.own (1 : Qp).half) (some (some (γm, r_t)) : PrePubPhase) ∗
      □ TimerSlot.readRule γm bk r_t ∗
      TimerSlot.live r_t ∗
      mvccState γm ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩ ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0)) ∨
    (dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      ∃ (kv : GoInterface) (γm : MvccName),
        kvStoreInv kv γm γr false γs ∗
        □ SnapshotRow.timer γm bk ρ ∗
        ghostVar γs.st (1 : Qp).half.half (kvModel γr.kv A0, (none : Option (List mvcc.Change))) ∗
        ghostVar γs.cr (1 : Qp).half.half (crevOf γr.kv A0) ∗
        dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0)))

/-- After publication the timer follows the live writer. No fraction
in this arm pins the initial MVCC state or the initial lease claim. -/
def restartPublished (w : Option GName) (γr : ReadNames) (bk : mvcc.KBReal)
    (ρ : GName) (γs : KVSNames) : IProp GF :=
  iprop(∃ (lw : GName) (nm : SrvLate) (kv : GoInterface) (γm : MvccName),
    ⌜w = some lw ∧ nm.γs = γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0⌝ ∗
    latePub lw nm ∗ kvStoreInv kv γm γr false γs ∗ □ SnapshotRow.timer γm bk ρ)

/-- Optional pre-publication `lw = none` share carried by `restartPrePubInv`'s startup arm when
publication is enabled (`w = some lw`); trivial (`True`) when `w = none`. -/
def restartPrePubLw (w : Option GName) : IProp GF :=
  match w with
  | none => iprop(True)
  | some lw => dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate)

instance restartPrePubLw_timeless (w : Option GName) :
    Timeless (restartPrePubLw (GF := GF) w) := by
  cases w <;> unfold restartPrePubLw <;> infer_instance

def restartPrePubInv (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (w : Option GName := none) : IProp GF :=
  inv restartPrePubN iprop((restartPrePubBody γr π bk ρ γst γs D A0 ∗ restartPrePubLw w) ∨
    (dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      □ restartPublished w γr bk ρ γs) ∨
    (dghostVar γst (DFrac.own 1) (none : PrePubPhase) ∗ srvRetired ρ))

instance restartPrePubInv_persistent (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (w : Option GName) :
    Persistent (restartPrePubInv (GF := GF) γr π bk ρ γst γs D A0 w) := by
  unfold restartPrePubInv; infer_instance

/-- Allocate `restartPrePubInv` in Stage 0 at `OpenBackendIn` / `RecoverSnapshotBackendPrIn`,
depositing `restartPrePubLw w` (`True` when `w = none`, `dghostVar lw (1/4) none` when `w = some lw`). -/
theorem restartPrePubInv_allocLw (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (E : CoPset) (w : Option GName := none) :
    mvcc.preNewImageWit (GF := GF) bk D ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) ∗
      restartPrePubLw w ={E}=∗
    ∃ γst : GName,
      restartPrePubInv γr π bk ρ γst γs D A0 w ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) := by
  iintro ⟨Hpre, Hck, Hlw⟩
  imod dghostVar_alloc (GF := GF) (none : PrePubPhase) with ⟨%γst, Hst⟩
  icases dghostVar_halves γst (none : PrePubPhase) $$ Hst with ⟨Hst1, Hst2⟩
  imod inv_alloc restartPrePubN E iprop((restartPrePubBody γr π bk ρ γst γs D A0 ∗ restartPrePubLw w) ∨
    (dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      □ restartPublished w γr bk ρ γs) ∨
    (dghostVar γst (DFrac.own 1) (none : PrePubPhase) ∗ srvRetired ρ))
    $$ [Hst1 Hpre Hck Hlw] with #Hi
  · inext; ileft; iframe Hlw; iunfold restartPrePubBody; ileft; iframe Hst1 Hpre Hck
  imodintro
  iexists γst
  iunfold restartPrePubInv
  iframe Hi Hst2

/-- Allocate `restartPrePubInv` in Stage 0 with publication disabled (`w = none`, preserving existing callers). -/
theorem restartPrePubInv_alloc (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (E : CoPset) :
    mvcc.preNewImageWit (GF := GF) bk D ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) ={E}=∗
    ∃ γst : GName,
      restartPrePubInv γr π bk ρ γst γs D A0 none ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) := by
  iintro ⟨Hpre, Hck⟩
  iapply restartPrePubInv_allocLw γr π bk ρ γs D A0 E none
  iframe Hpre Hck; iunfold restartPrePubLw; itrivial

/-- Produce the exact `mvcc.api.newStoreHandoff` premise required by `mvcc.api.New.specT`,
atomically transitioning `restartPrePubInv` from Stage 0 (`preNewImageWit`) to Stage 1
(pending-writer `TimerSlot` + `mvccState` pinned at `(γm, r_t)`) inside `NewStore`'s `restoreDone`
before `u = true` `compactLockfree`. Zero later credits. -/
theorem restartPrePubInv_handoff (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (w : Option GName := none) :
    restartPrePubInv (GF := GF) γr π bk ρ γst γs D A0 w ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) ⊢
    mvcc.api.newStoreHandoff bk D (kvModel γr.kv A0) (crevOf γr.kv A0) (⊤ \ ↑restartPrePubN)
      (fun γm r_t => dghostVar γst (DFrac.own (1 : Qp).half) (some (some (γm, r_t)) : PrePubPhase)) := by
  iintro ⟨#Hi, Hst⟩
  iunfold mvcc.api.newStoreHandoff
  iunfold restartPrePubInv at Hi
  imod inv_acc (E := ⊤) (N := restartPrePubN) (by exact CoPset.subseteq_top) $$ Hi with ⟨HB, Hclose⟩
  icases HB with (⟨HB, >Hlw⟩ | ⟨>Hdone, -⟩ | ⟨>Hfull, -⟩)
  · iunfold restartPrePubBody at HB
    icases HB with (⟨>Hst0, >Hpre, >Hck⟩ | H1 | ⟨>Hst2, -⟩)
    · imodintro
      iframe Hpre
      iintro %γm %r_t ⟨#Hread, Hlive, Hmv⟩
      imod dghostVar_update_halves (some (some (γm, r_t)) : PrePubPhase) γst _ _ $$ Hst Hst0
        with ⟨Hst, Hst0⟩
      imod Hclose $$ [Hst0 Hlive Hmv Hck Hlw] with -
      · inext; ileft; iframe Hlw; iunfold restartPrePubBody; iright; ileft
        iexists γm, r_t; iframe Hst0 Hread Hlive Hmv Hck
      imodintro; iexact Hst
    · ihave H1 : ▷ (∃ γm' r_t', dghostVar γst (DFrac.own (1 : Qp).half)
          (some (some (γm', r_t')) : PrePubPhase)) $$ [H1]
      · inext; icases H1 with ⟨%γm', %r_t', Hst1, -⟩; iexists γm', r_t'; iexact Hst1
      icases H1 with >H1
      icases H1 with ⟨%γm', %r_t', Hst1⟩
      iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hst1; cases h
    · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hst2; cases h
  · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hdone; cases h
  · iexfalso; icases dghostVar_valid_2 γst _ _ _ _ $$ Hst Hfull with %hv
    have hlt : ((1 : Qp).half : Rat) > 0 := (1 : Qp).half.2
    have hle : ((1 : Qp).half : Rat) + (1 : Qp) ≤ 1 := hv.1
    grind

/-- Retire an unused Stage-0 `restartPrePubInv` (e.g., on the recovery arm when a newer snapshot
replaces the initial backend before `mvcc.New`), reclaiming `preNewImageWit`, `π.ck`, and
`restartPrePubLw w` (0 later credits). -/
theorem restartPrePubInv_retire_preNew (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel)
    (w : Option GName) (E : CoPset) (hE : ↑restartPrePubN ⊆ E) :
    restartPrePubInv (GF := GF) γr π bk ρ γst γs D A0 w ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) ∗
      srvRetired ρ ={E}=∗
    mvcc.preNewImageWit bk D ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) ∗
      restartPrePubLw w := by
  iintro ⟨#Hi, Hst, #Hret⟩
  iunfold restartPrePubInv at Hi
  imod inv_acc hE $$ Hi with ⟨HB, Hclose⟩
  icases HB with (⟨HB, >Hlw⟩ | ⟨>Hdone, -⟩ | ⟨>Hfull, -⟩)
  · iunfold restartPrePubBody at HB
    icases HB with (⟨>Hst0, >Hpre, >Hck⟩ | H1 | ⟨>Hst2, -⟩)
    · icombine Hst Hst0 as HstAll
      imod Hclose $$ [HstAll] with -
      · inext; iright; iright; iframe HstAll Hret
      imodintro; iframe Hpre Hck Hlw
    · ihave H1 : ▷ (∃ γm' r_t', dghostVar γst (DFrac.own (1 : Qp).half)
          (some (some (γm', r_t')) : PrePubPhase)) $$ [H1]
      · inext; icases H1 with ⟨%γm', %r_t', Hst1, -⟩; iexists γm', r_t'; iexact Hst1
      icases H1 with >H1
      icases H1 with ⟨%γm', %r_t', Hst1⟩
      iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hst1; cases h
    · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hst2; cases h
  · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hdone; cases h
  · iexfalso; icases dghostVar_valid_2 γst _ _ _ _ $$ Hst Hfull with %hv
    have hlt : ((1 : Qp).half : Rat) > 0 := (1 : Qp).half.2
    have hle : ((1 : Qp).half : Rat) + (1 : Qp) ≤ 1 := hv.1
    grind

/-- Atomically transition `restartPrePubInv` from Stage 1 (pending-writer `TimerSlot`) to Stage 2
(`kvStoreInv` + `□ SnapshotRow.timer γm bk ρ`) right after `mvcc.api.New.specT` returns.
Uses `£ 1` to strip `▷` from Stage 1's `□ TimerSlot.readRule` (`inv` is not timeless), returning
`kvStoreInv`, `□ SnapshotRow.timer`, the caller's remaining halves of `wSt`/`crOwn`, and the
`SnapshotRow.timer` retirement wand. -/
theorem restartPrePubInv_to_kvs [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (Pk : IProp GF)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel)
    (kv : GoInterface) (γm : MvccName) (r_t g_t : GName)
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A0)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A0) ∧
      txn.NoDupKeysPerRev (kvModel γr.kv A0)) (w : Option GName := none) :
    restartPrePubInv (GF := GF) γr π bk ρ γst γs D A0 w ∗
      £ 1 ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (some (some (γm, r_t)) : PrePubPhase) ∗
      isMvcc kv γm ∗
      newServerStoreFreshA γs ∗
      srvRLogLb γr.raft A0 ∗
      (⌜crevOf γr.kv A0 = -1⌝ ∨ kvCmpPermit γr.kv (crevOf γr.kv A0)) ∗
      ⧖ (mvcc.logCh (kvModel γr.kv A0)) ∗
      □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗
          TimerSlot.live r_t -∗ TimerSlot.observing γm bk g_t ={N}=∗
          mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) ={⊤}=∗
    dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      kvStoreInv kv γm γr false γs ∗
      □ SnapshotRow.timer γm bk ρ ∗
      ghostVar γs.st (1 : Qp).half.half (kvModel γr.kv A0, (none : Option (List mvcc.Change))) ∗
      ghostVar γs.cr (1 : Qp).half.half (crevOf γr.kv A0) ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
          srvRetired ρ -∗ TimerSlot.observing γm bk g_t ={N}=∗
          mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) := by
  haveI := Hp.1 kv γm
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  iintro ⟨#Hi, Hlc, Hst, #Hmv, Hf, #Hlb, #Hcp, #Hrc, #Hret⟩
  iunfold restartPrePubInv at Hi
  imod inv_acc (E := ⊤) (N := restartPrePubN) (by exact CoPset.subseteq_top) $$ Hi with ⟨HB, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc HB with HB
  icases HB with (⟨HB, Hlw⟩ | ⟨Hdone, -⟩ | ⟨Hfull, -⟩)
  · iunfold restartPrePubBody at HB
    icases HB with (⟨Hst0, -⟩ | ⟨%γm', %r_t', Hst1, #Hread, Hlive, HmvSt, Hck⟩ | ⟨Hst2, -⟩)
    · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hst0; cases h
    · ihave %heq := dghostVar_agree γst _ _ _ _ $$ Hst Hst1
      have h1 : γm' = γm := by injection heq with h; injection h with h; exact (Prod.mk.inj h).1.symm
      have h2 : r_t' = r_t := by injection heq with h; injection h with h; exact (Prod.mk.inj h).2.symm
      cases h1; cases h2
      imod restartPending_to_snapshotRow Hp (⊤ \ ↑restartPrePubN) kv γm γr γs bk Pk ρ r_t g_t
          A0 (crevOf γr.kv A0) h0 hk rfl $$ [$Hmv $HmvSt $Hf $Hlb $Hcp $Hrc $Hlive $Hread $Hret]
        with ⟨#HkvS, #Htm, Hw, Hcr, HretW⟩
      iunfold wSt at Hw; iunfold wStQ at Hw
      icases Hw with ⟨HstH, HcrH1⟩
      iunfold crOwn at Hcr
      ihave ⟨HstA, HstB⟩ := (ghostVar_split_half γs.st (1 : Qp).half _).1 $$ HstH
      imod dghostVar_update_halves (some none : PrePubPhase) γst _ _ $$ Hst Hst1 with ⟨Hst, Hst1⟩
      imod Hclose $$ [Hst1 HstB HcrH1 Hck Hlw] with -
      · inext; ileft; iframe Hlw; iunfold restartPrePubBody; iright; iright
        iframe Hst1; iexists kv, γm; iframe HkvS Htm HstB HcrH1 Hck
      imodintro
      iframe Hst HkvS Htm HstA Hcr HretW
    · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hst2; cases h
  · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hdone; cases h
  · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hfull; cases h

/-- Publish while the old observer is open. The caller supplies its quarter of `lw = none`,
which recombines with `restartPrePubInv`'s internal quarter (`1/4 + 1/4 = 1/2`) for the callback.
The callback receives the half of `lw` and all three quarters and must produce the matching live
writer before returning. The unpublished quarter excludes repeating this transition. -/
theorem restartPrePubInv_publish (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (lw : GName) (R : IProp GF) :
    let boot4 := dghostVar (GF := GF) lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate)
    let boot := dghostVar (GF := GF) lw (DFrac.own (1 : Qp).half) (none : Option SrvLate)
    restartPrePubInv γr π bk ρ γst γs D A0 (some lw) ∗ £ 1 ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗ boot4 ∗
      (boot ∗ wStQ γs (1 : Qp).half.half (kvModel γr.kv A0) (crevOf γr.kv A0) ∗
        dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0)
        ={⊤ ∖ ↑restartPrePubN}=∗
        ∃ nm : SrvLate, latePub lw nm ∗
          ⌜nm.γs = γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0⌝ ∗ R)
      ={⊤}=∗ □ restartPublished (some lw) γr bk ρ γs ∗ R := by
  intro boot4 boot
  iintro ⟨#Hi, Hlc, Hst, Hw4, Hpub⟩
  iunfold restartPrePubInv at Hi
  imod inv_acc (E := ⊤) (N := restartPrePubN) CoPset.subseteq_top $$ Hi with ⟨HB, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc HB with HB
  icases HB with (⟨HB, Hlw⟩ | ⟨-, #Hdone⟩ | ⟨Hfull, -⟩)
  · iunfold restartPrePubBody at HB
    icases HB with (⟨H0, -⟩ | ⟨%γm, %r, H1, -⟩ | ⟨H2, %kv, %γm, Hkv, #Htm, Hs, Hcr, Hck⟩)
    · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst H0; cases h
    · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst H1; cases h
    haveI := Hp.1 kv γm
    haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
      rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
    ihave #Hkv := Hkv
    iunfold restartPrePubLw at Hlw
    isimp only [boot4] at Hw4
    icombine Hw4 Hlw as Hw
    imod Hpub $$ [Hw Hs Hcr Hck] with ⟨%nm, #Hlate, %hn, HR⟩
    · iunfold wStQ; iframe Hw Hs Hcr Hck
    ihave #Hdone : iprop(□ restartPublished (some lw) γr bk ρ γs) $$ []
    · iintro !>; iunfold restartPublished
      iexists lw, nm, kv, γm; iframe Hlate Hkv Htm
      ipureintro; exact ⟨rfl, hn⟩
    imod Hclose $$ [H2] with -
    · inext; iright; ileft; iframe H2 Hdone
    imodintro; iframe Hdone HR
  · iunfold restartPublished at Hdone
    icases Hdone with ⟨%w, %nm, %kv, %γm, %h, #Hlate, -⟩
    have hw := Option.some.inj h.1
    subst w
    iunfold latePub at Hlate
    isimp only [boot4] at Hw4
    icombine Hw4 Hlate gives %Hc
    exact absurd Hc.2 (by simp)
  · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hfull; cases h

/-- Move an eighth of the initial log and claim into the installed writer.
The caller supplies its quarter of `lw = none` (recombined with `restartPrePubInv`'s quarter
inside `restartPrePubInv_publish`). The two remaining eighths and the state revision return
to the caller. The separate compaction right splits between the caller and the link. -/
theorem restartPrePubInv_crPublish [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (γA : ApplyNames) (bk : mvcc.KBReal) (ρ γst : GName)
    (γs : KVSNames) (D : backend.Data) (A : List EntryModel) (lw : GName)
    (q : Qp) (Rw : TRow GF) (k0 : Nat) (γi : GName) (s : ApplyState)
    (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    restartPrePubInv γr γA.ph bk ρ γst γs D A (some lw) ∗ £ 1 ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      inv applyN (consInv γA Rw (crLink γr lw k0 γi)) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      srvRLogLb γr.raft A ∗ lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ crOwn γs (crevOf γr.kv A)
      ={⊤}=∗ □ restartPublished (some lw) γr bk ρ γs ∗
        lendHalf lw false ∗ unbumpWit lw ∗ dghostVar γi DFrac.discard true ∗ applyThreadQ γA q s ∗
        ghostVar γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) ∗
        wStQ γs (1 : Qp).half.half.half (kvModel γr.kv A) (crevOf γr.kv A) ∗
        dghostVar γA.ph.ck (DFrac.own lpQ) (kvClaim γr.kv A) := by
  have hE : (↑applyN : CoPset) ⊆ ⊤ ∖ ↑restartPrePubN := by
    have hd : (↑applyN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => hd p ⟨hp, h⟩⟩
  iintro ⟨#Hi, Hlc, Hst, #Hinv, Hw, Hk, Ht, #He, #HA, Hl, Hcr⟩
  iapply restartPrePubInv_publish Hp γr γA.ph bk ρ γst γs D A lw _
  iframe Hi Hlc Hst Hw
  iintro ⟨Hw, Hstate, Hck⟩
  iunfold wStQ at Hstate
  icases Hstate with ⟨Hs, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half γs.st (1 : Qp).half.half _).1 $$ Hs
  icases dghostVar_split γA.ph.ck (kvClaim γr.kv A) (DFrac.own lpQ) (DFrac.own lpQ)
      $$ [Hck] with ⟨Hc1, Hc2⟩
  · rw [DFrac.op_own, lpQ, Qp.half_add_half]; iexact Hck
  imod crPublishAtQ _ hE γA q Rw lw γr k0 γi γs s A none h0 he hA
      $$ [$Hinv $Hw $Hk $Ht $He $Hs1 $HA $Hc1 $Hl $Hcr] with ⟨%nm, #Hp, %hn, Hout⟩
  imodintro; iexists nm; iframe Hp
  isplitr; · ipureintro; exact hn
  icases Hout with ⟨Hlend, Hu, Hinst, Ht, Hrev⟩
  iframe Hlend Hu Hinst Ht Hrev Hc2
  iunfold wStQ; iframe Hs2 Hr

/-- Select a commit proof before asking for any facts about the startup
index. The running writer can have a different index. In that case the
timer gets the published handles and can close this invariant immediately.
In the startup arm, `restartPrePubLw w` is exposed alongside `restartPrePubBody`.
If the generation was retired before `mvcc.New` (`restartPrePubInv_retire_preNew`),
the third arm yields `srvRetired ρ`. -/
theorem restartPrePubInv_accessLw (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel)
    (w : Option GName) (E : CoPset) (hE : ↑restartPrePubN ⊆ E) :
    restartPrePubInv (GF := GF) γr π bk ρ γst γs D A0 w ∗ £ 1 ⊢
      |={E, E ∖ ↑restartPrePubN}=>
        (restartPrePubBody γr π bk ρ γst γs D A0 ∗ restartPrePubLw w ∗
          (▷ (restartPrePubBody γr π bk ρ γst γs D A0 ∗ restartPrePubLw w) ={E ∖ ↑restartPrePubN, E}=∗ True)) ∨
        ((□ restartPublished w γr bk ρ γs ∨ srvRetired ρ) ∗ (|={E ∖ ↑restartPrePubN, E}=> True)) := by
  iintro ⟨#Hi, Hlc⟩
  iunfold restartPrePubInv at Hi
  imod inv_acc hE $$ Hi with ⟨HB, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc HB with HB
  imodintro
  icases HB with (⟨HB, Hlw⟩ | ⟨Hdone, #Hpub⟩ | ⟨Hfull, #Hret⟩)
  · ileft; iframe HB Hlw
    iintro HB
    iapply Hclose
    inext; ileft; iexact HB
  · iright
    isplitr
    · ileft; iexact Hpub
    iapply Hclose
    inext; iright; ileft; iframe Hdone Hpub
  · iright
    isplitr
    · iright; iexact Hret
    iapply Hclose
    inext; iright; iright; iframe Hfull Hret

/-- `restartPrePubInv_access` preserving the original 2-arm body-only signature (with the right arm
disjoined with `srvRetired ρ`). -/
theorem restartPrePubInv_access (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel)
    (w : Option GName) (E : CoPset) (hE : ↑restartPrePubN ⊆ E) :
    restartPrePubInv (GF := GF) γr π bk ρ γst γs D A0 w ∗ £ 1 ⊢
      |={E, E ∖ ↑restartPrePubN}=>
        (restartPrePubBody γr π bk ρ γst γs D A0 ∗
          (▷ restartPrePubBody γr π bk ρ γst γs D A0 ={E ∖ ↑restartPrePubN, E}=∗ True)) ∨
        ((□ restartPublished w γr bk ρ γs ∨ srvRetired ρ) ∗ (|={E ∖ ↑restartPrePubN, E}=> True)) := by
  iintro ⟨#Hi, Hlc⟩
  imod restartPrePubInv_accessLw γr π bk ρ γst γs D A0 w E hE $$ [$Hi $Hlc]
    with (⟨HB, Hlw, Hclose⟩ | ⟨#Hout, Hclose⟩)
  · imodintro; ileft; iframe HB
    iintro HB
    iapply Hclose
    inext; iframe HB Hlw
  · imodintro; iright; iframe Hout Hclose

/-- I-B, I-L. **Unified 3-stage observer over `restartPrePubInv`**: produces
`srvRetired ρ ∨ hkSavedRows γr k0 S` at the backend commit mask `(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN`
across ALL pre-publication intervals:
* Stage 0 (Interval 1 + 2A: `OpenBackendIn` through `BatchTx/Unlock/ForceCommit` and `restore()`),
* Stage 1 (Interval 2B: `writerReg_allocP`/`writerInv` across `u = true` `compactLockfree` through
  `mvcc.api.New` return),
* Stage 2 (Interval 3: `restartStore_holds` across `NewAuthStore`, `restoreAlarms`,
  `SetTxPostLockInsideApplyHook`).
Takes `£ 1` to strip `▷` from the post-open `inv` handles (`TimerSlot.readRule`, `kvStoreInv`,
`SnapshotRow.timer`) stored in Stage 1 and Stage 2. -/
theorem restartPrePubBody_obsInX_hkSavedRows
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName) (γs : KVSNames)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D S : Data) (X : VData)
    (hmi : metaIdx S = metaIdx D) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0)) :
    let Pk := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
    let E := (⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN
    restartPrePubBody (GF := GF) γr π bk ρ γst γs D A0 ∗
      (▷ restartPrePubBody γr π bk ρ γst γs D A0 ={E ∖ ↑restartPrePubN, E}=∗ True) ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X ⊢
    |={E ∖ ↑restartPrePubN, E}=>
      obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro Pk E
  have hm1 : (↑mvcc.api.mvccN : CoPset) ⊆ ((⊤ \ ↑bk.γB.db.ns) \ ↑cmtN) \ ↑restartPrePubN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask bk path hns "mvcc" (by decide) (by decide) p hp
    have hd : (↑mvcc.api.mvccN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd p ⟨hp, e⟩⟩
  have ht2 : (↑SnapshotRow.timerN : CoPset) ⊆ ((⊤ \ ↑bk.γB.db.ns) \ ↑cmtN) \ ↑restartPrePubN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask bk path hns "server_backend_timer" (by decide) (by decide) p hp
    have hd : (↑SnapshotRow.timerN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd p ⟨hp, e⟩⟩
  have hk2 : (↑srvApi.kvsN : CoPset) ⊆ (((⊤ \ ↑bk.γB.db.ns) \ ↑cmtN) \ ↑restartPrePubN) \ ↑SnapshotRow.timerN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask bk path hns "server_kv_store" (by decide) (by decide) p hp
    have hd1 : (↑srvApi.kvsN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑srvApi.kvsN : CoPset) ## ↑SnapshotRow.timerN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨h1,
      fun e => hd1 p ⟨hp, e⟩⟩, fun e => hd2 p ⟨hp, e⟩⟩
  have hm2 : (↑mvcc.api.mvccN : CoPset) ⊆
      ((((⊤ \ ↑bk.γB.db.ns) \ ↑cmtN) \ ↑restartPrePubN) \ ↑SnapshotRow.timerN) \ ↑srvApi.kvsN := by
    intro p hp
    have h1 := hm1 p hp
    have hd1 : (↑mvcc.api.mvccN : CoPset) ## ↑SnapshotRow.timerN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑mvcc.api.mvccN : CoPset) ## ↑srvApi.kvsN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨h1,
      fun e => hd1 p ⟨hp, e⟩⟩, fun e => hd2 p ⟨hp, e⟩⟩
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  iintro ⟨HB, Hclose, #HcertD, #HA0, #Hil, Ho⟩
  iunfold restartPrePubBody at HB
  icases HB with (⟨Hst0, Hpre, Hck⟩ | ⟨%γm, %r_t, Hst1, #Hread, Hlive, HmvSt, Hck⟩ |
      ⟨Hst2, %kv, %γm, HkvS, #Htm, HstG, HcrG, Hck⟩)
  · -- Stage 0: Interval 1 + Interval 2A (`preNewImageWit`)
    ihave Hwit : restartPreNewWitness bk.γB bk.P π D (1 : Qp).half.half $$ [Hpre Hck]
    · iunfold mvcc.preNewImageWit at Hpre
      icases Hpre with ⟨Hvw, Hdl, Hfk⟩
      iunfold restartPreNewWitness
      rw [hDclm]; iframe Hvw Hdl Hfk Hck
    icases obsInX_preNew_hkSavedRows c γr k0 tag tag' γA π bk hP hbp hclaim hc hpin D S X
        (1 : Qp).half.half hmi $$ [$HcertD $Hil $Ho $Hwit] with ⟨Ho, Hwit, Hrows⟩
    iunfold restartPreNewWitness at Hwit
    icases Hwit with ⟨Hvw, Hdl, Hfk, Hck⟩
    imod Hclose $$ [Hst0 Hvw Hdl Hfk Hck] with -
    · inext; iunfold restartPrePubBody; ileft; iframe Hst0
      isplitl [Hvw Hdl Hfk]
      · iunfold mvcc.preNewImageWit; iframe Hvw Hdl Hfk
      · rw [← hDclm]; iexact Hck
    imodintro; iframe Ho; iright; iexact Hrows
  · -- Stage 1: Interval 2B (pending-writer `TimerSlot`, covering `u = true` `hCLF`)
    imod obsInX_pendingWriter_hkSavedRows c γr k0 tag' γA π bk _ hm1 hP hc γm r_t A0 D S X
        (1 : Qp).half.half hmi hA0len hStOk $$ [$Hread $Hlive $HmvSt $HA0 $Hil $Hck $Ho]
      with ⟨Hlive, HmvSt, Hck, Ho, Hrows⟩
    imod Hclose $$ [Hst1 Hlive HmvSt Hck] with -
    · inext; iunfold restartPrePubBody; iright; ileft
      iexists γm, r_t; iframe Hst1 Hread Hlive HmvSt Hck
    imodintro; iframe Ho; iright; iexact Hrows
  · -- Stage 2: Interval 3 (`kvStoreInv` + `SnapshotRow.timer`)
    haveI := Hp.1 kv γm
    haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
      rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
    ihave #HkvS := HkvS
    imod SnapshotRow.read Hp Hr _ ht2 hk2 hm2 kv γm γr false γs bk ρ Pk S X
        (1 : Qp).half.half (1 : Qp).half.half (kvModel γr.kv A0) none (crevOf γr.kv A0)
        $$ [$HkvS $Htm $HstG $HcrG $Ho] with ⟨HstG, HcrG, Ho, Hrd⟩
    icases Hrd with (#Hret | ⟨%hStOk', %u, #HmvS⟩)
    · imod Hclose $$ [Hst2 HstG HcrG Hck] with -
      · inext; iunfold restartPrePubBody; iright; iright
        iframe Hst2; iexists kv, γm; iframe HkvS Htm HstG HcrG Hck
      imodintro; iframe Ho; ileft; iexact Hret
    · have hrt := obs_rtMeta (GF := GF) c.cl tag' (γA.withPh π) π bk.γB bk.P hP (mvcc.api.mvccW bk.gx)
        iprop(True) (fun _ => iprop(True)) S X
      icases hrt.1 $$ Ho with ⟨Ho, #Hds⟩
      icases obsInX_metaClaim c.cl γA π bk hP iprop(True) (fun _ => iprop(True)) S X (kvClaim γr.kv A0)
          (1 : Qp).half.half $$ [Ho Hck] with ⟨Ho, Hck, ⟨%hmetaS, %hclmS⟩⟩
      · iframe Ho Hck
      icases obsInX_ciPair c.cl γA π bk.γB bk.P hP (mvcc.api.mvccW bk.gx)
          iprop(True) (fun _ => iprop(True)) S X $$ Ho with ⟨Ho, #Hpair⟩
      ihave Ho : obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X $$ [Ho]
      · iapply hrt.2; iframe Ho Hds
      have hlenS : uint.nat (metaIdx S) = A0.length := by rw [hmi]; exact hA0len
      ihave %hzero : ⌜A0 = [] → restImgI γr k0 A0 S⌝ $$ []
      · by_cases hA0nil : A0 = []
        · have hmS0 : uint.nat (metaIdx S) = 0 := by rw [hlenS, hA0nil]; rfl
          ihave %hr0 := ilCertI_zero_restImgI γr k0 (uint.nat (metaIdx D)) bk S hz hmS0 $$ Hil
          ipureintro; intro _; subst hA0nil; exact hr0
        · ipureintro; intro h; exact absurd h hA0nil
      imod Hclose $$ [Hst2 HstG HcrG Hck] with -
      · inext; iunfold restartPrePubBody; iright; iright
        iframe Hst2; iexists kv, γm; iframe HkvS Htm HstG HcrG Hck
      imodintro; iframe Ho; iright
      iunfold hkSavedRows
      isplitr
      · iexists A0, u; iframe HA0 HmvS
        ipureintro; exact ⟨hlenS, hzero, hmetaS, hStOk', hclmS⟩
      · rw [hcl]
        icases Hpair with (%hzS | #HpS)
        · ileft; ipureintro; exact hzS
        · iright; iexact HpS

/-- With publication disabled the original startup observer is unconditional. -/
theorem restartPrePubInv_obsInX_hkSavedRows
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName) (γs : KVSNames)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D S : Data) (X : VData)
    (hmi : metaIdx S = metaIdx D) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0)) :
    let Pk := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
    restartPrePubInv γr π bk ρ γst γs D A0 ∗
      (£ 1 : IProp GF) ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X ⊢
    |={(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN}=>
      obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro Pk
  have hpreN : (↑restartPrePubN : CoPset) ⊆ (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN :=
    top_ns_in_cmt_mask bk path hns "server_restart_prepub" (by decide) (by decide)
  iintro ⟨#Hi, Hlc, #HcertD, #HA0, #Hil, Ho⟩
  imod restartPrePubInv_access γr π bk ρ γst γs D A0 none _ hpreN $$ [$Hi $Hlc]
    with (⟨HB, Hclose⟩ | ⟨(#Hpub | #Hret), Hclose⟩)
  · iapply restartPrePubBody_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs
      path hns hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk
    iframe HB Hclose HcertD HA0 Hil Ho
  · iunfold restartPublished at Hpub
    icases Hpub with ⟨%lw, %nm, %kv, %γm, %h, -⟩
    exact absurd h.1 (by simp)
  · imod Hclose with -
    imodintro; iframe Ho; ileft; iexact Hret

/-! ### 4. End-to-end `u = true` execution test through `mvcc.api.New.specT` + Stage 2 transition -/

/-- End-to-end test of the **`u = true` resumed-compaction arm** on a restarted backend:
1. Starts with `restartPrePubInv` in Stage 0 (holding `preNewImageWit bk D` from `OpenBackendIn`),
   `mvccStorageForPre bk Pk (kvModel A0) (crevOf A0) true D`, and the unset hook `plHook d.γB nil`
   (matching `NewServerRestartCoreSelRt.lean:1080-1092`).
2. Calls the real linked `mvcc.New` (`mvccApi_New_wp_proofT`) with `restartPrePubInv_handoff`,
   executing `BatchTx/Unlock/ForceCommit`, `restore()`, the atomic switch at `writerReg_allocP`/
   `writerInv` allocation, AND `compactLockfree` (`hCLF`) at `u = true`!
3. Immediately transitions `restartPrePubInv` via `restartPrePubInv_to_kvs` into Stage 2
   (`kvStoreInv` + `□ SnapshotRow.timer γm bk ρ`), returning `mvccBackend γm callerShare`,
   `TimerSlot.observing γm bk g_t`, `storageHook` back at `nil`, and the `SnapshotRow.timer`
   retirement wand. -/
theorem restart_interval2_uTrue_test [HasExt reflectExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ReceiptBoundLe GF (2 ^ 48)]
    (lg : Loc) (le : GoInterface) (cfg : StoreConfig) (bk : mvcc.KBReal)
    (D : backend.Data) (Pk : IProp GF) (γl : GName) (rd0 : GoFunc) (Ls : List w64)
    (γr : ReadNames) (π : ApplyPhys) (ρ γst : GName) (γs : KVSNames) (A0 : List EntryModel)
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A0)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A0) ∧
      txn.NoDupKeysPerRev (kvModel γr.kv A0))
    (hcbl : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hreach : mvcc.api.MvccReachable ⟨kvModel γr.kv A0, crevOf γr.kv A0, none⟩)
    (hpi : mvcc.pendItems (kvModel γr.kv A0) [] = ∅) (w : Option GName := none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        zapLoggerOrNil lg ∗
        mvccStorageForPre bk Pk (kvModel γr.kv A0) (crevOf γr.kv A0) true D ∗
        lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗
        lease.leaseOwn γl Ls ∅ ∗
        backend.plHook bk.γB func.nil ∗
        restartPrePubInv γr π bk ρ γst γs D A0 w ∗
        dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) ∗
        newServerStoreFreshA γs ∗
        srvRLogLb γr.raft A0 ∗
        (⌜crevOf γr.kv A0 = -1⌝ ∨ kvCmpPermit γr.kv (crevOf γr.kv A0)) ∗
        £ 1 }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.New)) (Val #lg))
        (Val #(storageVal (etcdStorage bk))))
        (Val #le)) (Val #cfg))
    {{ (ws : Loc), RET #(interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws);
        ∃ (γm : MvccName) (g_t : GName),
          ⌜mvccLeases γm = γl⌝ ∗
          isMvcc (interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws) γm ∗
          mvccOpen γm ∗
          mvccBackend γm TimerSlot.callerShare (etcdStorage bk) Pk ∗
          TimerSlot.observing γm bk g_t ∗
          kvStoreInv (interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws) γm γr false γs ∗
          □ SnapshotRow.timer γm bk ρ ∗
          dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
          ghostVar γs.st (1 : Qp).half.half (kvModel γr.kv A0, (none : Option (List mvcc.Change))) ∗
          ghostVar γs.cr (1 : Qp).half.half (crevOf γr.kv A0) ∗
          (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
              srvRetired ρ -∗ TimerSlot.observing γm bk g_t ={N}=∗
              mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) ∗
          backend.plHook bk.γB func.nil ∗
          mvccReaders γm mvccReaderN ∗ mvccRevSlots γm mvccRevN ∗
          (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvccDeleter rd γm) ∗
          lease.leaseOwn γl Ls ∅ ∗ ⧖ (mvcc.logCh (kvModel γr.kv A0)) }} := by
  iintro %Φ ⟨#Hmvpkg, #Hbpkg, #Hsch, #Hzl, Hfor, Hlrd, #Hle, Hro, Hlown, Hhook, #Hinv, Hst0,
      Hfresh, #Hlb, #Hcp, Hlc⟩ HΦ
  ihave Hhandoff := restartPrePubInv_handoff γr π bk ρ γst γs D A0 w $$ [$Hinv $Hst0]
  iapply wp_fupd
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
  isimp only [hpi] at Hlown
  imod restartPrePubInv_to_kvs mvccApi_persistent_law_holds γr π bk Pk ρ γst γs D A0
      (interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws) γm r_t g_t h0 hk w
      $$ [$Hinv $Hlc $Hst1 $HisKV $Hfresh $Hlb $Hcp $Hrc $Hret]
    with ⟨Hst2, HkvS, #Htm, HstA, HcrA, HretW⟩
  imodintro
  iapply HΦ
  iexists γm, g_t
  iframe HisKV Hopn HmB Hobs HkvS Htm Hst2 HstA HcrA HretW Hhook' Hrds HrevL Hrdat Hlown Hrc
  ipureintro; exact Hγl

end producers

end Perennial.EtcdGrove.etcd_dist.Skel
