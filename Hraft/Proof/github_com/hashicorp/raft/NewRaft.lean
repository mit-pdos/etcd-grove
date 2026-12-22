/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/NewRaft.lean (241f27e).
-/
/-
The proof of `raft.NewRaft`.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.NewRaft
public import Hraft.Spec.github_com.hashicorp.raft.ValidateConfig
public import Hraft.Spec.github_com.hashicorp.raft.Raft__restoreSnapshot
public import Hraft.Spec.github_com.hashicorp.raft.Raft__restoreFromCommittedLogs
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getCommitIndex
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLatestConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setCommittedConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.DecodeConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processConfigurationLogEntry
public import Hraft.Spec.github_com.hashicorp.raft.max
public import Hraft.Spec.github_com.hashicorp.raft.raftState__goFunc
public import Hraft.Spec.github_com.hashicorp.raft.Raft__run
public import Hraft.Spec.github_com.hashicorp.raft.Raft__runFSM
public import Hraft.Spec.github_com.hashicorp.raft.Raft__runSnapshots
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processHeartbeat
public import Perennial.Proof.sync
public import Perennial.Proof.sync.atomic.Link
public import Hraft.Proof.github_com.hashicorp.raft.NewRaftBase
public import Hraft.Proof.github_com.hashicorp.raft.NewRaftBoot
public import Hraft.Proof.github_com.hashicorp.raft.NewRaftScan

@[expose] public section

-- Build speed: the unused-variables linter cost 3.3s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft proto gprot

/-- An existential of fractional predicates whose witnesses agree is fractional (a copy of
Perennial's `IrisLib/BI.lean` lemma, whose module is not built in this pin). -/
theorem fractional_exists_agree' {PROP : Type _} [BI PROP] {X : Type _} (Φ : X → Qp → PROP)
    (hfrac : ∀ x, Fractional (Φ x)) (hagree : ∀ x y q1 q2, Φ x q1 ∗ Φ y q2 ⊢ ⌜x = y⌝) :
    Fractional (fun q => iprop(∃ x, Φ x q)) where
  fractional p q := by
    constructor
    · iintro ⟨%x, H⟩
      icases ((hfrac x).fractional p q).1 $$ H with ⟨H1, H2⟩
      isplitl [H1]
      · iexists x; iexact H1
      · iexists x; iexact H2
    · refine (sep_exists_right.1).trans (exists_elim fun x => ?_)
      refine (sep_exists_left.1).trans (exists_elim fun y => ?_)
      refine (and_intro (hagree x y p q) .rfl).trans (pure_elim_left fun h => ?_)
      subst h
      exact ((hfrac x).fractional p q).2.trans (exists_intro (Ψ := fun x => Φ x (p + q)) x)

instance typedPointsto_own_fractional' {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) :
    Fractional (fun q : Qp => typedPointsto (GF := GF) l v (DFrac.own q)) where
  fractional q1 q2 := typedPointsto_frac_add l v q1 q2

instance leaderLockP_fractional (r : Loc) : Fractional (leaderLockP (GF := GF) r) := by
  unfold leaderLockP
  apply fractional_exists_agree'
  · intro a
    apply fractional_exists_agree'
    · intro id; infer_instance
    · intro x y q1 q2
      iintro ⟨⟨_, H1⟩, ⟨_, H2⟩⟩
      icombine H1 H2 gives %h
      ipureintro; exact h
  · intro x y q1 q2
    iintro ⟨⟨%id1, H1, _⟩, ⟨%id2, H2, _⟩⟩
    icombine H1 H2 gives %h
    ipureintro; exact h

instance lastContactP_fractional (r : Loc) : Fractional (lastContactP (GF := GF) r) := by
  unfold lastContactP
  apply fractional_exists_agree'
  · intro t; infer_instance
  · intro x y q1 q2
    iintro ⟨H1, H2⟩
    icombine H1 H2 gives %h
    ipureintro; exact h

instance observersP_fractional (γ : GNames) (rc : RCtx GF) (i : SID) (r : Loc) :
    Fractional (observersP (GF := GF) γ rc i r) := by
  unfold observersP
  apply fractional_exists_agree'
  · intro m
    apply fractional_exists_agree'
    · intro mv
      have := ownMap_fractional (GF := GF) m mv
      have hreg := monoNatAuthOwn_fractional (GF := GF) rc.dur.reg (regN mv)
      refine ⟨fun p q => ?_⟩
      constructor
      · iintro ⟨H1, H2, #H3, H4⟩
        icases (typedPointsto_frac_add (GF := GF) _ m p q).1 $$ H1 with ⟨H1a, H1b⟩
        icases (this.fractional p q).1 $$ H2 with ⟨H2a, H2b⟩
        icases (hreg.fractional p q).1 $$ H4 with ⟨H4a, H4b⟩
        iframe; iframe #
      · iintro ⟨⟨H1a, H2a, #H3, H4a⟩, ⟨H1b, H2b, _, H4b⟩⟩
        isplitl [H1a H1b]
        · iapply (typedPointsto_frac_add (GF := GF) _ m p q).2; iframe
        isplitl [H2a H2b]
        · iapply (this.fractional p q).2; iframe
        isplitr
        · iexact H3
        iapply (hreg.fractional p q).2; iframe
    · intro x y q1 q2
      iintro ⟨⟨_, H1, _⟩, ⟨_, H2, _⟩⟩
      iapply ownMap_agree $$ [H1 H2]
      iframe
  · intro x y q1 q2
    iintro ⟨⟨%mv1, H1, _⟩, ⟨%mv2, H2, _⟩⟩
    icombine H1 H2 gives %h
    ipureintro; exact h

theorem pkgGlobals_access :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ⊢ pkgGlobals (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.github_com.hashicorp.raft

/-- `r.setLeader("", "")` on the fresh `Raft` (its `leaderLock` used at the low level, before
its invariant is allocated): the leader fields are already empty, so nothing is observed. -/
theorem Raft.setLeader.wp_proofInit (r : Loc) (γl : sync.rwmutex.RWMutexNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗
       sync.rwmutex.isRWMutex (r.[Raft, go!"leaderLock"]) γl (nroot.@"rw") ∗
       sync.rwmutex.ownRWMutex γl (.RLocked 0) ∗
       r.[Raft, go!"leaderAddr"] ↦ ([] : ServerAddress) ∗ r.[Raft, go!"leaderID"] ↦ ([] : ServerID) }}
      (App (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"setLeader"))
        (Val #([] : ServerAddress))) (Val #([] : ServerID)))
    {{ RET #(); sync.rwmutex.ownRWMutex γl (.RLocked 0) ∗
       r.[Raft, go!"leaderAddr"] ↦ ([] : ServerAddress) ∗ r.[Raft, go!"leaderID"] ↦ ([] : ServerID) }} := by
  wp_start as ⟨#His, Hst, Ha, Hid⟩
  wp_auto
  wp_apply_core (sync.rwmutex.RWMutex.wp_Lock γl _ (nroot.@"rw")) $$ [] [-]
  · iframe #
    iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists _
  iframe Hst
  iintro %_ Hst
  imod Hclose with _
  imodintro
  wp_auto
  wp_apply_core (sync.rwmutex.RWMutex.wp_Unlock γl _ (nroot.@"rw")) $$ [] [-]
  · iframe #
    iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iframe Hst
  iintro Hst
  imod Hclose with _
  imodintro
  wp_auto
  wp_end

theorem monoNatAuth_halves (γn : GName) (n : Nat) :
    monoNatAuthOwn (GF := GF) γn 1 n ⊢
      monoNatAuthOwn γn (1 : Qp).half n ∗ monoNatAuthOwn γn (1 : Qp).half n := by
  have h := (monoNatAuthOwn_fractional (GF := GF) γn n).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h.1

open Iris.MonoNat in
theorem monoNatAuth_lb_le (γn : GName) (q : Qp) (n m : Nat) :
    monoNatAuthOwn (GF := GF) γn q n ∗ monoNatLbOwn γn m ⊢ monoNatAuthOwn γn q n ∗ ⌜m ≤ n⌝ := by
  unfold monoNatAuthOwn monoNatLbOwn
  iintro ⟨H1, #H2⟩
  icombine H1 H2 gives %Hvalid
  iframe H1
  ipureintro; exact ((both_dfrac_valid _ _ _).mp Hvalid).2

/-- (D33) The zero `atomic.Pointer[Configuration]` holds `nil`. -/
theorem ownPointer_zero_cfg (u : Loc) :
    typedPointsto (GF := GF) u (zero_val (sync.atomic.Pointer Configuration)) (DFrac.own 1) ⊢
      sync.atomic.ownPointer (T' := Configuration) u (DFrac.own 1) null := by
  rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef; exact .rfl


/-- The bootstrapped log store's map: the genesis at index 1. -/
theorem genesisStore_m (g : Entry) (k : Nat) :
    (LogAbs.empty.store 1 [g]).m.lookup k = if k = 1 then some g else none := by
  simp only [LogAbs.store, LogAbs.empty, LogAbs.ins, GMap.lookup_insert_eq_iff]
  by_cases h : k = 1
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; rfl

theorem genesisStore_hi (g : Entry) : (LogAbs.empty.store 1 [g]).hi = W64 1 := by
  simp [LogAbs.store, LogAbs.empty]

set_option maxHeartbeats 4000000 in
theorem github_com.hashicorp.raft.NewRaft.wp_proof
    (wp_ValidateConfig : github_com.hashicorp.raft.ValidateConfig.spec (GF := GF) (hG := hG))
    (wp_restoreSnapshot : github_com.hashicorp.raft.Raft.restoreSnapshot.spec (GF := GF) (hG := hG))
    (wp_restoreFromCommittedLogs :
      github_com.hashicorp.raft.Raft.restoreFromCommittedLogs.spec (GF := GF) (hG := hG))
    (wp_setLatestConfiguration :
      github_com.hashicorp.raft.Raft.setLatestConfiguration.spec (GF := GF) (hG := hG))
    (wp_setCommittedConfiguration :
      github_com.hashicorp.raft.Raft.setCommittedConfiguration.spec (GF := GF) (hG := hG))
    (wp_DecodeConfiguration : github_com.hashicorp.raft.DecodeConfiguration.spec (GF := GF) (hG := hG))
    (wp_processConfigurationLogEntry :
      github_com.hashicorp.raft.Raft.processConfigurationLogEntry.spec (GF := GF) (hG := hG))
    (wp_max : github_com.hashicorp.raft.max.spec (GF := GF) (hG := hG))
    (wp_goFunc : github_com.hashicorp.raft.raftState.goFunc.spec (GF := GF) (hG := hG))
    (wp_run : github_com.hashicorp.raft.Raft.run.spec (GF := GF) (hG := hG))
    (wp_runFSM : github_com.hashicorp.raft.Raft.runFSM.spec (GF := GF) (hG := hG))
    (wp_runSnapshots : github_com.hashicorp.raft.Raft.runSnapshots.spec (GF := GF) (hG := hG))
    (wp_processHeartbeat : github_com.hashicorp.raft.Raft.processHeartbeat.spec (GF := GF) (hG := hG))
    (wp_getCommitIndex : github_com.hashicorp.raft.raftState.getCommitIndex.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.NewRaft.spec (GF := GF) (hG := hG) := by
  intro htb cp c fsmI logsI stableI snapsI transI rpcCh γ i rc eof X tid
  wp_start as ⟨Hcp, Hrole0, Hready, Htn0, Hpv0, %Hcfg, #Hrlaw, #Hfsm, %Hnb, #Hlogs, %Hnmono, %HrclCT, #HrclB, #Hstable, #Hsnaps, #Hsnn, #Heof, #Htrans, %Hpv,
    #Hinv, #HIL, #Htie, #HtieC, #Hvoter, #Hdi, Hsv, HstV, HtermV, HcidxV, Happ', Happ, Hcomp, Hpend, ⟨Hpw, Hgst, Hgst', HciA, HregA⟩, Hboot, %Hrec, #Hfirst, %Hg,
    HfsmOwn, Htok⟩
  obtain ⟨Hcfg, Hpvdc, Hlaw⟩ := Hcfg
  obtain ⟨Hcv, ss, Hss, Hgss⟩ := Hg
  obtain ⟨htp, hci, hpend, hcl, hhi1, hhi2, habove, hdplat, hpref, hstg⟩ := Hrec
  ihave #Hglob := pkgGlobals_access $$ Hpkg
  unfold pkgGlobals
  icases Hglob with ⟨⟨%errf, #Herrs⟩, ⟨%kCT, #HkCT, #HkCTs⟩, ⟨%kLVT, #HkLVT, #HkLVTs⟩,
    ⟨%kLVC, #HkLVC, #HkLVCs⟩, #HobsId⟩
  ihave #HstableC := Hstable
  iunfold isStableStoreH at Hstable
  icases Hstable with ⟨#HGetU, #HSetU, #HGet, #HSet⟩
  ihave #HlogsC := Hlogs
  iunfold isLogStoreH at Hlogs
  icases Hlogs with ⟨#HLastIdx, #HFirstIdx, #HGetLog, #HStoreLogs, #HStoreLog, #HDelRange, -⟩
  wp_auto
  wp_apply wp_ValidateConfig $$ [$Hcp] as Hcp
  · ipureintro; exact Hcfg
  -- the current term: the crash state's (no term step pending)
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HGetU $$ HkCTs Htok
  iapply (bootRead_S γ rc i X.A X.lat X.s X.tp X.dp X.D X.A.staged)
  iframe #
  iframe Hsv HstV
  isplitl [Hboot]
  · unfold bootV; iexact Hboot
  iintro Hboot Hsv HstV %X1 %HX1 Htok
  obtain ⟨-, -, hs1, htp1, -, hD1, -, hp1⟩ := HX1
  have htd : termDurOk X1.D X1.s X1.tp := hp1.2.2.2.1
  rw [hD1] at htd ⊢
  rw [hs1, htp1, htp] at htd
  have hct : uint.nat ((X.D.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0)) = X.s.term := by
    rcases htd with ⟨-, h⟩ | ⟨t, h, -⟩ | ⟨h, -⟩ <;> first | exact h | cases h
  generalize hctv : (X.D.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0) = ct at hct
  wp_auto
  -- LastIndex: the largest stored index
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HLastIdx $$ Htok
  iapply (bootRead_L γ rc i X.A X.lat X.s X.tp X.dp X.D X.A.staged)
  iframe #
  iframe Hsv HstV Hboot
  iintro Hboot Hsv HstV %X2 %HX2 Htok
  obtain ⟨hA2, hlat2, hs2, -, hdp2, hD2, -, hp2⟩ := HX2
  rw [hA2]
  wp_auto
  ipersist logs
  -- the last entry stored (none if the store is empty)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ bootV rc X.A X.lat ∗ srvVP rc X.s X.tp X.dp ∗
      stVS rc X.D X.A.staged ∗ rtok tid ∗ (∃ e : GoInterface, err_ptr ↦ e) ∗ ∃ lv : Log, lastLog_ptr ↦ lv ∗
      ⌜lv.Index' = X.A.hi ∧ (X.A.hi = W64 0 → lv.Term' = W64 0) ∧
        (X.A.hi ≠ W64 0 → ∃ e, X.A.m.lookup (uint.nat X.A.hi) = some e ∧ uint.nat lv.Term' = e.term)⌝)))
    $$ [Hboot Hsv HstV Htok lastLog err lastIndex] [-]
  · wp_if_destruct
    · have hne : X.A.hi ≠ W64 0 := by intro h; rw [h] at Hif; simp at Hif
      obtain ⟨e, he⟩ : ∃ e, X.A.m.lookup (uint.nat X.A.hi) = some e := by
        rcases hhi2 with h | h
        · exact absurd h hne
        · exact h
      try wp_auto
      wp_bind (App (App (Val #(methods _ _ _)) _) _)
      iapply HGetLog $$ lastLog Htok
      iapply (bootRead_L γ rc i X.A X.lat X.s X.tp X.dp X.D X.A.staged)
      iframe #
      iframe Hsv HstV Hboot
      iintro Hboot Hsv HstV %X3 %HX3 %err' Hpost Htok
      obtain ⟨hA3, -⟩ := HX3
      rw [hA3] at *
      unfold getLogPost
      rw [he]
      icases Hpost with ⟨%Herr, %lv, lastLog, #HlvIs⟩
      subst Herr
      wp_auto
      unfold logIs
      icases HlvIs with ⟨%h, -⟩
      isplitr; · ipureintro; trivial
      iframe
      ipureintro
      refine ⟨by apply BitVec.eq_of_toNat_eq; simpa using h.1, fun h' => absurd h' hne, fun _ => ⟨e, rfl, h.2.1⟩⟩
    · isplitr; · ipureintro; trivial
      iframe
      ipureintro
      have h0 : X.A.hi = W64 0 := by
        apply BitVec.eq_of_toNat_eq
        have : ¬ (uint.Z (W64 0) < uint.Z X.A.hi) := Hif
        simp at this ⊢; word
      exact ⟨h0.symm, fun _ => rfl, fun h => absurd h0 h⟩
  iintro %v ⟨%hv, Hboot, Hsv, HstV, Htok, ⟨%e0, err⟩, %lv, lastLog, %HlvIdx⟩
  subst hv
  wp_auto
  ihave #HtransC := Htrans
  unfold isTransport
  icases Htrans with ⟨#HrpcCh, #HConsumer, #HLocalAddr, #HEncPeer, #HDecPeer, #HSetHB, #HAEP,
    #HAE, #HRV, #HPV, #HIS, #HTN⟩
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HLocalAddr
  wp_auto
  obtain ⟨hPV, hLID, hi, hNC, hBA, hSkip, hNSR, hMA1, hMA2, hHB1, hHB2, hCT,
    hSI, hLL1, hLL2, hET, hHT, hCT2, hSI2⟩ := Hcfg
  rw [hPV]
  wp_auto
  wp_apply (chan.wp_make1 (V := Loc)) as %applyCh %γapply ⟨#HapplyCh, %HapplyCap, HapplyOwn⟩
  rw [hBA]
  wp_auto
  wp_apply (chan.wp_make2 (V := GoInterface) (W64 128)) as %fsmCh %γfsm ⟨#HfsmCh, %HfsmCap, HfsmOwn⟩
  · ipureintro; decide
  wp_apply (chan.wp_make1 (V := Loc)) as %snapCh %γsnap ⟨#HsnapCh, %HsnapCap, HsnapOwn⟩
  wp_apply (chan.wp_make2 (V := Bool) (W64 1)) as %leaderCh %γlch ⟨#HlchCh, %HlchCap, HlchOwn⟩
  · ipureintro; decide
  wp_apply (chan.wp_make1 (V := Loc)) as %ccCh %γcc ⟨#HccCh, %HccCap, HccOwn⟩
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HConsumer
  wp_auto
  wp_apply (chan.wp_make1 (V := Loc)) as %usCh %γus ⟨#HusCh, %HusCap, HusOwn⟩
  wp_apply (chan.wp_make1 (V := Loc)) as %urCh %γur ⟨#HurCh, %HurCap, HurOwn⟩
  wp_apply (chan.wp_make1 (V := Unit)) as %sdCh %γsd ⟨#HsdCh, %HsdCap, HsdOwn⟩
  wp_apply (chan.wp_make2 (V := Loc) (W64 64)) as %vCh %γv ⟨#HvCh, %HvCap, HvOwn⟩
  · ipureintro; decide
  wp_apply (chan.wp_make2 (V := Loc) (W64 8)) as %cfgsCh %γcfgs ⟨#HcfgsCh, %HcfgsCap, HcfgsOwn⟩
  · ipureintro; decide
  wp_apply (chan.wp_make1 (V := Loc)) as %bsCh %γbs ⟨#HbsCh, %HbsCap, HbsOwn⟩
  wp_apply (wp_map_make1 (K := w64) (V := Loc)) as %obsM HobsM
  wp_apply (chan.wp_make2 (V := Loc) (W64 1)) as %ltCh %γlt ⟨#HltCh, %HltCap, HltOwn⟩
  · ipureintro; decide
  wp_apply (chan.wp_make2 (V := Unit) (W64 1)) as %lnCh %γln ⟨#HlnCh, %HlnCap, HlnOwn⟩
  · ipureintro; decide
  wp_apply (chan.wp_make2 (V := Unit) (W64 1)) as %fnCh %γfn ⟨#HfnCh, %HfnCap, HfnOwn⟩
  · ipureintro; decide
  rw [Hpv]
  -- (#68 H2 R7) `preVoteDisabled` is the configuration's (the transport supports pre-vote)
  wp_join (v := #c.PreVoteDisabled') at (If _ (Val #true) _) with [transportSupportPreVote]
  · cases hpvd : c.PreVoteDisabled' <;> wp_auto <;> wp_join_done
  try wp_auto
  irename «$r0» => Hr
  generalize «$r0_ptr» = r at *
  -- (#68 H2b, helper rp) the `*Raft` returned is not nil
  icases typedPointsto_not_null_dup _ _ _ $$ Hr with ⟨Hr, %Hrnn⟩
  iStructNamed Hr
  -- r.conf.Store(*conf)
  ihave Hconfv := (sync.atomic.ownValue_zero (GF := GF) _ (DFrac.own 1)).mp $$ conf
  wp_apply (sync.atomic.Value.wp_Store _ _ (by simp [interface.mkOk]))
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iframe Hconfv
  isplitr
  · ipureintro; trivial
  iintro Hconfv
  imod Hclose with _
  imodintro
  wp_auto
  -- the leaderLock (needed by setState's setLeader)
  have hb : threadBound GF ≤ 2 ^ 28 := htb.threadBound_le
  imod sync.rwmutex.init_RWMutex (E := ⊤) (nroot.@"rw") (r.[Raft, go!"leaderLock"]) $$ leaderLock
    with ⟨%γLL, #HllIs, HllSt, HllToks⟩
  irename currentTerm => HcurTerm
  iStructNamed raftState
  irename currentTerm => FcurrentTerm
  irename commitIndex => FcommitIndex
  irename lastApplied => FlastApplied
  irename state => Fstate
  -- r.setState(Follower), inlined
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType Raft.ty) (m := go!"setState")]
  wp_call
  unfold Follower
  wp_auto
  wp_apply Raft.setLeader.wp_proofInit $$ [$HllIs $HllSt $leaderAddr $leaderID] as ⟨HllSt, leaderAddr, leaderID⟩
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType Raft.ty) (m := go!"getState")]
  wp_call
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType raftState.ty) (m := go!"getState")]
  wp_call
  wp_auto
  wp_apply sync.atomic.wp_LoadUint32
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists _
  iframe Fstate
  iintro Fstate
  imod Hclose with _
  imodintro
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType raftState.ty) (m := go!"setState")]
  wp_call
  wp_auto
  wp_apply sync.atomic.wp_StoreUint32
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists _
  iframe Fstate
  iintro Fstate
  imod Hclose with _
  imodintro
  wp_auto
  -- r.setCurrentTerm(currentTerm), inlined: the stored term rewritten (an idempotent write), then the atomic
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType Raft.ty) (m := go!"setCurrentTerm")]
  wp_call
  wp_auto
  iunfold stVS at HstV
  ihave ⟨HstV, HstQ⟩ := (ghostVar_split_half rc.dur.st (1 : Qp).half _).1 $$ HstV
  ihave ⟨Hpw, HpwQ⟩ := (ghostVar_split_half rc.dur.pw 1 _).1 $$ Hpw
  wp_bind (App (App (Val #(methods _ _ _)) _) _)
  iapply HSetU $$ HkCTs [HstQ HpwQ]
  · unfold stWin; iright; iright
    iexists _, ct, X.D, X.A.staged
    unfold stVq
    iframe
    ipureintro; exact ⟨rfl, hctv, rfl⟩
  iintro HW
  iunfold stWinB at HW
  icases HW with (⟨%s', %p', -, Hwr, -⟩ | ⟨%vb, %s0, %Hvb, -⟩ | ⟨%kb, %v, %D2, %g2, -, HstQ, HpwQ⟩)
  · unfold winResB
    icases Hwr with ⟨HpwQ, -⟩
    iexfalso; iapply pwWin_none _ _ p' _ $$ [HpwQ Hpw]; iframe
  · cases Hvb.1
  iunfold stVq at HstQ
  icombine HstV HstQ gives %Hag
  obtain ⟨-, Hag⟩ := Hag
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨rfl, rfl⟩ := Hag
  icombine HstV HstQ as HstV
  icombine Hpw HpwQ as Hpw
  iapply (bootRewrite_S γ rc i X.A X.lat X.s X.tp X.dp X.D X.A.staged _ ct rfl hctv)
  iframe #
  iframe Hboot Hsv
  isplitl [HstV]
  · unfold stVS; iexact HstV
  isplitl [Hpw]
  · iexact Hpw
  iintro Hboot Hsv HstV Hpw
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType raftState.ty) (m := go!"setCurrentTerm")]
  wp_call
  wp_auto
  wp_apply sync.atomic.wp_StoreUint64
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists _
  iframe FcurrentTerm
  iintro FcurrentTerm
  imod Hclose with _
  imodintro
  wp_auto
  -- the raft-local ghost state and the FSM channel
  imod ghostVar_alloc ((0, 0) : Nat × Nat) with ⟨%γll, Hgll⟩
  icases (ghostVar_split_half γll 1 ((0, 0) : Nat × Nat)).mp $$ Hgll with ⟨Hgll, Hgll'⟩
  imod dghostVar_alloc (some ((W64 0, W64 0, W64 0, W64 0) : w64 × w64 × w64 × w64)) with ⟨%γllb, Hllb⟩
  icases dghostVar_halves' γllb _ $$ Hllb with ⟨Hllb, Hllb'⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Nat) with ⟨%γb, Hgb⟩
  imod ghost_map_alloc_empty (K := Loc × SID) (V := Unit) with ⟨%γvtok, Hvtok⟩
  imod ghost_map_alloc_empty (K := Loc) (V := Nat × Snap) with ⟨%γvreg, Hvreg⟩
  imod ghost_map_alloc_empty (K := Loc) (V := Unit) with ⟨%γvlive, Hvlive⟩
  imod ghost_map_alloc_empty (K := Loc) (V := Unit) with ⟨%γvnm, Hvnm⟩
  icases (ghostMapAuth_halves γvnm (∅ : GMap Loc Unit)).mp $$ Hvnm with ⟨Hvnm, Hvnm'⟩
  imod ghostVar_alloc false with ⟨%γob, Hob⟩
  imod ghostVar_alloc false with ⟨%γcft, Hcft⟩
  icases (ghostVar_split_half γcft 1 false).mp $$ Hcft with ⟨Hcft, Hcft'⟩
  let rc0 : RCtx GF := { rc with names := ⟨γll, γllb, latIdx X.lat, ⟨γfsm, γll, γll⟩, γb, γvtok, γvreg, γvlive, γvnm, γob, γcft⟩ }
  imod start_spsc fsmCh (fsmP γ rc0 i) (fun _ => iprop(False)) γfsm $$ HfsmCh [HfsmOwn]
    with ⟨%γspsc, #HfsmSpsc, HfsmProd, HfsmCons⟩
  · iright; iexact HfsmOwn
  let rc' : RCtx GF := { rc with names := ⟨γll, γllb, latIdx X.lat, γspsc, γb, γvtok, γvreg, γvlive, γvnm, γob, γcft⟩ }
  have hfsmP : fsmP γ rc0 i = fsmP γ rc' i := rfl
  rw [hfsmP] at *
  -- lastLock, its fields pinned by NewRaft (`llb`)
  imod sync.init_Mutex (lastLockInv r γ rc' i) ⊤ _ $$ lastLock [lastLogIndex lastLogTerm lastSnapshotIndex
    lastSnapshotTerm Hgll' Hllb'] with #HlastLock
  · inext; unfold lastLockInv
    rw [show (zeroValDef : raftState).lastLogIndex' = W64 0 from rfl,
      show (zeroValDef : raftState).lastLogTerm' = W64 0 from rfl,
      show (zeroValDef : raftState).lastSnapshotIndex' = W64 0 from rfl,
      show (zeroValDef : raftState).lastSnapshotTerm' = W64 0 from rfl]
    iexists _, _, _, _
    iframe lastLogIndex lastLogTerm lastSnapshotIndex lastSnapshotTerm
    isplitl [Hgll']
    · rw [show uint.nat (W64 0) = 0 from rfl]; iexact Hgll'
    isplitr
    · ileft; ipureintro; rfl
    iright; iexact Hllb'
  -- r.setLastLog(lastLog.Index, lastLog.Term), inlined (the fields pinned)
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType Raft.ty) (m := go!"setLastLog")]
  wp_call
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType raftState.ty) (m := go!"setLastLog")]
  wp_call
  wp_auto
  icases HlastLock with ⟨%γHlastLock, #HlastLock⟩
  wp_apply sync.Mutex.wp_Lock $$ [$HlastLock] as ⟨Hlocked, HR⟩
  iunfold lastLockInv at HR
  icases HR with ⟨%li0, %lt0, %si0, %st0, HlI, HlT, HsI, HsT, Hgll', #Hsn, Hb⟩
  icases Hb with (Hb | Hb)
  · icombine Hb Hllb gives %Hag; cases Hag.2
  icombine Hb Hllb gives %Hag
  obtain ⟨-, Hag⟩ := Hag
  simp only [Option.some.injEq, Prod.mk.injEq] at Hag
  obtain ⟨h1, h2, h3, h4⟩ := Hag
  subst li0 lt0 si0 st0
  wp_auto
  imod ghostVar_update_halves (uint.nat lv.Index', uint.nat lv.Term') γll _ _ $$ Hgll Hgll' with ⟨Hgll, Hgll'⟩
  imod dghostVar_update_halves (some (lv.Index', lv.Term', W64 0, W64 0)) _ _ _ $$ Hb Hllb with ⟨Hb, Hllb⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$HlastLock $Hlocked HlI HlT HsI HsT Hgll' Hb]
  · inext; unfold lastLockInv
    iexists _, _, _, _
    iframe HlI HlT HsI HsT
    isplitl [Hgll']
    · iexact Hgll'
    isplitr
    · ileft; ipureintro; rfl
    iright; iexact Hb
  -- the lastApplied cell (at 0)
  imod inv_alloc appliedN ⊤ iprop(∃ a : w64,
      r.[Raft, go!"raftState"].[raftState, go!"lastApplied"] ↦ a ∗
      monoNatAuthOwn rc'.dur.applied (1 : Qp).half (uint.nat a))
    $$ [FlastApplied Happ'] with #HappliedCell
  · inext; iexists _; iframe FlastApplied
    rw [show uint.nat (zeroValDef : raftState).lastApplied' = 0 from rfl]; iexact Happ'
  -- restore the latest snapshot
  imod (sync.atomic.ownValue_dfractional (GF := GF) _ _).dfractional_persist (DFrac.own 1) $$ Hconfv
    with #Hconfv
  ipersist snapshots
  ipersist fsm
  ihave Hlp0 := ownPointer_zero_cfg _ $$ latestConfiguration
  ihave Hboot : (bootV rc' X.A X.lat : IProp GF) $$ [Hboot]
  · unfold bootV; iexact Hboot
  have hdur : rc'.dur = rc.dur := rfl
  ihave Hsv : (srvVP rc' X.s X.tp X.dp : IProp GF) $$ [Hsv]
  · unfold srvVP; rw [hdur]; iexact Hsv
  ihave Hpend : (ghostVar rc'.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) : IProp GF) $$ [Hpend]
  · rw [hdur]; iexact Hpend
  ihave Happ : (monoNatAuthOwn rc'.dur.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝ : IProp GF) $$ [Happ]
  · rw [hdur]; iexact Happ
  ihave #Hfsm' : (isFSM fsmI γ rc'.hk i rc'.fsmOwn rc'.respP rc'.snapP (cidxLb rc') : IProp GF) $$ []
  · rw [show (cidxLb rc' : Nat → IProp GF) = cidxLb rc from rfl]; iexact Hfsm
  wp_apply (wp_restoreSnapshot r γ i rc' c snapsI fsmI eof X.A X.lat X.s X.tp X.dp lv.Index' lv.Term'
      (zero_val Configuration) (zero_val Configuration) (W64 0) (W64 0) null tid)
    $$ [$Hboot $Hpend $Hsv $Happ $Hllb configurations $Hlp0 $HfsmOwn $Htok]
    as ⟨Hboot, Hpend, Hsv, Htok, #Hlat, Hres⟩
  · iframe #
    isplitr; · ipureintro; exact hNSR
    isplitr; · rw [show snapWin γ rc' i = snapWin γ rc i from rfl]; iexact Hsnaps
    isplitr; · rw [show srvDurInvRaw γ rc' i = srvDurInvRaw γ rc i from rfl]; iexact Hdi
    isplitr; · unfold appliedCell; iexact HappliedCell
    rw [show (zero_val configurations : configurations) = configurations.mk (zero_val Configuration) (W64 0)
      (zero_val Configuration) (W64 0) from rfl]
    iexact configurations
  -- the boot reads' facts of the crash state
  obtain ⟨hlog2, -, hvm2, -, -, ⟨hlod2, -, -⟩, -, -, hdpl2⟩ := hp2
  rw [hA2, hs2] at hlog2
  rw [hD2, hs2] at hvm2
  rw [hdp2] at hlod2
  rw [hdp2, hlat2] at hdpl2
  imod (restore_unify (GF := GF) γ rc' i (E := ⊤) r X.lat X.dp lv.Index' lv.Term') $$ [$Hlat $Hres]
    with ⟨Happ, Hlb, Hllb, ⟨%ccfg0, %cfg0, %cidx0, %li0, %p0, Hcfgs, %Hcb, Hlp, Hpc⟩, Hfsm0⟩
  ihave #Hdi' : (srvDurInvRaw γ rc' i : IProp GF) $$ []
  · rw [show srvDurInvRaw γ rc' i = srvDurInvRaw γ rc i from rfl]; iexact Hdi
  -- the pending discard's facts, the latest's lower bound, gprot's facts of the crash state
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave H1 := bootDpRes (GF := GF) γ rc' i (E := ⊤) (fun _ _ => CoPset.mem_full) X.A X.lat X.s X.tp X.dp
    $$ [$Hdi' $Hboot $Hsv]
  imod H1 $$ Hnc with ⟨Hnc, Hboot, Hsv, #Hdpr, #Hlatlb⟩
  ihave H1' := bootLoLb (GF := GF) γ rc' i (E := ⊤) (fun _ _ => CoPset.mem_full) X.A X.lat X.s X.tp X.dp
    $$ [$Hdi' $Hboot $Hsv]
  imod H1' $$ Hnc with ⟨Hnc, Hboot, Hsv, %lo0, #Hlo0, %hlog0⟩
  ihave H2 := bootPeek (GF := GF) γ rc' i (E := ⊤) (fun _ _ => CoPset.mem_full) X.A X.lat X.s X.tp X.dp
    iprop(⌜bootF γ X.s X.lat X.dp⌝) $$ [$Hdi' $Hboot $Hsv $Hpend]
  · iintro %X3 %HX3 #Hdl Hown
    rw [HX3.2.2.1]
    iapply (boot_facts (GF := GF) γ rc' i gprotN_durN X.s X.lat X.dp Hcv hdplat) $$ [$Hinv $Hown $Hlat $Hdl $Hdpr]
  imod H2 $$ Hnc with ⟨Hnc, Hboot, Hsv, Hpend, %HF⟩
  iframe Hnc
  imodintro
  -- fix 2: the latest snapshot
  wp_bind (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"getLastSnapshot")) (Val #()))
  iapply (getLastSnapshot_pinned (GF := GF) γ rc' i r lv.Index' lv.Term' (latIdxW X.lat) (latTermW X.lat))
  iframe Hllb
  iframe #
  iintro Hllb
  wp_auto
  -- the main goroutine's views, over rc'
  generalize hDg : ({ ints := X.D.ints.insert (go!"CurrentTerm" : List w8) ct, bytes := X.D.bytes } : StableAbs) = D'
    at *
  have hvmD : voteMatches D' X.s := by
    rw [← hDg]; unfold voteMatches
    rw [GMap.lookup_insert_ne _ _ (by decide)]; exact hvm2
  ihave Hpw : (ghostVar rc'.dur.pw 1 (none : Option Pend) : IProp GF) $$ [Hpw]
  · rw [hdur]; iexact Hpw
  ihave HstV : (stVS rc' D' X.A.staged : IProp GF) $$ [HstV]
  · unfold stVS; rw [hdur]; iexact HstV
  ihave Hcomp : (monoNatAuthOwn rc'.dur.comp (1 : Qp).half X.c : IProp GF) $$ [Hcomp]
  · rw [hdur]; iexact Hcomp
  ihave Hgll : (ghostVar rc'.names.lastLog (1 : Qp).half (uint.nat lv.Index', uint.nat lv.Term') : IProp GF) $$ [Hgll]
  · iexact Hgll
  obtain ⟨hlen0, hdl0, hents0, hdpd0, hdpn0⟩ := HF
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
      fixPost (GF := GF) rc' false X.lat D' X.A.staged X.s.term lastLog_ptr ∗ rtok tid ∗ r_ptr ↦ r ∗
      (match X.lat with | none => iprop(True) | some (m, _) => applLb rc' (uint.nat m.Index')))))
    $$ [Hboot Hsv Hpend Hpw HstV Hcomp Happ Hllb Hgll lastLog Htok r snapIdx snapTerm Hlb] [-]
  · rw [htp]
    rcases hL : X.lat with _ | ⟨m, b⟩
    · -- no snapshot: nothing to discard
      have hdpN : X.dp = none := by
        rcases hd : X.dp with _ | d
        · rfl
        · obtain ⟨m, b, h, -⟩ := hdpl2 d hd; rw [hL] at h; cases h
      rw [hdpN]
      simp only [latIdxW, latTermW]
      wp_if_destruct
      · exfalso; simp at Hif
      icases Happ with (Happ | %hd)
      rotate_left
      · obtain ⟨d, hd⟩ := hd; cases hd
      isplitr; · ipureintro; trivial
      iframe Htok r
      unfold fixPost
      simp only [latIdxW, latTermW, latIdx]
      iexists X.s, X.A, lv, X.c
      iframe
      ipureintro
      have habove' := habove
      rw [hL] at habove' hcl
      obtain ⟨h1, h2⟩ := lastLog_of_hi X.A X.s.log 0 lv hlog2.1 hhi1 hhi2 habove' HlvIdx (Nat.zero_le _)
      simp only [latIdx] at hcl habove'
      exact ⟨rfl, hci, hvmD, hstg, Nat.zero_le _, hcl, habove', Or.inl ⟨h1, h2, Nat.zero_le _⟩⟩
    · simp only [latIdxW, latTermW]
      iunfold latFacts at Hlat
      icases Hlat with ⟨-, ⟨%e, #HCe, %He⟩, -, -, -⟩
      wp_if_destruct
      rotate_left
      · exfalso; apply Hif; have := He.2; word
      icases Hfirst with (%hn | #HFI)
      · cases hn.1
      iunfold isLogStoreFirst at HFI
      simp only [Hif, decide_true]
      wp_auto
      have habove' := habove
      rw [hL] at habove' hcl hdplat hpref hdpn0
      simp only [latIdx, latTerm] at habove' hcl hdplat hpref hdpn0 hdpd0
      rw [show rc.ownL = rc'.ownL from rfl]
      rcases hdp : X.dp with _ | d
      · -- no discard pending: the store holds the snapshot's entry, or nothing at or below it
        obtain ⟨hxd, hex⟩ := hdpn0 hdp
        obtain ⟨e', he', he't⟩ := hex (by simp)
        wp_bind (App (Val #(methods _ _ _)) _)
        iapply HFI $$ Htok
        iapply (bootRead_L (GF := GF) γ rc' i X.A (some (m, b)) X.s none none D' X.A.staged)
        iframe #
        iframe Hsv HstV Hboot
        iintro Hboot Hsv HstV %X4 %HX4 %r0 %Hr0 Htok
        rw [HX4.1] at Hr0
        wp_auto
        rcases Hr0 with ⟨hr0, hA0⟩ | ⟨hr0s, hr0m⟩
        · -- an empty store: the log is the snapshot's prefix (nothing above it stored)
          wp_if_destruct
          · exfalso; word
          try simp only [Hif, decide_false]
          try wp_auto
          isplitr; · ipureintro; trivial
          iframe Htok r Hlb
          unfold fixPost
          simp only [latIdxW, latTermW, latIdx, latTerm]
          iexists X.s, X.A, lv, X.c
          icases Happ with (Happ | %hd)
          rotate_left
          · obtain ⟨d, hd⟩ := hd; cases hd
          iframe
          ipureintro
          have hhi0 : X.A.hi = W64 0 := by
            rcases hhi2 with h | ⟨e2, h⟩
            · exact h
            · rw [hA0] at h; simp at h
          have hlx : X.s.log.length = uint.nat m.Index' := by
            have h1 := (proto.ent_le_length he').2
            rcases Nat.lt_or_ge (uint.nat m.Index') X.s.log.length with hlt | hge'
            · have h2 := habove' X.s.log.length hlt (Nat.le_refl _)
              obtain ⟨e3, he3⟩ := proto.ent_isSome X.s.log X.s.log.length (by omega) (Nat.le_refl _)
              rw [he3, hA0] at h2; simp at h2
            · omega
          refine ⟨rfl, hci, hvmD, hstg, hxd, hcl, habove', Or.inr ⟨by trivial, ?_, hlx, ?_⟩⟩
          · rw [HlvIdx.1, hhi0]; have := He.2; simp; omega
          · unfold lastTerm; rw [hlx, proto.termAt_of_ent he', he't]
        · -- a store with a smallest key `r0`
          obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp hr0s
          have hr0pos : 0 < uint.nat r0 := (proto.ent_le_length (hlog2.1 _ _ he0)).1
          have hge : uint.nat m.Index' ≤ uint.nat X.A.hi := by
            by_cases hle : uint.nat r0 ≤ uint.nat m.Index'
            · obtain ⟨e2, he2⟩ := hpref hdp _ _ he0 hle
              exact hhi1 _ _ he2
            · have := hhi1 _ _ he0; omega
          obtain ⟨hlI, hlT⟩ := lastLog_of_hi X.A X.s.log _ lv hlog2.1 hhi1 hhi2 habove' HlvIdx hge
          wp_if_destruct
          rotate_left
          · exfalso; apply Hif; word
          try simp only [Hif, decide_true]
          try wp_auto
          wp_if_destruct
          · -- the store holds the snapshot's entry, of the snapshot's term: kept
            obtain ⟨e2, he2⟩ := hpref hdp _ _ he0 (by word)
            have he2' : e2 = e' := by have := hlog2.1 _ _ he2; rw [he'] at this; cases this; rfl
            subst he2'
            wp_bind (App (App (Val #(methods _ _ _)) _) _)
            iapply HGetLog $$ «at» Htok
            iapply (bootRead_L (GF := GF) γ rc' i X.A (some (m, b)) X.s none none D' X.A.staged)
            iframe #
            iframe Hsv HstV Hboot
            iintro Hboot Hsv HstV %X5 %HX5 %err' Hpost Htok
            rw [HX5.1]
            unfold getLogPost
            rw [he2]
            icases Hpost with ⟨%Herr, %lva, Hat, #Hlva⟩
            subst Herr
            unfold logIs
            icases Hlva with ⟨%hlva, -⟩
            have hTa : lva.Term' = m.Term' := by
              apply BitVec.eq_of_toNat_eq
              have := hlva.2.1; rw [he't] at this; simpa using this
            wp_auto
            wp_if_destruct
            all_goals try (exfalso; simp [hTa] at Hif; done)
            isplitr; · ipureintro; trivial
            iframe Htok r Hlb
            unfold fixPost
            simp only [latIdxW, latTermW, latIdx, latTerm]
            iexists X.s, X.A, lv, X.c
            icases Happ with (Happ | %hd)
            rotate_left
            · obtain ⟨d, hd⟩ := hd; cases hd
            iframe
            ipureintro
            refine ⟨rfl, hci, hvmD, hstg, hxd, hcl, habove', Or.inl ⟨hlI, hlT, ?_⟩⟩
            rw [HlvIdx.1]; exact hge
          · try simp only [Hif, decide_false]
            try wp_auto
            isplitr; · ipureintro; trivial
            iframe Htok r Hlb
            unfold fixPost
            simp only [latIdxW, latTermW, latIdx, latTerm]
            iexists X.s, X.A, lv, X.c
            icases Happ with (Happ | %hd)
            rotate_left
            · obtain ⟨d, hd⟩ := hd; cases hd
            iframe
            ipureintro
            refine ⟨rfl, hci, hvmD, hstg, hxd, hcl, habove', Or.inl ⟨hlI, hlT, ?_⟩⟩
            rw [HlvIdx.1]; exact hge
      · -- a discard pending (an install's, crashed between its snapshot's close and its log's discard): finish it
        obtain ⟨hxd, htd⟩ := hdplat d hdp
        have hdur := hdpd0 d hdp
        have hlo := hlod2 d hdp
        iunfold dpRes at Hdpr
        icases Hdpr with ⟨#Hae, #Hld, %Hdpp⟩
        have hpre : pendPre γ i X.s (.discard d) := Hdpp
        ihave Hph : (pendHyps γ i X.s (.discard d) : IProp GF) $$ []
        · simp only [pendHyps]; iframe #
        simp only [latIdxD] at *
        ihave #Hll : (latLb rc' d.x : IProp GF) $$ []
        · rw [← hxd]; iexact Hlatlb
        ihave #Hlb' : (applLb rc' d.x : IProp GF) $$ [Hlb]
        · rw [← hxd]; iexact Hlb
        iclear Happ
        by_cases hAe : X.A.m = ∅
        · -- an empty store: the discard fires at `FirstIndex` (ghostly)
          wp_bind (App (Val #(methods _ _ _)) _)
          iapply HFI $$ Htok
          iapply (bootRead_L_discard (GF := GF) γ rc' i X.A (some (m, b)) X.s d X.c hAe)
          iframe #
          iframe Hboot Hsv Hpend Hcomp
          iintro %s' Hboot Hsv Hpend Hcomp #Hdx %Hs' #HCs ⟨%a, Happ, %ha⟩ %r0 %Hr0 Htok
          wp_auto
          have hr0 : uint.nat r0 = 0 := by
            rcases Hr0 with ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · rw [hAe] at h; simp at h
          wp_if_destruct
          all_goals try (exfalso; word; done)
          try simp only [Hif, decide_false]
          try wp_auto
          ihave #Hlbu : (monoNatLbOwn rc'.dur.applied d.x : IProp GF) $$ []
          · unfold applLb at *; iexact Hlb'
          ihave ⟨Happ, %hle⟩ := monoNatAuth_lb_le _ _ _ _ $$ [$Happ $Hlbu]
          obtain ⟨hl', hlt', hd', ht', hvt', hvc', hcx'⟩ := Hs'
          have haeq : a = uint.nat m.Index' := by omega
          subst haeq
          isplitr; · ipureintro; trivial
          iframe Htok r Hlb
          unfold fixPost
          simp only [latIdxW, latTermW, latIdx, latTerm]
          iexists s', X.A, lv, d.x
          iunfold srvV at Hsv
          unfold srvVP
          iframe
          ipureintro
          have hhi0 : X.A.hi = W64 0 := by
            rcases hhi2 with h | ⟨e2, h⟩
            · exact h
            · rw [hAe] at h; simp at h
          have hvm' : voteMatches D' s' := by
            unfold voteMatches at hvmD ⊢; rw [hvt', hvc', ht']; exact hvmD
          refine ⟨ht', by rw [hcx']; exact hci, hvm', by omega, by omega, by omega, ?_,
            Or.inr ⟨by trivial, ?_, by omega, by omega⟩⟩
          · intro k hk1 hk2; omega
          · rw [HlvIdx.1, hhi0]; have := He.2; simp; omega
        · -- a store with entries: `FirstIndex` is its smallest key, at most the snapshot's index
          wp_bind (App (Val #(methods _ _ _)) _)
          iapply HFI $$ Htok
          iapply (bootRead_L (GF := GF) γ rc' i X.A (some (m, b)) X.s none (some d) D' X.A.staged)
          iframe #
          iframe Hsv HstV Hboot
          iintro Hboot Hsv HstV %X4 %HX4 %r0 %Hr0 Htok
          rw [HX4.1] at Hr0
          wp_auto
          obtain ⟨hr0s, hr0m⟩ : (X.A.m !! uint.nat r0).isSome ∧ ∀ k e, X.A.m !! k = some e → uint.nat r0 ≤ k := by
            rcases Hr0 with ⟨-, h⟩ | h
            · exact absurd h hAe
            · exact h
          obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp hr0s
          have hr0pos : 0 < uint.nat r0 := (proto.ent_le_length (hlog2.1 _ _ he0)).1
          have hr0x : uint.nat r0 ≤ d.x := by
            rcases Nat.lt_or_ge X.s.log.length d.x with hlt | hge'
            · have := (proto.ent_le_length (hlog2.1 _ _ he0)).2; omega
            · obtain ⟨e3, he3⟩ := proto.ent_isSome X.s.log d.x Hdpp.2.1 hge'
              have h3 := hlog2.2.1 d.x hlo hge'
              rw [he3] at h3
              exact hr0m _ _ h3
          wp_if_destruct
          all_goals try (exfalso; word; done)
          try simp only [Hif, decide_true]
          try wp_auto
          wp_if_destruct
          all_goals try (exfalso; word; done)
          try simp only [Hif, decide_true]
          try wp_auto
          -- the store's entry at the snapshot's index, if any, is not the snapshot's (else the log would match it)
          wp_bind (If (App (Val (GoInstruction (GoUnOp GoNot go.bool))) _) _ _)
          iapply (wp_wand (Φ := fun v => iprop(⌜v = #true⌝ ∗ bootV rc' X.A (some (m, b)) ∗
              srvVP rc' X.s none (some d) ∗ stVS rc' D' X.A.staged ∗ rtok tid ∗ snapTerm_ptr ↦ m.Term')))
            $$ [Hboot Hsv HstV Htok «at» snapTerm] [-]
          · wp_bind (App (App (Val #(methods _ _ _)) _) _)
            iapply HGetLog $$ «at» Htok
            iapply (bootRead_L (GF := GF) γ rc' i X.A (some (m, b)) X.s none (some d) D' X.A.staged)
            iframe #
            iframe Hsv HstV Hboot
            iintro Hboot Hsv HstV %X5 %HX5 %err' Hpost Htok
            rw [HX5.1]
            unfold getLogPost
            rcases hgl : X.A.m !! uint.nat m.Index' with _ | e2
            · icases Hpost with ⟨%Herr, -, -⟩
              cases err'
              all_goals try (exfalso; exact Herr rfl; done)
              wp_auto
              iframe
              ipureintro; trivial
            · icases Hpost with ⟨%Herr, %lva, Hat, #Hlva⟩
              subst Herr
              unfold logIs
              icases Hlva with ⟨%hlva, -⟩
              have hTa : lva.Term' ≠ m.Term' := by
                intro hT
                apply Hdpp.2.2
                have he2 := hlog2.1 _ _ hgl
                rw [← hxd, ← htd]
                right
                refine ⟨(proto.ent_le_length he2).2, ?_⟩
                rw [proto.termAt_of_ent he2, ← hlva.2.1, hT]
              wp_auto
              iframe
              ipureintro
              simp [hTa]
          iintro %v ⟨%hv, Hboot, Hsv, HstV, Htok, snapTerm⟩
          subst hv
          wp_auto
          -- `DeleteRange(first, lastLog.Index)`: the discard
          have hlvhi : lv.Index' = X.A.hi := HlvIdx.1
          have hhiL : uint.nat X.A.hi ≤ X.s.log.length := by
            rcases hhi2 with h | ⟨e2, h⟩
            · rw [h]; simp
            · exact (proto.ent_le_length (hlog2.1 _ _ h)).2
          have hall : ∀ k e, X.A.m !! k = some e → uint.nat r0 ≤ k ∧ k ≤ uint.nat lv.Index' := by
            intro k e h; rw [hlvhi]; exact ⟨hr0m _ _ h, hhi1 _ _ h⟩
          -- the range covers the store (`discLo`): with an exact `FirstIndex` (`fx`), every key is in
          -- `max lo 1..|log|`, both ends stored, so `first ≤ max lo 1` and `|log| ≤ lastLog.Index`
          have hcov : rc'.fx = false ∨ (X.s.log.length ≤ uint.nat lv.Index' ∧
              (uint.nat r0 ≤ 1 ∨ uint.nat r0 ≤ lo0)) := by
            rcases hfx : rc'.fx with _ | _
            · exact Or.inl rfl
            · right
              rw [hfx] at hlog0
              have hlr : lo0 ≤ uint.nat r0 := hlog0.2.2 rfl _ _ he0
              have hrL := proto.ent_le_length (hlog0.1 _ _ he0)
              obtain ⟨eL, heL⟩ := proto.ent_isSome X.s.log X.s.log.length (by omega) (Nat.le_refl _)
              have hkL := hlog0.2.1 X.s.log.length (by omega) (Nat.le_refl _)
              rw [heL] at hkL
              obtain ⟨ej, hej⟩ := proto.ent_isSome X.s.log (Max.max lo0 1) (by omega) (by omega)
              have hkj := hlog0.2.1 (Max.max lo0 1) (by omega) (by omega)
              rw [hej] at hkj
              have h1 := (hall _ _ hkL).2
              have h2 := (hall _ _ hkj).1
              exact ⟨h1, by omega⟩
          -- (#68 H2b, helper hc: N1) a latest snapshot, so the hook `noSnap` is off
          iapply wp_ncfupd _ _ rfl
          iintro Hnc
          imod (bootV_noSnap γ rc' i X.A (some (m, b)) (by simp)) $$ [$Hdi' $Hsnn $Hboot] Hnc with ⟨Hnc, Hboot, %hns⟩
          iframe Hnc
          imodintro
          ihave #Hdlo : (discLo rc' X.s (.discard d) (.del true (uint.nat r0) (uint.nat lv.Index')) : IProp GF) $$ []
          · simp only [discLo]
            isplitl []; · ipureintro; exact hns
            rcases hcov with hf | ⟨hmx, hmn | hmn⟩
            · ileft; ipureintro; exact hf
            · iright; isplitl []; · ipureintro; exact hmx
              ileft; ipureintro; exact hmn
            · iright; isplitl []; · ipureintro; exact hmx
              iright; unfold loLb at *; iapply monoNatLbOwn_le _ hmn $$ Hlo0
          wp_bind (App (App (Val #(methods _ _ _)) _) _)
          ihave #Hpeek := logPeek_raw γ rc' i $$ Hdi'
          iapply (wp_wand (Φ := fun v => iprop(rtok tid ∗ ⌜v = #interface.nil⌝ ∗
              ∃ (s' : SState) (hi' : w64) (a : Nat), ghostVar rc'.dur.pw 1 (none : Option Pend) ∗ srvV rc' s' ∗
                stVS rc' D' X.A.staged ∗ ghostVar rc'.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
                monoNatAuthOwn rc'.dur.comp (1 : Qp).half d.x ∗ monoNatAuthOwn rc'.dur.applied (1 : Qp).half a ∗
                ⌜a ≤ d.x⌝ ∗
                ⌜s'.log.length = d.x ∧ lastTerm s'.log = d.st ∧ s'.dur.1 = d.x ∧ s'.term = X.s.term ∧
                  s'.vterm = X.s.vterm ∧ s'.vcand = X.s.vcand ∧ s'.cidx = X.s.cidx⌝ ∗
                bootV rc' (X.A.delete (uint.nat r0) (uint.nat lv.Index') hi') (some (m, b)))))
            $$ [Hboot Hsv HstV Hpend Hcomp Hpw Hph Htok] [-]
          · imod (bootDiscard_win (GF := GF) γ rc' i X.A (some (m, b)) X.s d D' X.A.staged (uint.nat r0)
              (uint.nat lv.Index') X.c hpre hall
              iprop(rtok tid -∗ rtok tid ∗ ⌜(#interface.nil : val) = #interface.nil⌝ ∗
                ∃ (s' : SState) (hi' : w64) (a : Nat), ghostVar rc'.dur.pw 1 (none : Option Pend) ∗ srvV rc' s' ∗
                stVS rc' D' X.A.staged ∗ ghostVar rc'.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
                monoNatAuthOwn rc'.dur.comp (1 : Qp).half d.x ∗ monoNatAuthOwn rc'.dur.applied (1 : Qp).half a ∗
                ⌜a ≤ d.x⌝ ∗
                ⌜s'.log.length = d.x ∧ lastTerm s'.log = d.st ∧ s'.dur.1 = d.x ∧ s'.term = X.s.term ∧
                  s'.vterm = X.s.vterm ∧ s'.vcand = X.s.vcand ∧ s'.cidx = X.s.cidx⌝ ∗
                bootV rc' (X.A.delete (uint.nat r0) (uint.nat lv.Index') hi') (some (m, b))))
              $$ Hinv HIL Hdi' Hboot Hpw Hsv HstV Hph Hpend Hcomp Hll Hlb' Hdlo []
              with ⟨HW, Hau⟩
            · iintro Hpw %s' %hi' Hsv HstV Hpend Hcomp #Hdx %Hs' #HCs ⟨%a, Happ, %ha⟩ Hboot
              imodintro
              iintro Htok
              iframe Htok
              isplitr; · ipureintro; rfl
              iexists s', hi', a
              iframe
              ipureintro; exact ⟨ha, Hs'⟩
            rw [show logWin γ rc i = logWin γ rc' i from rfl]
            iapply HDelRange $$ %true %r0 %lv.Index' %tid [] Htok Hpeek HW
            · ipureintro
              rw [hlvhi]; omega
            iexact Hau
          iintro %v ⟨Htok, %hv, %s', %hi', %a, Hpw, Hsv, HstV, Hpend, Hcomp, Happ, %ha, %Hs', Hboot⟩
          subst hv
          wp_auto
          wp_bind (App (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"setLastLog")) _) _)
          iapply (setLastLog_pinned (GF := GF) γ rc' i r lv.Index' lv.Term' m.Index' m.Term' m.Index' m.Term')
          iframe Hllb Hgll
          iframe #
          iintro Hllb Hgll
          wp_auto
          ihave #Hlbu : (monoNatLbOwn rc'.dur.applied d.x : IProp GF) $$ []
          · unfold applLb at *; iexact Hlb'
          ihave ⟨Happ, %hle⟩ := monoNatAuth_lb_le _ _ _ _ $$ [$Happ $Hlbu]
          obtain ⟨hl', hlt', hd', ht', hvt', hvc', hcx'⟩ := Hs'
          have haeq : a = uint.nat m.Index' := by omega
          subst haeq
          isplitr; · ipureintro; trivial
          iframe Htok r Hlb
          unfold fixPost
          simp only [latIdxW, latTermW, latIdx, latTerm]
          iexists s', _, _, d.x
          iframe lastLog
          simp only
          iunfold srvV at Hsv
          unfold srvVP
          iframe
          ipureintro
          have hvm' : voteMatches D' s' := by
            unfold voteMatches at hvmD ⊢; rw [hvt', hvc', ht']; exact hvmD
          refine ⟨ht', by rw [hcx']; exact hci, hvm', by omega, by omega, by omega, ?_, Or.inl ⟨by omega, by omega, by omega⟩⟩
          intro k hk1 hk2; omega
  iintro %v ⟨%hv, Hfix, Htok, r, Hlb⟩
  subst hv
  wp_auto
  -- fix 4: lastLog raised to the snapshot's last entry when below
  iunfold fixPost at Hfix
  icases Hfix with ⟨%s1, %A1, %lv1, %c1, Hboot, Hsv, Hpend, Hpw, HstV, Hcomp, Happ, Hllb, Hgll, lastLog, %Hf1⟩
  wp_bind (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"getLastSnapshot")) (Val #()))
  iapply (getLastSnapshot_pinned (GF := GF) γ rc' i r lv1.Index' lv1.Term' (latIdxW X.lat) (latTermW X.lat))
  iframe Hllb
  iframe #
  iintro Hllb
  wp_auto
  obtain ⟨ht1, hci1, hvm1, hg1, hx1, hc1, hab1, hl1⟩ := Hf1
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
      fixPost (GF := GF) rc' true X.lat D' X.A.staged X.s.term lastLog_ptr ∗ r_ptr ↦ r)))
    $$ [Hboot Hsv Hpend Hpw HstV Hcomp Happ Hllb Hgll lastLog r snapIdx snapTerm] [-]
  · wp_if_destruct
    · -- below: the log is the snapshot's prefix
      have hl2 : uint.nat lv1.Index' < latIdx X.lat ∧ s1.log.length = latIdx X.lat ∧
          lastTerm s1.log = latTerm X.lat := by
        rcases hl1 with ⟨-, -, h⟩ | ⟨-, h⟩
        · exfalso; rw [← latIdxW_nat] at h; word
        · exact h
      try wp_auto
      wp_bind (App (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"setLastLog")) _) _)
      iapply (setLastLog_pinned (GF := GF) γ rc' i r lv1.Index' lv1.Term' (latIdxW X.lat) (latTermW X.lat)
        (latIdxW X.lat) (latTermW X.lat))
      iframe Hllb Hgll
      iframe #
      iintro Hllb Hgll
      wp_auto
      isplitr; · ipureintro; trivial
      iframe r
      unfold fixPost
      iexists s1, A1, _, c1
      iframe lastLog
      simp only
      iframe
      ipureintro
      refine ⟨ht1, hci1, hvm1, hg1, hx1, hc1, hab1, Or.inl ⟨?_, ?_, ?_⟩⟩ <;>
        simp only [latIdxW_nat, latTermW_nat] <;> omega
    · try wp_auto
      isplitr; · ipureintro; trivial
      iframe r
      unfold fixPost
      iexists s1, A1, lv1, c1
      iframe
      ipureintro
      refine ⟨ht1, hci1, hvm1, hg1, hx1, hc1, hab1, Or.inl ?_⟩
      rcases hl1 with h | ⟨-, h, -⟩
      · exact h
      · exfalso; rw [← latIdxW_nat] at h; word
  iintro %v ⟨%hv, Hfix, r⟩
  subst hv
  wp_auto
  -- the state after the fixes
  iunfold fixPost at Hfix
  icases Hfix with ⟨%s1, %A1, %lv1, %c1, Hboot, Hsv, Hpend, Hpw, HstV, Hcomp, Happ, Hllb, Hgll, lastLog, %Hf1⟩
  obtain ⟨ht1, hci1, hvm1, hg1, hx1, hc1, hab1, hl1⟩ := Hf1
  have hl1' : uint.nat lv1.Index' = s1.log.length ∧ uint.nat lv1.Term' = lastTerm s1.log := by
    rcases hl1 with ⟨h1, h2, -⟩ | ⟨h, -⟩
    · exact ⟨h1, h2⟩
    · cases h
  -- gprot's facts of the new state, and the scan's start
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave H3 := bootPeek (GF := GF) γ rc' i (E := ⊤) (fun _ _ => CoPset.mem_full) A1 X.lat s1 none none
    iprop(⌜bootF γ s1 X.lat none⌝ ∗
      nrCfgFacts γ s1.log (latIdx X.lat) (latIdx X.lat) s1.term cfg0 ccfg0 cidx0 li0)
    $$ [$Hdi' $Hboot $Hsv $Hpend]
  · iintro %X3 %HX3 #Hdl Hown
    rw [HX3.2.2.1]
    imod (boot_facts (GF := GF) γ rc' i gprotN_durN s1 X.lat none Hcv (fun d h => by cases h))
      $$ [$Hinv $Hown $Hlat $Hdl] with ⟨Hown, %HF⟩
    · unfold dpRes; itrivial
    imod (nrCfgFacts_boot (GF := GF) γ rc' i gprotN_durN s1 X.lat (latIdx X.lat) ccfg0 cfg0 cidx0 li0 hx1 Hcb)
      $$ [$Hinv $Hown $Hlat] with ⟨Hown, #Hcf⟩
    imodintro; iframe Hown Hcf; ipureintro; exact HF
  imod H3 $$ Hnc with ⟨Hnc, Hboot, Hsv, Hpend, %HF1, #Hcf⟩
  iframe Hnc
  imodintro
  obtain ⟨hlen1, hdl1, hents1, -, -⟩ := HF1
  -- (hraft_robust rcl) the boot ends and `isRaftCore` is built before `restoreFromCommittedLogs`, whose
  -- `processLogs` needs it; `lastLock`'s pin stays until the scan's `getLastSnapshot`
  ipersist logs
  ipersist RestoreCommittedLogs
  -- the boot is over: `srvDurInv`
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave H5 := bootEnd (GF := GF) γ rc' i (E := ⊤) (fun _ _ => CoPset.mem_full) A1 X.lat $$ [$HIL $Htie $HtieC $Hdi' $Hboot Hlb]
  · rcases X.lat with _ | ⟨m, b⟩
    · itrivial
    · iexact Hlb
  imod H5 $$ Hnc with ⟨Hnc, #Hdinv⟩
  iframe Hnc
  imodintro
  -- building `isRaft`: the locks
  imod sync.init_RWMutex_threadPool_low (leaderLockP r) leaderLockN (r.[Raft, go!"leaderLock"]) γLL
    hb $$ [leaderAddr leaderID] HllIs HllSt HllToks with ⟨%γpLL, #HllGuard, #HllPool⟩
  · inext; unfold leaderLockP; iexists _, _; iframe
  imod sync.init_RWMutex_qpool (lastContactP r) (E := ⊤) lastContactLockN
    (r.[Raft, go!"lastContactLock"]) hb $$ [lastContact] lastContactLock
    with ⟨%γpLC, #HlcGuard, #HlcPool⟩
  · inext; unfold lastContactP; iexists _; iframe
  imod sync.init_RWMutex_qpool (observersP γ rc' i r) (E := ⊤) observersLockN
    (r.[Raft, go!"observersLock"]) hb $$ [observers HobsM HregA] observersLock
    with ⟨%γpOL, #HolGuard, #HolPool⟩
  · inext; unfold observersP; iexists _, _; iframe
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    have h0 : regN (∅ : GMap w64 Loc) = 0 := by unfold regN; rw [if_pos GMap.map_size_empty]
    rw [h0, hdur]; iexact HregA
  -- the routines group
  imod sync.init_WaitGroup (rgN.@"wg") _ $$ routinesGroup with ⟨%γwg, #HwgIs, Hwg, HwgW⟩
  imod qbank_alloc (GF := GF) with ⟨%γqb, Hqb⟩
  imod inv_alloc (rgN.@"inv") ⊤ (rgInv γwg γqb) $$ [Hwg HwgW Hqb] with #HrgInv
  · inext; unfold rgInv; iexists 0; iframe
  -- the cells
  iStructNamed leaderState
  imod inv_alloc termN ⊤ iprop(∃ t : w64,
      r.[Raft, go!"raftState"].[raftState, go!"currentTerm"] ↦ t ∗ termV rc' (uint.nat t))
    $$ [FcurrentTerm HtermV] with #HtermCell
  · inext; iexists _; iframe FcurrentTerm
    rw [hct]; unfold termV; rw [hdur]; iexact HtermV
  imod inv_alloc cidxN ⊤ iprop(∃ c : w64,
      r.[Raft, go!"raftState"].[raftState, go!"commitIndex"] ↦ c ∗ cidxV rc' (uint.nat c) ∗
      cidxProv γ rc' i (uint.nat c) ∗ monoNatAuthOwn rc'.dur.ci 1 (uint.nat c))
    $$ [FcommitIndex HcidxV HciA] with #HcidxCell
  · inext; iexists _; iframe FcommitIndex
    rw [show uint.nat (zeroValDef : raftState).commitIndex' = 0 from rfl]
    isplitl [HcidxV]
    · rw [← hci]; unfold cidxV; rw [hdur]
      iexact HcidxV
    isplitr
    · unfold cidxProv; ileft; ipureintro; rfl
    rw [hdur]; iexact HciA
  imod inv_alloc stateN ⊤ iprop(∃ st : w32,
      r.[Raft, go!"raftState"].[raftState, go!"state"] ↦ st ∗
      ghostVar rc'.dur.role (1 : Qp).half.half st ∗ rc'.hk.elect.role i st ∗
      ⌜st = stFollower ∨ st = stCandidate ∨ st = stLeader⌝ ∗ cellObs rc' i st)
    $$ [Fstate Hgst' Hrole0 Hready Hob] with #HstateCell
  · ihave Hgst' : (ghostVar rc'.dur.role (1 : Qp).half.half (W32 0) : IProp GF) $$ [Hgst']
    · rw [hdur, show (W32 0 : w32) = stFollower from rfl]; iexact Hgst'
    inext; iexists _; iframe Fstate Hgst'
    isplitl [Hrole0]; · rw [show (W32 0 : w32) = stFollower from rfl]; iexact Hrole0
    isplitr; · ipureintro; left; rfl
    unfold cellObs; ileft; iframe
  imod inv_alloc cftN ⊤ iprop(∃ b : Bool, sync.atomic.ownBool
      (r.[Raft, go!"candidateFromLeadershipTransfer"]) (DFrac.own 1) b ∗ ghostVar rc'.names.cft (1 : Qp).half b)
    $$ [candidateFromLeadershipTransfer Hcft'] with #HcftCell
  · inext; iexists false
    isplitl [candidateFromLeadershipTransfer]; rotate_left; · iexact Hcft'
    rw [sync.atomic.ownBool_unseal]; unfold sync.atomic.ownBoolDef
    rw [show (zeroValDef : sync.atomic.Bool') =
      ({ «_#0'» := zero_val _, v' := sync.atomic.b32w false } : sync.atomic.Bool') from rfl]
    iexact candidateFromLeadershipTransfer
  imod inv_alloc ltipN ⊤ iprop(∃ v : w32, r.[Raft, go!"leaderState"].[leaderState,
      go!"leadershipTransferInProgress"] ↦ v)
    $$ [leadershipTransferInProgress] with #HltipCell
  · inext
    iexists (W32 0)
    rw [show (zeroValDef : leaderState).leadershipTransferInProgress' = W32 0 from rfl]
    iexact leadershipTransferInProgress
  -- the channels
  imod start_bag (V := Loc) (applyP γ rc' i) ChanState.Idle applyCh γapply trivial $$ HapplyCh HapplyOwn
    with #HapplyBag
  imod start_bag (V := Unit) (fun _ => iprop(False)) ChanState.Idle sdCh γsd trivial $$ HsdCh HsdOwn
    with #HsdBag
  imod start_bag (V := Loc) (snapReqP γ rc') ChanState.Idle snapCh γsnap trivial
    $$ HsnapCh HsnapOwn with #HsnapBag
  imod start_bag (V := Loc) (ccfP γ) ChanState.Idle ccCh γcc trivial
    $$ HccCh HccOwn with #HccBag
  imod start_bag (V := Loc) userSnapP ChanState.Idle usCh γus trivial
    $$ HusCh HusOwn with #HusBag
  imod start_bag (V := Loc) (fun _ => iprop(False)) ChanState.Idle urCh γur trivial
    $$ HurCh HurOwn with #HurBag
  imod start_bag (V := Loc) (verifyP γ rc' i vCh) (ChanState.Buffered []) vCh γv trivial
    $$ HvCh HvOwn with #HvBag
  imod start_bag (V := Loc) (cfgReqP γ rc' i) (ChanState.Buffered []) cfgsCh γcfgs trivial
    $$ HcfgsCh HcfgsOwn with #HcfgsBag
  imod start_bag (V := Loc) (fun _ => iprop(False)) ChanState.Idle bsCh γbs trivial
    $$ HbsCh HbsOwn with #HbsBag
  imod start_bag (V := Loc) (ltfP γ i) (ChanState.Buffered []) ltCh γlt trivial
    $$ HltCh HltOwn with #HltBag
  imod start_bag (V := Unit) (fun _ => iprop(False)) (ChanState.Buffered []) lnCh γln trivial
    $$ HlnCh HlnOwn with #HlnBag
  imod start_bag (V := Unit) (fun _ => iprop(False)) (ChanState.Buffered []) fnCh γfn trivial
    $$ HfnCh HfnOwn with #HfnBag
  -- the immutable fields
  ipersist protocolVersion
  ipersist localID
  ipersist localAddr
  ipersist preVoteDisabled
  ipersist noLegacyTelemetry
  ipersist stable
  ipersist trans
  ipersist rpcCh
  ipersist applyCh
  ipersist fsmMutateCh
  ipersist leaderCh
  ipersist shutdownCh
  ipersist fsmSnapshotCh
  ipersist configurationChangeCh
  ipersist userSnapshotCh
  ipersist userRestoreCh
  ipersist verifyCh
  ipersist configurationsCh
  ipersist bootstrapCh
  ipersist leadershipTransferCh
  ipersist leaderNotifyCh
  ipersist followerNotifyCh
  imod inv_alloc latestCfgN ⊤ (latestCfgCell r γ) $$ [Hlp Hpc] with #HlatInv
  · inext; unfold latestCfgCell
    iexists p0; iframe
  ihave #Hcore : (isRaftCore r γ rc' i : IProp GF) $$ []
  · rw [isRaftCore_unseal]; unfold isRaftCoreDef
    isplitr; · iexact Hinv
    isplitr; · iexact Hvoter
    isplitr
    · unfold raftImm; rw [hLID] at *
      rw [show rc'.pvd = c.PreVoteDisabled' from Hpvdc.symm]
      iframe #
      try (iexists _; iexact RestoreCommittedLogs)
    isplitr
    · ihave #Hfx : (⌜rc.fx = false⌝ ∨ ⌜rc.fx = true⌝ ∗ isLogStoreFirst logsI rc.ownL) $$ []
      · icases Hfirst with (%hn | #HFI)
        · ileft; ipureintro; exact hn.2
        · rcases hfx : rc.fx
          · ileft; ipureintro; rfl
          · iright; iframe #; ipureintro; rfl
      unfold raftIfaces
      rw [show logWin γ rc' i = logWin γ rc i from rfl, show stWin γ rc' i = stWin γ rc i from rfl,
        show stWinB γ rc' i = stWinB γ rc i from rfl,
        show snapWin γ rc' i = snapWin γ rc i from rfl, show rc'.ownL = rc.ownL from rfl,
        show rc'.ownS = rc.ownS from rfl, show rc'.ownSS = rc.ownSS from rfl, show rc'.snapP = rc.snapP from rfl,
        show rc'.fsmOwn = rc.fsmOwn from rfl, show rc'.respP = rc.respP from rfl,
        show cidxProvLe γ rc' i = cidxProvLe γ rc i from rfl]
      iexists logsI, stableI, snapsI, transI, fsmI, rpcCh, eof
      iframe #
      repeat' (first
        | iexact Hfsm
        | iexact Hsnaps
        | iexact Heof
        | iexact HlogsC
        | (unfold isLogStore getLogPost; iexact HlogsC)
        | (unfold isLogStoreH getLogPost; iexact HlogsC)
        | iexact HstableC
        | (unfold isStableStore; iexact HstableC)
        | (unfold isStableStoreH; iexact HstableC)
        | (rw [show (stWin γ rc i) = (fun op => stWin γ rc i op) from rfl]; unfold stWin; iexact HstableC)
        | iexact HtransC
        | (unfold isTransport; iexact HtransC)
        | iexact Hfx
        | iexact Hsnn
        | (ipureintro; first | exact Hnmono | exact Hpv | exact Hnb | exact ⟨Hpv, Hnb⟩)
        | isplitr)
    isplitr
    · unfold raftConf
      iexists c
      iframe #
      ipureintro; exact ⟨hPV, hLID, hi, hNC, hBA, hSkip, hNSR, hMA1, hMA2,
        hHB1, hHB2, hCT, hSI, hLL1, hLL2, hET, hHT, hCT2, hSI2⟩
    isplitr
    · unfold raftCellsCore termCell cidxCell stateCell appliedCell cftCell ltipCell
      iframe #
    isplitr
    · unfold raftLocks rwLock
      iframe #
      unfold rgOk; iexists γwg, γqb; iframe #; ipureintro; exact hb
    isplitr
    · unfold raftChans deadField deadChan
      iframe #
    · isplitr; · ipureintro; exact ⟨Hcv, Hlaw⟩
      iapply roleLaw_names γ rc i _
      iexact Hrlaw
  -- the FSM producer at the restored position
  ihave HfsmProd : (fsmProd γ rc' (latIdx X.lat) : IProp GF) $$ [HfsmProd Hgb]
  · unfold fsmProd; iexists [], ∅, (latIdx X.lat); iframe
    isplitr
    · ipureintro; simp
    isplitr
    · ileft; ipureintro; exact ⟨rfl, rfl⟩
    unfold noCmdBetween; simp only [Nat.sub_self, List.range'_zero]
    iapply BigSepL.bigSepL_nil.2; itrivial
  -- restoreFromCommittedLogs: with `RestoreCommittedLogs` on, the store's written commit index `k` (durable)
  -- becomes the commit index and the entries up to it are applied
  ihave Hsv : (srvV rc' s1 : IProp GF) $$ [Hsv]
  · unfold srvV; iunfold srvVP at Hsv; iexact Hsv
  wp_apply (wp_restoreFromCommittedLogs r γ rc' i c.RestoreCommittedLogs' logsI s1 (latIdx X.lat) c1 tid)
    $$ [$Hcore $Hsv $HfsmProd $Happ $Hcomp $Htok] as ⟨%k, %hk, Hsv, HfsmProd, Happ, Hcomp, Htok⟩
  · iframe #
    isplitr; · ipureintro; exact HrclCT
    ipureintro; exact ⟨hc1, by rw [hci1]; exact Nat.zero_le _, hci1⟩
  have hkd : k ≤ s1.dur.1 := by
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, hci1]; exact Nat.zero_le _
    · exact h
  try wp_auto
  ihave Hsv : (srvVP rc' { s1 with cidx := k } none none : IProp GF) $$ [Hsv]
  · unfold srvVP; iunfold srvV at Hsv; iexact Hsv
  -- the last use of `lastLock` before `isRaft`: its pin discarded
  wp_bind (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"getLastSnapshot")) (Val #()))
  iapply (getLastSnapshot_release (GF := GF) γ rc' i r lv1.Index' lv1.Term' (latIdxW X.lat) (latTermW X.lat))
  iframe Hllb
  iframe #
  iintro #Hllb0
  wp_auto
  ihave #Hraft : (isRaft r γ rc' i : IProp GF) $$ []
  · iapply (isRaft_of_core r γ rc' i); iframe #
  -- the configuration scan: every entry after the snapshot
  have hx1n : latIdx X.lat ≤ s1.log.length := Nat.le_trans hx1 hdl1
  have hidx0 : uint.nat (latIdxW X.lat + W64 1) = latIdx X.lat + 1 := by
    rw [← latIdxW_nat] at hx1n ⊢; word
  ihave HI : (∃ (idx : w64) (ccfg cfg : Configuration) (cidx li : w64),
      "index" ∷ index_ptr ↦ idx ∗
      "Hidx" ∷ ⌜latIdx X.lat + 1 ≤ uint.nat idx ∧ uint.nat idx ≤ s1.log.length + 1⌝ ∗
      "Hcfgs" ∷ r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
      "Hcf" ∷ nrCfgFacts γ s1.log (uint.nat idx - 1) (latIdx X.lat) s1.term cfg ccfg cidx li ∗
      "Htok" ∷ rtok tid ∗ "Hsv" ∷ srvVP rc' { s1 with cidx := k } none none ∗
      "Hcomp" ∷ monoNatAuthOwn rc'.dur.comp (1 : Qp).half c1 ∗
      "lastLog" ∷ lastLog_ptr ↦ lv1 ∗ "r" ∷ r_ptr ↦ r : IProp GF)
    $$ [index Hcfgs Htok Hsv Hcomp lastLog r]
  · iexists _, ccfg0, cfg0, cidx0, li0
    iframe
    rw [hidx0, Nat.add_sub_cancel]
    iframe #
    ipureintro; omega
  repeat (irename : (emp : IProp GF) => Hjunk; iclear Hjunk)
  repeat (irename : ("_" ∷ (True : IProp GF) : IProp GF) => Hjunk; iclear Hjunk)
  wp_for HI
  icases Hidx with %Hidx
  icases Hcf with #Hcf
  wp_if_destruct
  · -- the iteration at `idx`
    have hidxL : uint.nat idx ≤ s1.log.length := by rw [← hl1'.1]; word
    obtain ⟨e, he⟩ := proto.ent_isSome s1.log (uint.nat idx) (by omega) hidxL
    wp_bind (App (App (Val #(methods _ _ _)) _) _)
    iapply HGetLog $$ entry Htok
    iapply (snapProof.logCell_getLog γ rc' i { s1 with cidx := k } none c1 (uint.nat idx) (by omega) _)
    iframe Hdinv
    iframe Hsv Hcomp
    iintro %LA %Hm Hsv Hcomp %err' Hpost Htok
    have hlk : LA.m !! uint.nat idx = some e := by rw [Hm.2 hidxL]; exact he
    unfold getLogPost
    rw [hlk]
    icases Hpost with ⟨%Herr, %lve, entry, #Hlve⟩
    subst Herr
    wp_auto
    unfold logIs
    icases Hlve with ⟨%hlve, #Hdata, -⟩
    obtain ⟨hkind, hcfgk⟩ := hents1 _ _ he
    have hn1 : uint.nat idx - 1 + 1 = uint.nat idx := by omega
    have he' : ent s1.log (uint.nat idx - 1 + 1) = some e := by rw [hn1]; exact he
    have hkT : uint.nat lve.Type' = e.kind := hlve.2.2
    have hT23 : lve.Type' ≠ W8 2 ∧ lve.Type' ≠ W8 3 := by
      constructor <;> intro h <;> rw [h] at hkT <;> simp at hkT <;>
        rcases hkind with h' | h' | h' | h' <;> rw [h'] at hkT <;> simp [kCommand, kNoop, kBarrier, kConfig] at hkT
    have hpc := wp_processConfigurationLogEntry false
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    have hidxW : lve.Index' = W64 (uint.nat idx - 1 + 1 : Nat) := by
      apply BitVec.eq_of_toNat_eq; have := hlve.1; rw [hn1]; simp at this ⊢; omega
    by_cases hk : e.kind = kConfig
    · -- a configuration entry: the latest becomes the committed one
      obtain ⟨ss, hd, hss⟩ := hcfgk hk
      have hT5 : lve.Type' = W8 5 := by
        apply BitVec.eq_of_toNat_eq; rw [hk] at hkT; simpa [kConfig] using hkT
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave H4 := durPeek (GF := GF) γ rc' i (E := ⊤) (fun _ _ => CoPset.mem_full) { s1 with cidx := k } none none
        iprop(True) iprop(cmtIdx γ s1.term s1.log (lastCfgIdx (s1.log.take (uint.nat idx - 1)))) $$ [$Hdinv $Hsv]
      · isplitl []; · itrivial
        iintro Hown -
        imod (cfgPrevCommitted γ (⊤ \ ↑durN) gprotN_durN i { s1 with cidx := k } (uint.nat idx) e he hk) $$ [$Hinv $Hown]
          with ⟨Hown, #Hcm⟩
        imodintro; iframe Hown; iexact Hcm
      imod H4 $$ Hnc with ⟨Hnc, Hsv, #Hcm⟩
      iframe Hnc
      imodintro
      wp_bind (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"processConfigurationLogEntry")) _)
      iapply (hpc r γ entry_ptr lve (DFrac.own 1) ccfg cfg cidx li null) $$ [$entry $Hcfgs]
      · iframe #
        isplitr; · ipureintro; exact hT23
        iright
        try iframe HlatInv
        iexists ss
        rw [← hd]
        iframe Hdata
        ipureintro; exact hss
      inext
      iintro ⟨entry, Hres⟩
      icases Hres with (⟨%hne, -⟩ | ⟨%c', %ss', ⟨-, %hss'⟩, Hcfgs, #Hd', Hcs, -⟩)
      · exact absurd hT5 hne
      ihave %hdeq := ownSlice_agree _ _ _ _ _ $$ Hdata Hd'
      imod ownSlice_persist $$ Hcs with #Hcs
      wp_auto
      wp_for_post
      ihave #Hcf' := nrCfgFacts_step_cfg (GF := GF) γ s1.log (uint.nat idx - 1) (latIdx X.lat) s1.term cfg ccfg c'
        cidx li e ss' he' hk (by rw [hdeq]) hss' (by omega) (by omega) $$ [$Hcf $Hcs $Hcm]
      iframe
      iexists (idx + W64 1), cfg, c', li, lve.Index'
      iframe
      rw [hidxW]
      have hw : uint.nat (idx + W64 1) - 1 = uint.nat idx - 1 + 1 := by word
      rw [hw]
      iframe Hcf'
      ipureintro; word
    · -- another entry: nothing changes
      have hT5 : lve.Type' ≠ W8 5 := by
        intro h; rw [h] at hkT; apply hk; simpa [kConfig] using hkT.symm
      wp_apply (hpc r γ entry_ptr lve (DFrac.own 1) ccfg cfg cidx li null) $$ [$entry $Hcfgs]
        as ⟨entry, Hres⟩
      · isplitr; · ipureintro; exact hT23
        ileft; ipureintro; exact hT5
      icases Hres with (⟨-, Hcfgs⟩ | ⟨%c', %ss', ⟨%hT, -⟩, -⟩)
      rotate_left
      · exact absurd hT hT5
      ihave #Hcf' := nrCfgFacts_step_other (GF := GF) γ s1.log (uint.nat idx - 1) (latIdx X.lat) s1.term cfg ccfg
        cidx li e he' hk $$ Hcf
      wp_for_post
      iframe
      iexists (idx + W64 1), ccfg, cfg, cidx, li
      iframe
      have hw : uint.nat (idx + W64 1) - 1 = uint.nat idx - 1 + 1 := by word
      rw [hw]
      iframe Hcf'
      ipureintro; word
  -- after the scan: the configurations are the log's; the latest is committed if the commit index reaches it
  have hidxE : uint.nat idx - 1 = s1.log.length := by have := hl1'.1; word
  ihave #Hcf2 : (nrCfgFacts γ s1.log s1.log.length (latIdx X.lat) s1.term cfg ccfg cidx li : IProp GF) $$ []
  · rw [← hidxE]; iexact Hcf
  ihave Hsv : (srvV rc' { s1 with cidx := k } : IProp GF) $$ [Hsv]
  · unfold srvV; iunfold srvVP at Hsv; iexact Hsv
  wp_apply (wp_getCommitIndex.1 r γ rc' i { s1 with cidx := k }) $$ [$Hsv] as Hsv
  · iframe #
    try (unfold cidxCell; iframe #)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ r_ptr ↦ r ∗ srvV rc' { s1 with cidx := k } ∗
      ∃ (ccfg' : Configuration) (cidx' : w64),
      r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg li ∗
      nrCfgFacts γ s1.log s1.log.length (latIdx X.lat) s1.term cfg ccfg' cidx' li ∗
      ⌜cidx' = li ∨ k < uint.nat li⌝)))
    $$ [r Hcfgs Hsv] [-]
  · have hk64 : k < 2 ^ 64 := by omega
    wp_if_destruct
    · have hlik : uint.nat li ≤ k := by word
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave H6 := cmtIdx_dur_R (GF := GF) γ rc' i (E := ⊤) (fun _ _ => CoPset.mem_full) { s1 with cidx := k } (uint.nat li)
        (by show uint.nat li ≤ s1.dur.1; omega)
        $$ [$Hinv $Hdinv $Hsv]
      imod H6 $$ Hnc with ⟨Hnc, Hsv, #Hcml⟩
      iframe Hnc
      imodintro
      wp_apply wp_setCommittedConfiguration $$ [$Hcfgs] as Hcfgs
      isplitr; · ipureintro; trivial
      iframe r Hsv
      iexists cfg, li
      iframe Hcfgs
      isplitl []
      · iapply nrCfgFacts_commit γ s1.log s1.log.length _ s1.term cfg ccfg cidx li $$ [$Hcf2]
        iexact Hcml
      ipureintro; exact Or.inl rfl
    · isplitr; · ipureintro; trivial
      iframe r Hsv
      iexists ccfg, cidx
      iframe Hcfgs Hcf2
      ipureintro; right; word
  iintro %v ⟨%hv, r, Hsv, %ccfg2, %cidx2, Hcfgs, #Hcf3, %Hck⟩
  subst hv
  wp_auto
  -- the heartbeat fast path: the transport may call `r.processHeartbeat` from now on
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HSetHB
  · iapply hbHandler_intro
    iintro !> %v %tid' %Φ' Hv Htok' HΦ'
    iapply wp_processHeartbeat r γ rc' i v tid' $$ %Φ' [$Hpkg $Hraft $Hv $Htok'] HΦ'
  wp_auto
  rw [hSkip]
  wp_auto
  -- the FSM goroutine's start: the restored position
  ihave #Hfsm' := Hfsm
  iunfold isFSM at Hfsm'
  icases Hfsm' with ⟨#Hrp, -⟩
  icases Hfsm0 with ⟨%k0, %res, Hown, %hk0, #Hnc0, Hr0⟩
  ihave HfsmC : (fsmCons γ rc' : IProp GF) $$ [HfsmCons Hown Hr0]
  · unfold fsmCons
    iframe HfsmCons
    iexists k0, res
    iframe Hown Hnc0
    isplitr; · ipureintro; exact hk0
    icases Hr0 with (%h0 | Hr0)
    · ileft; ipureintro; exact h0
    · iright; iapply Hrp $$ Hr0
  -- the main goroutine's resources
  ihave Hgll : (ghostVar rc'.names.lastLog (1 : Qp).half (s1.log.length, lastTerm s1.log) : IProp GF) $$ [Hgll]
  · rw [← hl1'.1, ← hl1'.2]; iexact Hgll
  ihave Hgst : (ghostVar rc'.dur.role (1 : Qp).half (W32 0) : IProp GF) $$ [Hgst]
  · rw [hdur, show (W32 0 : w32) = stFollower from rfl]; iexact Hgst
  iunfold nrCfgFacts at Hcf3
  icases Hcf3 with ⟨#Hli, #Hcidx, %Hcfgf, #Hcmt⟩
  rw [List.take_length] at Hcfgf
  ihave Hmain : (mainOwn r γ rc' i : IProp GF) $$ [Hsv Hpw HstV Hgll Hgst Happ HfsmProd Hcfgs
      HlchOwn Hvtok Hvreg Hvlive Hvnm Hpend Hcomp Hcft Htn0 Hpv0]
  · unfold mainOwn
    iexists { s1 with cidx := k }, (W32 0), false
    isplitl
    rotate_left
    · ileft; ipureintro; decide
    unfold mainOwnC mainOwnP
    isplitl [Hcft]; · unfold cftH; iexact Hcft
    iexists false, none
    isplitl
    rotate_left
    · isplitr; · ipureintro; intro h; cases h
      ipureintro; left; rfl
    unfold mainOwnAtV mainOwnAtG
    iexists (Max.max (latIdx X.lat) k), D', cfg, ccfg2, cidx2, li, leaderCh, γlch, [], c1
    dsimp only
    iframe Hsv Hpw Hgll Hgst Happ Hpend Hcomp Hcfgs HlchOwn
    iframe #
    isplitl [HstV]
    · iexists X.A.staged; iframe HstV; ipureintro; exact hg1
    isplitr; · ipureintro; exact hvm1
    isplitr; · ileft; ipureintro; decide
    isplitl [Htn0 Hpv0]; · unfold mslotV; iframe; ipureintro; intro _; rfl
    isplitl [Hvtok Hvreg Hvlive Hvnm]
    · unfold verifyRegistry
      iexists ∅, ∅, ∅, ∅
      iframe
      isplitr
      · ipureintro; simp
      isplitr
      · iapply BigSepM.bigSepM_empty.2; iempintro
      · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr; · ipureintro; exact ⟨Nat.max_le.2 ⟨hx1, hkd⟩, Nat.le_max_right _ _⟩
    isplitl [HfsmProd]
    · iexact HfsmProd
    isplitr; · ipureintro; exact Nat.le_trans hc1 (Nat.le_max_left _ _)
    isplitr
    · ipureintro
      refine ⟨Hcfgf.1, ?_⟩
      rcases Hcfgf.2 with h | ⟨h1, h2⟩
      · exact Or.inl h
      · rcases Hck with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h1, Nat.max_lt.2 ⟨h2, h⟩⟩
    ipureintro; rw [HlchCap]; simp
  ihave HlsAny : (leaderStateAny r rc' : IProp GF) $$ [commitCh commitment inflight replState notify
      stepDown Hvnm']
  · unfold leaderStateAny; iexists _, _, _, _, _, _; iframe
  -- r.goFunc(r.run)
  wp_apply (wp_goFunc r γ rc' i _ tid) $$ [$Hraft $Htok Hmain HlsAny] as Htok
  · iintro %tid' Htok'
    wp_apply (wp_run r γ rc' i tid') $$ [$Hraft $Hmain $HlsAny $Htok'] as Hf
    iexfalso; iexact Hf
  -- r.goFunc(r.runFSM)
  wp_apply (wp_goFunc r γ rc' i _ tid) $$ [$Hraft $Htok HfsmC] as Htok
  · iintro %tid' Htok'
    wp_apply (wp_runFSM r γ rc' i tid') $$ [$Hraft $Htok' $HfsmC] as Hf
    iexfalso; iexact Hf
  -- r.goFunc(r.runSnapshots)
  wp_apply (wp_goFunc r γ rc' i _ tid) $$ [$Hraft $Htok] as Htok
  · iintro %tid' Htok'
    wp_apply (wp_runSnapshots r γ rc' i tid') $$ [$Hraft $Htok'] as Hf
    iexfalso; iexact Hf
  wp_end
  iframe
  isplitl []
  · iexists rc'.names
    iexact Hraft
  · ipureintro; exact Hrnn
