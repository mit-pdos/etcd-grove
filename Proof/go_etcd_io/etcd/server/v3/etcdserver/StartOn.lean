/-
**`start`'s construction premise in the auth mode `on`** (the auth plan's E2z, 2026-10-26;
`notes/decisions.md`, "E2z of the auth plan"): `isServerBuilt`'s counterpart over the mode-`on`
rows of `srvBuiltG true` (E2w), what `start`'s mode-`on` proof will take.

- `kvRunOn`: the apply thread's KV ghost state at the applied log `A`, over the mode-`on` model
  (`kvAppliedOn`, E2t), at some auth state the model reaches (the apply thread's tie of that state
  to the store's latest, `authApplyRes`'s history, is the apply loop's, not stated here);
  `kvRun_nil_on`: at the empty log the mode-off `kvRun` gives it (both models start at the start's
  log, `kvRaftOf_nil`, `kvRaftOfOn_nil`).
- `applyBuiltOn`, `isServerBuiltOn`: `applyBuilt` and `isServerBuilt` with `kvRunOn`,
  `srvReqBuiltM true`, `srvKVInvsM true` and `srvCM true`; `isServerBuiltM` the mode's
  (`isServerBuilt` at `on = false` by definition, `isServerBuiltM_false`).
- `isServerBuilt_of_gapM`: `NewServer.specM on`'s built part and the residual give
  `isServerBuiltM on` (`isServerBuilt_of_gap`'s), so `server_new_auth_on`'s post reaches `start`'s
  mode-`on` premise.

**Additive.** Nothing mode-off changes.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The apply thread's KV ghost state in the mode `on`** at the applied raft log `A` (`kvRun`'s,
over `kvAppliedOn` from `srvAuthSt0`, at the auth state `st` the model reaches). -/
def kvRunOn (γr : ReadNames) (ai₀ c₀ : w64) (A : List EntryModel) (x : apply.ApplyKV) :
    IProp GF :=
  iprop((∃ st : auth.AuthState, kvAppliedOn γr.raft γr.kv A x st (kvLeases γr.kv A)) ∗
    ⌜γr.kv.c0 = c₀ ∧ γr.raft.ai0 = ai₀⌝)

/-- **The apply thread's resources at `ai₀` in the mode `on`** (`applyBuilt` with `kvRunOn`, and,
since E3c, the auth resource at the model's start state `srvAuthSt0`: the store's history's latest
state, `srvAuthApplyResB`, E3l; and, C1's A1, the rights to issue tokens, `srvTokRights`). -/
def applyBuiltOn (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (E : apply.AEnv GF)
    (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool),
    applyThread γ st₀ ∗ ⌜loopOkL γ st₀ ai₀ ∧ c₀ = ciEff γ st₀.k⌝ ∗ applyBackend γ ci b ∗
    ciApplying ci a t ∗
    -- (keepfix (c)) the apply thread's mirror of the raft term field: 0 on a first start (`applyBuiltNAOn`'s)
    ciRaftTerm γ.ci (W64 0) ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBeOwn s E ∗
    (∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ srvUberBase s ua E ∗ apply.applierFor ua E ∗
      srvApplyKVW E ua x₀) ∗
    revAuth E x₀.log ∗ srvAuthApplyResB s E srvAuthSt0 ∗
    -- (2026-11-04, the lease-expiry plan's step 2) the lessor's range deleter (`srvApplyKVOn`'s)
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    srvAppliedOwn γr ai₀ ∗ appliedLogAt γr ai₀ x₀.log ∗ kvRunOn γr ai₀ c₀ [] x₀ ∗
    srvRestM true E γr [] ∗ srvApRes s γr [] ∗ srvForceSnapAddr s ↦ f ∗ srvTokRights E (ciEff γ st₀.k))

/-- **`start`'s construction premise in the mode `on`** (`isServerBuilt` with the mode-`on` rows:
`srvReqBuiltM true`, `srvKVInvsM true`, `srvCM true`, `applyBuiltOn`). -/
def isServerBuiltOn (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E v) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuiltM true s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuilt s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    -- (M2, S4) the compactor's run, once (`start` spends it)
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    "#Hai" ∷ srvAppliedInvM true s E γr ∗
    "#Hkvi" ∷ srvKVInvsM true s E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "%HEr" ∷ ⌜Er.C = srvCM true ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      -- (R2d'a A6, DRAFT) a first start: the restart point's backend log `γn.a0` empty; (keepfix (c)
      -- step 1, T2) and its start term `0`
      γn.a0 = [] ∧ γn.t0 = W64 0⌝ ∗
    -- (2026-10-30, the repair) the apply side's half of the node's running token
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    -- (2026-10-31) the WAL's open token: the apply side's half (its disk snapshot's `SaveSnap`, which
    -- `run` gives the raft loop with `raftNode.stop`) and the loop's (`raftNode.start`'s); the disk
    -- cooperating (`storage.diskOk`, `NewServer`'s premise)
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    -- (2026-11-02, the lease-grant plan's D2) in a cluster that grants leases, the open
    -- cases (`srvGrantOpen`, `NewServer`'s precondition); (2026-11-04, the lease-expiry plan's
    -- Part C) as the lease subsystem's sealed premise at some mode (`lease.runCfg`)
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    -- (J8b, 2026-11-01) the server's member id is the raft node's (`applyAll.specSnapM`'s member id
    -- against the snapshot payload's `nodeSnapLocal … γn.id`)
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    -- (2026-11-02, the cluster-rows stage) the member id a voter (the monitors' permission,
    -- `srvMonitorPermitM_of`: its attribute requests name it)
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    -- (J8b, 2026-11-01) the meta reads of the backends a snapshot opens (`bootOk`'s `#HmetaSnap`)
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    "Hsnap" ∷ (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗ rnSnapOnce γn.node.reg γn.node.cl γn.key ms γn.γs ai₀ at₀ γr.cursor γn.nl γn.snap0) ∗
    "Hloop" ∷ rnLoopTok γn [] ∗ "Hsend" ∷ Er.S ∗ "Happly" ∷ rnApplyTok γn [] ∗
    "Hrdone" ∷ rnWorkerStartTok γn (srvRAddr s) ∗
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "#Hcv" ∷ clusterVersionOk s ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
    -- (the backend-auth-split stage, 2026-11-02) within the backend's pool of readers (`2 ^ 28`;
    -- until then `2 ^ 31`, `GoAttach`'s)
    "%Hbound" ∷ ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (revoke-open, 2026-11-06) what `NewServer` built for the revocation
    "#Hrvkb" ∷ srvRevokeBuilt s E ∗
    "Hw" ∷ (∃ w : GoInterface, srvWAddr s ↦ w) ∗
    "Haw" ∷ (∃ aw : GoInterface, srvApplyWaitAddr s ↦ aw) ∗
    -- (auth-schema-fix S1 option A) the right to fire the token provider's readiness
    "Htpp" ∷ srvTpPend s E.authMode ∗
    "Hdone" ∷ (∃ c : Loc, srvDoneAddr s ↦ c) ∗
    "Hstop" ∷ (∃ c : Loc, srvStopAddr s ↦ c) ∗
    "Hstopping" ∷ (∃ c : Loc, srvStoppingAddr s ↦ c) ∗
    "Hctx" ∷ (∃ c : GoInterface, srvCtxAddr s ↦ c) ∗
    "Hcancel" ∷ (∃ c : GoFunc, srvCancelAddr s ↦ c) ∗
    "Hread" ∷ (∃ r : Loc, srvReadAddr s ↦ r) ∗
    "Hlc" ∷ ((∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗ srvLeaseStartOwn s) ∗
    "Hsc" ∷ (∃ n : w64, srvSnapCountAddr s ↦ n) ∗
    -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode at least the
    -- receipts' bound (`isServerApplyAll`'s, `compactRaftLog` at index `1`)
    "Hscu" ∷ (∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝) ∗
    "Hwg" ∷ srvWgAddr s ↦ (zero_val sync.WaitGroup) ∗
    "HwgMu" ∷ srvWgMuAddr s ↦ (zero_val sync.RWMutex) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hnot" ∷ (∃ x : Loc × NeedNames, ghostVar γr.notifier 1 x) ∗
    "Happ" ∷ applyBuiltOn s γ ci b E γr ai₀ c₀ x₀ ∗
    "Hlr" ∷ srvLgReader s ∗
    "Hlrl" ∷ srvLgReader s ∗
    "Hfcr" ∷ (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n) ∗
    "HWB" ∷ srvWTBudget E ∗
    "Hwtok" ∷ idWaitTok ρ.ids ∗
    -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction (`SnapRO.lean`)
    "Hsnapb" ∷ srvSnapBoot s ci E γr γ)

/-- **`start`'s construction premise in the auth mode `on`**: `isServerBuilt` at `on = false` (by
definition: `isServerBuiltM_false`), `isServerBuiltOn` at `on = true`. -/
def isServerBuiltM (on : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) : IProp GF :=
  match on with
  | false => isServerBuilt s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW
  | true => isServerBuiltOn s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW

theorem isServerBuiltM_false (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltM (GF := GF) false s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW =
      isServerBuilt s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW := rfl

theorem isServerBuiltM_true (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltM (GF := GF) true s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW =
      isServerBuiltOn s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW := rfl

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **At the empty applied log the mode-off `kvRun` gives the mode-`on` one**: both models start
at the start's log, the mode-`on` one at the auth state `srvAuthSt0`. -/
theorem kvRun_nil_on (γr : ReadNames) (ai₀ c₀ : w64) (x : apply.ApplyKV) :
    kvRun (GF := GF) γr ai₀ c₀ [] x ⊢ kvRunOn γr ai₀ c₀ [] x := by
  unfold kvRun kvApplied kvAppliedL kvRunOn kvAppliedOn kvAppliedLOn
  iintro ⟨⟨⟨#HL, Hhi, #Hc, %hl⟩, %hch⟩, %h⟩
  isplitl
  · iexists srvAuthSt0
    iframe HL Hhi Hc
    ipureintro
    refine ⟨?_, hch.1⟩
    rw [hl]
    rfl
  · ipureintro; exact h

/-- **`start`'s mode-`on` construction premise from `NewServer.specM true`'s built part and the
residual** (`isServerBuilt_of_gap`'s; see the file header). -/
theorem isServerBuilt_of_gapOn (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    srvBuiltG true s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N LW ∗ srvBuildGap s γn γr.cursor ai₀ at₀ ⊢
      isServerBuiltOn s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW := by
  unfold srvBuiltG srvBuildGap isServerBuiltOn srvUberRowM
  iintro ⟨⟨#Hci, ⟨%v, #Hfb⟩, #Hreqb, ⟨%vr, #Hrdb⟩, #Hrunb, Hcrun, #Hsab, #Hai, #Hkvi, #Hti, #Hci',
      #Hrn, %HEr, Hrunh, Hwth, Hwtl, %Hdisk, %Hslg, %Hρrd, #Hmid, %Hmidc, #HmetaSnap, Hloop, Hsend, Happly, Hrdone, #Hcci, #Hwci, Hw, Haw, Htpp, Hdone, Hstop, Hstopping,
      Hctx, Hcancel, Hread, Hlc, Hsc, Hscu, Hwg, HwgMu, Hcomm, Hnot, Happ, Hlr, Hlrl, Hfcr,
      ⟨%kv, #Hkv, #HisKV, %HkvE⟩, HWB, #HNR, #Hcv, %Hbound, #Hrvkb,
      ⟨%ua, Hua, #HuB, #Hfor, Hakv⟩, Hwtok, Hsnapb⟩, Hsnap⟩
  iframe Hci Hreqb Hrunb Hsab Hai Hkvi Hti Hci' Hrn HNR Hcv Hcci Hwci Hmid HmetaSnap Hrvkb
  iframe Hloop Hsend Happly Hrdone Hw Haw Htpp Hdone Hstop Hstopping Hctx Hcancel Hread Hlc Hsc Hscu Hwg
  iframe HwgMu Hcomm Hnot Hlr Hlrl Hfcr HWB Hsnap Hwtok Hsnapb Hcrun Hrunh Hwth Hwtl
  isplitr
  · unfold srvFieldsBuiltNA
    iexists v
    unfold srvFieldsBuilt
    iframe Hfb
  isplitr
  · unfold srvReadBuiltNK
    iexists { vr with kv := kv }
    unfold srvReadBuilt
    iframe Hkv HisKV Hrdb
    ipureintro; exact HkvE
  isplitr
  · ipureintro; exact HEr
  isplitr
  · ipureintro; exact Hdisk
  isplitr
  · ipureintro; exact Hslg
  isplitr
  · ipureintro; exact Hρrd
  isplitr
  · ipureintro; exact Hmidc
  isplitr
  · ipureintro; exact Hbound
  ihave %Hrw := srvKVInvsM_rows true s E γr $$ Hkvi
  unfold applyBuiltNAM applyBuiltNAOn applyBuiltOn
  rw [srvRestM_nil true E γr (Hrw rfl).2]
  icases Happ with ⟨%st₀, %a, %t, %f, Hth, %Hok, Hbe, Hca, Hrt, Hlg, Hbm, Hrdk, Hbo, Hra, Har, Hrdat, Hao, Hal, Hkr,
    Hfs⟩
  iexists st₀, a, t, f
  iframe Hth Hbe Hca Hrt Hlg Hbm Hrdk Hbo Hra Har Hrdat Hao Hal Hfs
  isplitr
  · ipureintro; exact Hok
  isplitl [Hua Hakv]
  · iexists ua
    iframe Hua HuB Hfor Hakv
  iapply kvRun_nil_on $$ Hkr

/-- **`start`'s construction premise in the auth mode `on`, from `NewServer.specM on`'s built
part** (`isServerBuilt_of_gap` at `on = false`, `isServerBuilt_of_gapOn` at `on = true`). -/
theorem isServerBuilt_of_gapM (on : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    srvBuiltG on s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N LW ∗ srvBuildGap s γn γr.cursor ai₀ at₀ ⊢
      isServerBuiltM on s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW := by
  cases on
  · rw [srvBuiltG_false (LW := LW), isServerBuiltM_false (LW := LW)]
    exact isServerBuilt_of_gap s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW
  · rw [isServerBuiltM_true (LW := LW)]
    exact isServerBuilt_of_gapOn s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW

/-- **The server's member id field, a voter** (2026-11-02, the cluster-rows stage): what `Start`
reads off its construction premise for the monitors' permission (`srvMonitorPermitM_of`). -/
theorem isServerBuilt_mid (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    isServerBuilt (GF := GF) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N ⊢
      isServerBuilt s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N ∗
        srvMemberIDAddr s ↦□ γn.id ∗ ⌜γn.id ∈ ρ.raft.raft.cfg⌝ := by
  iintro H
  iunfold isServerBuilt at H
  iNamed H
  have hm : γn.id ∈ ρ.raft.raft.cfg := by rw [ReqNames.raft, Hρrd]; exact Hmidc
  iframe Hmid
  isplitl
  · iunfold isServerBuilt
    iframe % # ∗
  ipureintro; exact hm

/-- `isServerBuilt_mid`'s, in the mode `on`. -/
theorem isServerBuiltOn_mid (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    isServerBuiltOn (GF := GF) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N ⊢
      isServerBuiltOn s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N ∗
        srvMemberIDAddr s ↦□ γn.id ∗ ⌜γn.id ∈ ρ.raft.raft.cfg⌝ := by
  iintro H
  iunfold isServerBuiltOn at H
  iNamed H
  have hm : γn.id ∈ ρ.raft.raft.cfg := by rw [ReqNames.raft, Hρrd]; exact Hmidc
  iframe Hmid
  isplitl
  · iunfold isServerBuiltOn
    iframe % # ∗
  ipureintro; exact hm

end lemmas

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.isServerBuilt_of_gapM
