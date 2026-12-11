/- Lean-first (no Rocq counterpart).

**`start`'s and `run`'s construction rows at the start mode** (d4-hsc P10 piece 1, 2026-12-11; the P10 plan, #92
7608364206, row 7): `AuthCompRows`' `srvBuiltRestartR`, `srvBuiltRC`, `isServerBuiltC`, `srvRestartAtR`,
`srvRunRestartR`, `isServerRunC`, with the snapshot path's resources `srvSnapOwnL lent` and the stop's slot
`srvStop.slotL lent` (`SnapOwnL.lean`) in place of `srvSnapOwn`/`srvStop.slot`; the plain mode `none` is today's row,
by `rfl` (`…L_none`). New copies, not in place: the swap waits for the coordinator (approval items A1-A3).

`isServerBuiltC_of_gapL` is `isServerBuiltC_of_gap` at a lent first start: from `NewServer.wp_proofLent`'s built part
`srvBuiltGL (some i0)`, the loop's WAL view raft's lend parks (`rnWalViewKF … rnViewK0 f`, `rnLoopTok_of_preKF`), the
snapshot install's ticket `L.Tk` and the slot at the mode, `start`'s construction premise at the crash mode.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterVerApp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalViewKF

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

/-- **`srvBuiltRestartR` at the start mode** (`srvBuiltRestartRL_none`): the snapshot path's resources `srvSnapOwnL lent`. -/
def srvBuiltRestartRL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) :
    IProp GF :=
  iprop(∃ P : List EntryModel, ⌜P <+: γn.a0 ∧ lastTermIs P at₀⌝ ∗
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
      rnSnapOnceR γn.node.reg γn.node.cl γn.key ms γn.γs (W64 P.length) at₀ γr.raft γn.a0 γr.cursor γn.nl γn.snap0) ∗
    rnLoopTok γn P ∗ rnApplyTok γn P ∗
    applyBuiltR C s γ ci b E γr ai₀ c₀ x₀ γn.a0 (W64 P.length) γn.t0 lw ∗
    srvSnapOwnL lent s ci E γr γ (ai₀ + W64 γn.a0.length))

set_option linter.unusedVariables false in
/-- **`srvBuiltRC` at the start mode** (`srvBuiltRCL_none`): the restart point `HBr` at the mode. -/
def srvBuiltRCL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E γr.kv.au γr.raft.raft ρ.lw v) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuiltM s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuilt s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    "#Hai" ∷ srvAppliedInvM s E γr ∗
    "#Hkvi" ∷ srvKVInvsC C s E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "%HEr" ∷ ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0)⌝ ∗
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    "HBr" ∷ srvBuiltRestartRL lent C s γ ci b E γr γn ai₀ at₀ c₀ x₀ ρ.lw ∗
    "Hsend" ∷ Er.S ∗
    "Hrdone" ∷ rnWorkerStartTok γn (srvRAddr s) ∗
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "#Hcv" ∷ clusterVersionOk s ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
    "%Hbound" ∷ ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    "#Hrvkb" ∷ srvRevokeBuilt s E ∗
    "Hw" ∷ (∃ w : GoInterface, srvWAddr s ↦ w) ∗
    "Haw" ∷ (∃ aw : GoInterface, srvApplyWaitAddr s ↦ aw) ∗
    "Htpp" ∷ srvTpPend s E.authMode ∗
    "Hdone" ∷ (∃ c : Loc, srvDoneAddr s ↦ c) ∗
    "Hstop" ∷ (∃ c : Loc, srvStopAddr s ↦ c) ∗
    "Hstopping" ∷ (∃ c : Loc, srvStoppingAddr s ↦ c) ∗
    "Hctx" ∷ (∃ c : GoInterface, srvCtxAddr s ↦ c) ∗
    "Hcancel" ∷ (∃ c : GoFunc, srvCancelAddr s ↦ c) ∗
    "Hread" ∷ (∃ r : Loc, srvReadAddr s ↦ r) ∗
    "Hlc" ∷ (∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗
    "Hsc" ∷ (∃ n : w64, srvSnapCountAddr s ↦ n) ∗
    "Hscu" ∷ (∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝) ∗
    "Hwg" ∷ srvWgAddr s ↦ (zero_val sync.WaitGroup) ∗
    "HwgMu" ∷ srvWgMuAddr s ↦ (zero_val sync.RWMutex) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hnot" ∷ (∃ x : Loc × NeedNames, ghostVar γr.notifier 1 x) ∗
    "Hlr" ∷ srvLgReader s ∗
    "Hlrl" ∷ srvLgReader s ∗
    "Hfcr" ∷ (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n) ∗
    "HWB" ∷ srvWTBudget E ∗
    "Hwtok" ∷ idWaitTok ρ.ids)

/-- **`start`'s construction premise at the start mode** (`isServerBuiltCL_none`): `srvBuiltRCL` and the stop's slot at the mode. -/
def isServerBuiltCL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    IProp GF :=
  iprop(srvBuiltRCL lent C s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW ∗
    "Hskeep" ∷ srvStop.slotL lent s E γn Er)

/-- **`srvRestartAtR` at the start mode** (`srvRestartAtRL_none`): the snapshot path's resources `srvSnapOwnL lent`. -/
def srvRestartAtRL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName)
    (A₀ : List EntryModel) (ai : w64) (rt₀ : w64) (lw : GName) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool) (g₀ : w64) (sa₀ : auth.AuthState),
    applyThread γ st₀ ∗
    ⌜loopOk γ st₀ ai ∧ g₀ = ciEff γ st₀.k ∧ uint.Z g₀ = uint.Z ai₀ + A₀.length⌝ ∗
    applyBackend γ ci b ∗ ciApplying ci a t ∗
    (∃ rt : w64, ciRaftTerm γ.ci rt ∗ ⌜rt₀ ≠ W64 0 → rt ≠ W64 0⌝) ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    srvWgReader s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVC C s E γw γ lw x₀ sa₀ ∗
    srvAppliedOwn γr g₀ ∗ appliedLogAt γr g₀ x₀.log ∗ kvRunM γr ai₀ c₀ A₀ x₀ sa₀ ∗
    srvRestM E γr A₀ ∗ srvApRes s γr A₀ ∗ srvForceSnapAddr s ↦ f ∗ acTok C (ciEff γ st₀.k) ∗
    srvSnapOwnL lent s ci E γr γ g₀ ∗
    ciLoadSup γr.raft.raft.cl γ st₀)

/-- **`srvRunRestartR` at the start mode** (`srvRunRestartRL_none`). -/
def srvRunRestartRL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName) : IProp GF :=
  iprop(∃ (A₀ P : List EntryModel),
    ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      γn.a0 = A₀ ∧ P <+: A₀ ∧ lastTermIs P at₀ ∧
      (∀ m ∈ A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z ai₀ + A₀.length + 1 < 2 ^ 64 ∧
      (clusterNoSnap γn.node.cl → A₀ = [])⌝ ∗
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
      rnSnapOnceR γn.node.reg γn.node.cl γn.key ms γn.γs (W64 P.length) at₀ γr.raft A₀ γr.cursor γn.nl γn.snap0) ∗
    srvRestartAtRL lent C s γ ci b E γr ai₀ c₀ x₀ γw A₀ (W64 P.length) γn.t0 ρ.lw ∗
    rnLoopTok γn P ∗ rnApplyTok γn P)

/-- **What `run` needs, at the start mode** (`isServerRunCL_none`): `HRr` and the stop's slot at the mode. -/
def isServerRunCL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (γg : GoNames) (γcx : context.ContextNames) (γd : ChanNames) (v : RunFields)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (SP : IProp GF := iprop(False)) (DQ : IProp GF := iprop(True))
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) : IProp GF :=
  iprop("#Hsrv" ∷ isServerC C s γ ci TM E ρ γr ∗
    "#Hsa" ∷ isServerApplyAll s γr ∗
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "HRr" ∷ srvRunRestartRL lent C s γ ci b E ρ γr Er γn ai₀ at₀ c₀ x₀ ρ.wait ∗
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "#Hkvf" ∷ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
    "#Hrf" ∷ srvRunFieldsAt s γr γg γcx v SP ∗
    "#Hrvk" ∷ srvRevokeCtx s E ρ γr γg ∗
    "Hsend" ∷ Er.S ∗ "Hrdone" ∷ rnWorkerStartTok γn (srvRAddr s) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hdc" ∷ ownBroadcastChan v.done γd DQ .Pending ∗
    "Hclose" ∷ token γg.close ∗
    "Hlr" ∷ srvLgReader s ∗
    "#HWB" ∷ (∃ γp : WTNames, srvWTPool E γp ∗ srvWTAt γp.cnt ai₀ ∗
      dghostVar γp.reg DFrac.discard (some γg.run)) ∗
    "#Hsnapb" ∷ (∃ γt : GName, srvSnapRO s ci E γr γt) ∗
    "#Hsncfg" ∷ (∃ sc scu : w64, srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc ∗
      srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu) ∗
    "Hskeep" ∷ srvStop.slotL lent s E γn Er)
end defs

section bridges
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem srvBuiltRestartRL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) :
    srvBuiltRestartRL (GF := GF) none C s γ ci b E γr γn ai₀ at₀ c₀ x₀ lw =
      srvBuiltRestartR C s γ ci b E γr γn ai₀ at₀ c₀ x₀ lw := rfl

theorem srvBuiltRCL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    srvBuiltRCL (GF := GF) none C s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW = srvBuiltRC C s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW := rfl

theorem isServerBuiltCL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltCL (GF := GF) none C s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW = isServerBuiltC C s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW := rfl

theorem srvRestartAtRL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName)
    (A₀ : List EntryModel) (ai : w64) (rt₀ : w64) (lw : GName) :
    srvRestartAtRL (GF := GF) none C s γ ci b E γr ai₀ c₀ x₀ γw A₀ ai rt₀ lw =
      srvRestartAtR C s γ ci b E γr ai₀ c₀ x₀ γw A₀ ai rt₀ lw := rfl

theorem srvRunRestartRL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName) :
    srvRunRestartRL (GF := GF) none C s γ ci b E ρ γr Er γn ai₀ at₀ c₀ x₀ γw =
      srvRunRestartR C s γ ci b E ρ γr Er γn ai₀ at₀ c₀ x₀ γw := rfl

theorem isServerRunCL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (γg : GoNames) (γcx : context.ContextNames) (γd : ChanNames) (v : RunFields)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (SP DQ LW : IProp GF) :
    isServerRunCL (GF := GF) none C s γ ci TM E ρ γr Er γn γg γcx γd v b ai₀ at₀ c₀ x₀ SP DQ LW =
      isServerRunC C s γ ci TM E ρ γr Er γn γg γcx γd v b ai₀ at₀ c₀ x₀ SP DQ LW := rfl

end bridges

end EtcdGrove
end Perennial
