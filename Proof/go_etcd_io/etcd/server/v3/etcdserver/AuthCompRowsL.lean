/- Lean-first (no Rocq counterpart).

**`start`'s and `run`'s construction rows at the start mode** (d4-hsc P10 piece 1, 2026-12-11; the P10 plan, #92
7608364206, row 7): `AuthCompRows`' `srvBuiltRestartR`, `srvBuiltRC`, `isServerBuiltC`, `srvRestartAtR`,
`srvRunRestartR`, `isServerRunC`, with the snapshot path's resources `srvSnapOwnL lent` and the stop's slot
`srvStop.slotL lent` (`SnapOwnL.lean`) in place of `srvSnapOwn`/`srvStop.slot`; the plain mode `none` is today's row,
by `rfl` (`…L_none`). New copies, not in place: the swap waits for the coordinator (approval items A1-A3).

`isServerBuiltC_of_gapL` is `isServerBuiltC_of_gap` at a lent first start: from `NewServer.wp_proofLent`'s built part
`srvBuiltGL (some i0)`, the loop's WAL view raft's lend parks (`rnWalViewKF … rnViewK0 f`, `rnLoopTok_of_preKF`), the
snapshot install's ticket at the start (`L.Tk γB i0 J 0`, from its provider over code's share of the backend's path) and the
slot at the mode, `start`'s construction premise at the crash mode.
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
    (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName)
    (qo : Option Qp := none)
    -- (ledger "D1b item 1") the old generation's batch-lock family (`srvSnapOwnL`'s)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 start at the families") the applier's channel and backend row
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family (`srvSnapOwnL`'s)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    IProp GF :=
  iprop(∃ P : List EntryModel, ⌜P <+: γn.a0 ∧ lastTermIs P at₀⌝ ∗
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
      rnSnapOnceR γn.node.reg γn.node.cl γn.key ms γn.γs (W64 P.length) at₀ γr.raft γn.k0 γn.a0 γr.cursor γn.nl γn.snap0) ∗
    rnLoopTok γn P ∗ rnApplyTok γn P ∗
    applyBuiltR C s γ ci b E γr k0 ai₀ c₀ x₀ γn.a0 (W64 P.length) γn.t0 lw qo Chan be ∗
    srvSnapOwnL lent s ci E γr γ (ai₀ + W64 γn.a0.length) TMs TMh)

set_option linter.unusedVariables false in
/-- **`srvBuiltRC` at the start mode** (`srvBuiltRCL_none`): the restart point `HBr` at the mode. -/
def srvBuiltRCL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none)
    -- (2026-12-14, #92 7694885888; ledger) the lock's hook data (`srvBeHooked`), the stored hook's triple, the
    -- index's pair predicate (`isServerCI`) and the meta-snapshot row; defaults as before (the saved restart binds
    -- `gBoot` and the tag at its own spec)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (MS : IProp GF := srvMetaSnap γr.raft.raft.cl γ)
    -- (ledger "Amendment D1 start at the families") the applier's channel and backend row
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family (`srvSnapOwnL`'s)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv Lk CIP ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v PrW TMs HkS
      (SrvLent.tmhOpt lent TMs TMh)) ∗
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
    "Hwth" ∷ srvWalAt lent γn s (1 : Qp).half γr ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    "#HmetaSnap" ∷ MS ∗
    "HBr" ∷ srvBuiltRestartRL lent C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ ρ.lw qo TMs Chan be TMh ∗
    "Hsend" ∷ Er.S ∗
    "Hrdone" ∷ rnWorkerStartTok Er γn (srvRAddr s) ∗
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
    "Hstopping" ∷ srvStoppingBuilt s ∗
    "Hctx" ∷ (∃ c : GoInterface, srvCtxAddr s ↦ c) ∗
    "Hcancel" ∷ (∃ c : GoFunc, srvCancelAddr s ↦ c) ∗
    "Hread" ∷ (∃ r : Loc, srvReadAddr s ↦ r) ∗
    "Hlc" ∷ ((∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗ srvLeaseStartOwn s) ∗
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
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none)
    -- (2026-12-14, #92 7694885888; ledger) the lock's hook data (`srvBeHooked`), the stored hook's triple, the
    -- index's pair predicate (`isServerCI`) and the meta-snapshot row; defaults as before (the saved restart binds
    -- `gBoot` and the tag at its own spec)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (MS : IProp GF := srvMetaSnap γr.raft.raft.cl γ)
    -- (ledger "Amendment D1 start at the families") the applier's channel and backend row
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family (`srvSnapOwnL`'s)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    IProp GF :=
  iprop(srvBuiltRCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh ∗
    "Hskeep" ∷ srvStop.slotL lent s E γn Er)

/-- **`srvRestartAtR` at the start mode** (`srvRestartAtRL_none`): the snapshot path's resources `srvSnapOwnL lent`. -/
def srvRestartAtRL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName)
    (A₀ : List EntryModel) (ai : w64) (rt₀ : w64) (lw : GName) (qo : Option Qp := none)
    -- (ledger "Amendment D1 run.spec") the starting generation's batch-lock family (`srvSnapOwnL`'s)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 run channel and row") the applier's channel and backend row (`applyResRL`'s)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family (`srvSnapOwnL`'s)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool) (g₀ : w64) (sa₀ : auth.AuthState),
    applyThreadOpt γ qo st₀ ∗
    ⌜loopOk γ st₀ ai ∧ g₀ = ciEff γ st₀.k ∧ uint.Z g₀ = uint.Z ai₀ + A₀.length⌝ ∗
    applyBackend γ ci b ∗ ⌜srvBeTie E b⌝ ∗ ciApplying ci a t ∗
    ciRaftTerm γ.ci rt₀ ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    srvWgReader s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVC C s E γw γ lw x₀ sa₀ (be s E lw) (Chan γ lw) ∗
    srvAppliedOwn γr g₀ ∗ appliedLogAt γr g₀ x₀.log ∗ kvRunM γr ai₀ c₀ A₀ x₀ sa₀ ∗
    srvRestM E γr k0 A₀ ∗ srvApRes s γr k0 A₀ ∗ srvForceSnapAddr s ↦ f ∗ acTok γr.raft C (ciEff γ st₀.k) ∗
    srvSnapOwnL lent s ci E γr γ g₀ TMs TMh ∗
    ciLoadSup γr.raft.raft.cl γ st₀)

/-- **`srvRunRestartR` at the start mode** (`srvRunRestartRL_none`). -/
def srvRunRestartRL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName) (qo : Option Qp := none)
    -- (ledger "Amendment D1 run.spec") the starting generation's batch-lock family (`srvRestartAtRL`'s)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 run channel and row") the applier's channel and backend row (`applyResRL`'s)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family (`srvSnapOwnL`'s)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop(∃ (A₀ P : List EntryModel),
    ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      γn.a0 = A₀ ∧ P <+: A₀ ∧ lastTermIs P at₀ ∧
      (∀ m ∈ A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z ai₀ + A₀.length + 1 < 2 ^ 64 ∧
      (clusterNoSnap γn.node.cl → A₀ = [])⌝ ∗
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
      rnSnapOnceR γn.node.reg γn.node.cl γn.key ms γn.γs (W64 P.length) at₀ γr.raft γn.k0 A₀ γr.cursor γn.nl γn.snap0) ∗
    srvRestartAtRL lent C s γ ci b E γr k0 ai₀ c₀ x₀ γw A₀ (W64 P.length) γn.t0 ρ.lw qo TMs Chan be TMh ∗
    rnLoopTok γn P ∗ rnApplyTok γn P)

/-- **What `run` needs, at the start mode**: `HRr` and the stop's slot at the mode. (Ledger "Amendment D1 run.spec":
generic in the server's families, with the meta-snapshot row at every generation's family and the mirror row's seed
`MirS`; `isServerRunCL_none`, unused, deleted: the plain mode is no longer `isServerRunC`'s text.) -/
def isServerRunCL (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (γg : GoNames) (γcx : context.ContextNames) (γd : ChanNames) (v : RunFields)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (SP : IProp GF := iprop(False)) (DQ : IProp GF := iprop(True))
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 run.spec") the server's CI and hook predicates, the batch lock's family per backend
    -- generation and the starting generation's tag (`applyResRL`'s), and the seed of the loop's mirror row
    -- (`run.wp_proofLink`'s `runSeedLaw`); defaults as before
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (tag0 : Option Nat := none)
    -- (ledger "Amendment D1 run channel and row") the seed at the apply names too
    (MirS : ApplyNames → RNNames GF → IProp GF := fun _ _ => iprop(True))
    -- (ledger "Amendment D1 run channel and row") the applier's channel and backend row (`applyResRL`'s)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (`srvRunRestartRL`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : IProp GF :=
  iprop("#Hsrv" ∷ isServerC C s γ ci TM E ρ γr Lk PrW (CIPc γr.raft.raft.cl) HkS (TMt γr.raft.raft.cl tag0)
      (SrvLent.tmhOpt lent (TMt γr.raft.raft.cl tag0) (TMht γr.raft.raft.cl tag0)) ∗
    "#Hsa" ∷ isServerApplyAll s γr ∗
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    -- (ledger "Amendment D1 run.spec") at every generation's family (the snapshot job's at `some j`)
    "#HmetaSnap" ∷ (∀ tag : Option Nat, srvMetaSnap γr.raft.raft.cl γ (TMt γr.raft.raft.cl tag)) ∗
    "Hmirs" ∷ MirS γ γn ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "HRr" ∷ srvRunRestartRL lent C s γ ci b E ρ γr k0 Er γn ai₀ at₀ c₀ x₀ ρ.wait qo (TMt γr.raft.raft.cl tag0) Chan be
      (TMht γr.raft.raft.cl tag0) ∗
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    "Hwth" ∷ srvWalAt lent γn s (1 : Qp).half γr ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "#Hkvf" ∷ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
    "#Hrf" ∷ srvRunFieldsAt s γr γg γcx v SP ∗
    "#Hrvk" ∷ srvRevokeCtx s E ρ γr γg ∗
    "Hsend" ∷ Er.S ∗ "Hrdone" ∷ rnWorkerStartTok Er γn (srvRAddr s) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hdc" ∷ ownBroadcastChan v.done γd DQ .Pending ∗
    "Hclose" ∷ token γg.close ∗
    "Hlr" ∷ srvLgReader s ∗
    "#HWB" ∷ (∃ γp : WTNames, srvWTPool E γp ∗ srvWTAt γp.cnt ai₀ ∗
      dghostVar γp.reg DFrac.discard (some γg.run)) ∗
    "#Hsnapb" ∷ srvSnapROM lent s ci E γr ∗
    "#Hsncfg" ∷ (∃ sc scu : w64, srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc ∗
      srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu) ∗
    -- (#102 item 6, C0, 2026-12-22) the slot less the hash monitors' two store readers, and the right to them after
    -- `wg.Wait()`
    "Hskeep" ∷ srvStop.slotOwedL lent s E γn Er ∗
    "Hmown" ∷ srvMonOwed E γg ∗
    "Hrown" ∷ srvReqRdOwed γg E.γ E.γlv)
end defs

section bridges
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem srvBuiltRestartRL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) :
    srvBuiltRestartRL (GF := GF) none C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ lw =
      srvBuiltRestartR C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ lw := rfl

theorem srvBuiltRCL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    srvBuiltRCL (GF := GF) none C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW = srvBuiltRC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW := rfl

theorem isServerBuiltCL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltCL (GF := GF) none C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW = isServerBuiltC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW := rfl

theorem srvRestartAtRL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName)
    (A₀ : List EntryModel) (ai : w64) (rt₀ : w64) (lw : GName) :
    srvRestartAtRL (GF := GF) none C s γ ci b E γr k0 ai₀ c₀ x₀ γw A₀ ai rt₀ lw =
      srvRestartAtR C s γ ci b E γr k0 ai₀ c₀ x₀ γw A₀ ai rt₀ lw := rfl

theorem srvRunRestartRL_none (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF) (γn : RNNames GF)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName) :
    srvRunRestartRL (GF := GF) none C s γ ci b E ρ γr k0 Er γn ai₀ at₀ c₀ x₀ γw =
      srvRunRestartR C s γ ci b E ρ γr k0 Er γn ai₀ at₀ c₀ x₀ γw := rfl

end bridges

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {γr0 : SrvRaft} {γk : KVNames}

/-- `srvBuiltRestartR_first` at the mode: a first start's construction conjuncts, the snapshot rows `srvSnapBootL`. -/
theorem srvBuiltRestartRL_first (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (b : GoInterface) (E : apply.AEnv GF) (γr : ReadNames) (γn : RNNames GF) (ai₀ at₀ c₀ : w64)
    (x₀ : apply.ApplyKV) (ha0 : γn.a0 = []) (hai : ai₀ = W64 0) (hc : c₀ = ai₀) (ht0 : γn.t0 = W64 0) :
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
        rnSnapOnce (GF := GF) γn.node.reg γn.node.cl γn.key ms γn.γs ai₀ at₀ γr.cursor γn.nl γn.snap0) ∗
      rnLoopTok γn [] ∗ rnApplyTok γn [] ∗ applyBuiltC C s γ ci b E γr ai₀ c₀ x₀ lw ∗
      srvSnapBootL lent s ci E γr γ ⊢
    srvBuiltRestartRL lent C s γ ci b E γr (γr.raft.raft.boot.length) γn ai₀ at₀ c₀ x₀ lw := by
  iintro ⟨⟨%ms, #Hms, Hsnap⟩, Hloop, Happly, Happ, Hsnapb⟩
  iunfold srvBuiltRestartRL
  iexists []
  rw [ha0, ht0]
  rw [show W64 (([] : List EntryModel).length) = ai₀ by rw [hai]; rfl]
  iframe Hloop Happly
  isplitr
  · ipureintro; exact ⟨List.nil_prefix, Or.inl rfl⟩
  isplitl [Hsnap]
  · iexists ms; iframe Hms
    iapply rnSnapOnceR_first $$ Hsnap
  isplitl [Happ]
  · iapply applyBuiltR_first C s γ ci b E γr ai₀ c₀ x₀ hc $$ Happ
  rw [show ai₀ + ai₀ = W64 0 by rw [hai]; rfl]
  icases srvSnapOwnL_of_boot lent s ci E γr γ $$ Hsnapb
    with ⟨Hso, -⟩
  iexact Hso

/-- (P10, D6) **`start`'s construction premise at a lent first start** (`isServerBuiltC_of_gap` at the crash mode): from
`NewServer.wp_proofLent`'s built part `srvBuiltGL (some i0)` and its build gap, the loop's WAL view that raft's lend
parks (`rnWalViewKF … rnViewK0 f`: with `rnLoopTokPreK` it gives the loop's token, `rnLoopTok_of_preKF`), the snapshot
install's ticket at the start (`L.Tk γB i0 J 0`: its provider, given code's share of the backend's path at the directory
`J`, gives it back with the ticket) and the stop's slot at the mode. The loop's share is keep mode's (`rnWalTokLK`, which
`rnWalTokLM true` is). -/
theorem isServerBuiltC_of_gapL (L : SrvLent GF) (i0 : Fs.Ino) (f : Bool) (γa : auth.AuthNames) (s : Loc)
    (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (hC : E.authMode = (AuthC.on γa).mode) (hrow : γr.kv.lm = .revocable → L.rowOk E.lpRow γr) (hwal : L.leaseWal = false) (hdf : L.dfSlot = none) :
    srvBuiltGL (some i0) s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N L.Own L.Cb L.Hn ∗ srvBuildGap s γn γr.cursor ai₀ at₀ ∗
        rnWalViewKF γn.walK rnViewK0 f ∗ srvSnapROL L.Rm s ci E γr ∗
        (∀ (γB : backend.BNames) (p : GoString) (J : Fs.Ino), backend.bPathQ γB.db p srvRowShare J -∗
          backend.bPathQ γB.db p srvRowShare J ∗ L.Tk γB i0 J (W64 0)) ∗
        srvStop.slotL (some L) s E γn Er ⊢
      isServerBuiltCL (some L) (.on γa) s γ ci TM E ρ γr (γr.raft.raft.boot.length) Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLK γn (srvRAddr s)) := by
  have hK := srvKVInvsM_C (GF := GF) (.on γa) s E γr
  have hA := applyBuiltOn_C (GF := GF) (lw := ρ.lw) γa s γ ci b E γr ai₀ c₀ x₀ hC
  try dsimp only [AuthC.isOn] at hK
  unfold srvBuiltGL srvBuildGap srvUberRowM
  iintro ⟨⟨#Hci, #Hlp, ⟨%v, #Hfb⟩, #Hreqb, ⟨%vr, #Hrdb⟩, #Hrunb, Hcrun, #Hsab, #Hai, #Hkvi, #Hti, #Hci',
      #Hrn, %HEr, Hrunh, Hwth, Hwtl, %Hdisk, %Hslg, %Hρrd, #Hmid, %Hmidc, #HmetaSnap, Hloop, Hsend, Happly, Hrdone,
      #Hcci, #Hwci, Hw, Haw, Htpp, Hdone, Hstop, Hstopping,
      Hctx, Hcancel, Hread, Hlc, Hsc, Hscu, Hwg, HwgMu, Hcomm, Hnot, Happ, Hlr, Hlrl, Hfcr,
      ⟨%kv, #Hkv, #HisKV, %HkvE⟩, HWB, #HNR, #Hcv, %Hbound, #Hrvkb,
      ⟨%ua, Hua, #HuB, #Hfor, Hakv⟩, Hwtok, Hsnapb⟩, Hsnap, Hview, #HroL, Htk, Hsk⟩
  obtain ⟨h1, h2, h3, h4a, h4b⟩ := HEr
  -- the loop's token from the parked view (D6)
  ihave Hloop := rnLoopTok_of_preKF γn f $$ [Hloop Hview]
  · iframe Hloop Hview
  -- the snapshot path's rows at the mode, with the ticket
  ihave Hsnapb := srvSnapBootL_of_M L i0 s ci E γr γ hrow hdf $$ [Hsnapb Htk]
  · iframe Hsnapb HroL Htk
  -- the apply thread's resources (`isServerBuilt_of_gapOn`'s, then `isServerBuiltM_C`'s)
  ihave %Hrw := srvKVInvsM_rows true s E γr $$ Hkvi
  ihave Happ : applyBuiltOn s γ ci b E γr ai₀ c₀ x₀ ρ.lw $$ [Happ Hua Hakv]
  · unfold applyBuiltNAM applyBuiltNAOn applyBuiltOn
    rw [srvRestM_nil E γr (Hrw rfl).2]
    icases Happ with ⟨%st₀, %a, %t, %fl, Hth, %Hok, Hbe, %Hbt, Hca, Hrt, Hlg, Hbm, Hrdk, Hbo, Hra, Har, Hrdat, Hao, Hal,
      Hkr, Hfs⟩
    iexists st₀, a, t, fl
    iframe Hth Hbe Hca Hrt Hlg Hbm Hrdk Hbo Hra Har Hrdat Hao Hal Hfs
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hbt
    isplitl [Hua Hakv]
    · iexists ua
      iframe Hua HuB Hfor Hakv
    iapply kvRun_nil_on $$ Hkr
  ihave Happ := hA.1 $$ Happ
  ihave HBr := srvBuiltRestartRL_first (some L) (.on γa) s γ ci b E γr γn ai₀ at₀ c₀ x₀ h4a h3.2.2
    (by have := h3.1; have := h3.2.2; subst ai₀; word) h4b $$ [Hsnap Hloop Happly Happ Hsnapb]
  · iframe Hsnap Hloop Happly Happ Hsnapb
  ihave #Hfb2 : (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v) $$ []
  · unfold srvFieldsBuiltNA
    iexists v
    unfold srvFieldsBuilt
    try dsimp only [SrvLent.tmhOpt]
    iframe Hfb
  ihave #Hrdb2 : (∃ v : ReadFields, srvReadBuilt s E v) $$ []
  · unfold srvReadBuiltNK
    iexists { vr with kv := kv }
    unfold srvReadBuilt
    iframe Hkv HisKV Hrdb
    ipureintro; exact HkvE
  ihave #Hkvi2 := hK.1 $$ Hkvi
  have HEr3 : Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧ (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) :=
    ⟨h1, h2, h3⟩
  unfold isServerBuiltCL srvBuiltRCL
  dsimp only [SrvLent.ownOpt, SrvLent.cbOpt, SrvLent.hnOpt, SrvLent.tmhOpt]
  ihave Hwth : srvWalAt (some L) γn s (1 : Qp).half γr $$ [Hwth]
  · simp only [srvWalAt, srvLeaseWal, hwal, Bool.false_eq_true, ↓reduceIte]
    iframe Hwth; iintro !> %_; itrivial
  iframe Hsk
  iframe Hci Hlp Hfb2 Hreqb Hrdb2 Hrunb Hcrun Hsab Hai Hkvi2 Hti Hci' Hrn Hrunh Hwth Hwtl Hmid HmetaSnap HBr Hsend
  iframe Hrdone HNR Hcv Hcci Hwci Hrvkb Hw Haw Htpp Hdone Hstop Hstopping Hctx Hcancel Hread Hlc Hsc Hscu Hwg HwgMu
  iframe Hcomm Hnot Hlr Hlrl Hfcr HWB Hwtok
  iframe %

/-- (#102 item 6, 2026-12-22) The request names of a built server are its read names. -/
theorem isServerBuiltCL_rd (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isServerBuiltCL (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ⊢ ⌜ρ.rd = γr⌝ := by
  iintro H
  iunfold isServerBuiltCL at H
  icases H with ⟨H, -⟩
  iunfold srvBuiltRCL at H
  iNamed H
  ipureintro; exact Hρrd

/-- `isServerBuiltC_mid` at the mode. -/
theorem isServerBuiltCL_mid (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isServerBuiltCL (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ⊢
      isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ∗
        srvMemberIDAddr s ↦□ γn.id ∗ ⌜γn.id ∈ ρ.raft.raft.cfg⌝ := by
  iintro H
  iunfold isServerBuiltCL at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRCL at H
  iNamed H
  have hm : γn.id ∈ ρ.raft.raft.cfg := by rw [ReqNames.raft, Hρrd]; exact Hmidc
  iframe Hmid
  isplitl
  · iunfold isServerBuiltCL
    iframe Hskeep
    iunfold srvBuiltRCL
    iframe % # ∗
  ipureintro; exact hm

/-- `isServerBuiltC_cv` at the mode. -/
theorem isServerBuiltCL_cv (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isServerBuiltCL (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ⊢
      isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ∗ clusterVersionOk s := by
  iintro H
  iunfold isServerBuiltCL at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRCL at H
  iNamed H
  iframe Hcv
  iunfold isServerBuiltCL
  iframe Hskeep
  iunfold srvBuiltRCL
  iframe % # ∗

/-- `isServerBuiltC_rn` at the mode. -/
theorem isServerBuiltCL_rn (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isServerBuiltCL (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ⊢
      isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ∗
        isRaftNode Er γn (srvRAddr s) := by
  iintro H
  iunfold isServerBuiltCL at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRCL at H
  iNamed H
  iframe Hrn
  iunfold isServerBuiltCL
  iframe Hskeep
  iunfold srvBuiltRCL
  iframe % # ∗

/-- `isServerBuiltC_lead` at the mode (lease timing S5 stage B; ported to the start mode at the merge of lean
`2c9e2ede02`, 2026-12-11). -/
theorem isServerBuiltCL_lead (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isServerBuiltCL (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ⊢
      isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ∗ leadCell (srvLeadAddr s) ρ.raft.raft.cl γn.id := by
  iintro H
  iunfold isServerBuiltCL at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRCL at H
  iNamed H
  ihave #Hfb' := Hfb
  icases Hfb' with ⟨%v, Hfb'⟩
  iunfold srvFieldsBuilt at Hfb'
  icases Hfb' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, #HmidF, #Hli, -⟩
  icombine Hmid HmidF gives %HmidEq
  ihave #Hli : leadCell (srvLeadAddr s) ρ.raft.raft.cl γn.id $$ []
  · rw [ReqNames.raft, Hρrd, HmidEq]; iexact Hli
  iframe Hli
  iunfold isServerBuiltCL
  iframe Hskeep
  iunfold srvBuiltRCL
  iframe % # ∗

/-- What `NewServer` builds for the goroutines' reader slots (`srvRevokeBuilt`), at the mode (#102 item 11, 2026-12-22:
`monitorClusterVersions`'s goroutines borrow from it). -/
theorem isServerBuiltCL_revoke (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isServerBuiltCL (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ⊢
      isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo ∗ srvRevokeBuilt s E := by
  iintro H
  iunfold isServerBuiltCL at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRCL at H
  iNamed H
  iframe Hrvkb
  iunfold isServerBuiltCL
  iframe Hskeep
  iunfold srvBuiltRCL
  iframe % # ∗

/-- `srvBuiltRestartR_verApp` at the mode. -/
theorem srvBuiltRestartRL_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (lent : Option (SrvLent GF)) (C : AuthC) (b : GoInterface)
    (γr : ReadNames) {k0 : Nat} (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (qo : Option Qp := none)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 start at the families") the applier's channel and backend row
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    srvBuiltRestartRL lent C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ lw qo TMs Chan be TMh ⊢ ∃ γcv bv,
      membership.rcVerAppAt cl γcv bv ∗
      (∀ b', membership.rcVerAppAt cl γcv b' -∗
        srvBuiltRestartRL lent C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ lw qo TMs Chan be TMh) := by
  iintro H
  iunfold srvBuiltRestartRL at H
  icases H with ⟨%P, %HP, Hms, Hloop, Happ, Happly, Hso⟩
  ihave ⟨%γcv, %bv, Hva, Hback⟩ := applyBuiltR_verApp hE C b γr ai₀ c₀ x₀ _ _ _ qo Chan be $$ Happly
  iexists γcv, bv
  iframe Hva
  iintro %b' Hva
  ihave Happly := Hback $$ %b' Hva
  iunfold srvBuiltRestartRL
  iexists P
  iframe Hms Hloop Happ Happly Hso
  ipureintro; exact HP

end lemmas

end EtcdGrove
end Perennial
