/- Lean-first (no Rocq counterpart).

**`NewServer`'s built part at a first start over the skeleton** (G2, d4 hSC M1, 2026-12-11; the lead's F-B2 ruling (ii)):
`srvBuiltGL`'s rows (`NewServerLentDefs.lean`) with the snapshot path's directory invariant at the data store's removal
facts `Rm` (`srvSnapBootF`; P0, ledger "P0: one snapshot-directory invariant at a first start": no second counter, the
store's floor is the one threshold). Defs tier. These are the rows of the crash-aware built predicate (L8, `ImgR.BuiltC`'s realization) the glue to law
(4) will use. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapROL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWatchBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerStocks
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveL
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs
public import Proof.go_etcd_io.etcd.server.v3.storage.HooksBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section dirs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- I-F. Code's handle for the path to the snapshot directory on the robust first start.
The born store keeps the root path and both directories’ probe claims for crash recovery. -/
def dataHalfKA (dd : GoString) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (js : Fs.Ino), ⌜dd.length < 2 ^ 60⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗
    Fs.osPathS R (config.snapDirOf dd) DFrac.discard js)

/-- (D30 (4)) **Code's share of a first start's directories at the selector `ka`**: `dataHalfK` (the main tree's first
start, `bootstrap.firstK.law`) or `dataHalfKA` (the robust path's lent first start, `bootFirstS`). `bootOkK`'s
crash-mode `HrDirs`. -/
def dataHalfKSel (ka : Bool) (dd : GoString) : IProp GF :=
  if ka then dataHalfKA dd else dataHalfK dd

end dirs

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-S, P0) **`srvSnapBootM` at the data store's removal facts `Rm`** (`srvSnapROL Rm`, no counter of its own: at a
first start the snapshot directory's invariant is the data store's, at its floor, `dataU.serverRows.law`). -/
def srvSnapBootF (t : Option Fs.Ino) (Rm : w64 → IProp GF) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl) : IProp GF :=
  iprop(srvSnapROL Rm s ci E γr ∗ srvSnapResM t s E γA γr.raft.raft.cl TMs)

/-- (I-L, W06) **`applyBuiltNAOn` at split `applyThreadQ γ q`**: identical to `applyBuiltNAOn` with
`applyThreadQ γ q st₀` in place of `applyThread γ st₀`. -/
def applyBuiltNAOnQ (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (E : apply.AEnv GF)
    (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) (q : Qp) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool),
    applyThreadQ γ q st₀ ∗ ⌜loopOkL γ st₀ ai₀ ∧ c₀ = ciEff γ st₀.k⌝ ∗ applyBackend γ ci b ∗ ⌜srvBeTie E b⌝ ∗
    ciApplying ci a t ∗
    ciRaftTerm γ.ci (W64 0) ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗
    srvBeOwn s E lw ∗ revAuth E x₀.log ∗ srvAuthApplyResB s E srvAuthSt0 ∗
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    srvAppliedOwn γr ai₀ ∗ appliedLogAt γr ai₀ x₀.log ∗ kvRun γr ai₀ c₀ [] x₀ ∗ srvRest E γr γr.raft.raft.boot.length [] ∗
    srvApRes s γr γr.raft.raft.boot.length [] ∗ srvForceSnapAddr s ↦ f ∗ srvTokRights γr.raft E (ciEff γ st₀.k))

/-- (I-L, W06) **`applyBuiltNAM` parameterized by `qo : Option Qp`**: coincides definitionally with
`applyBuiltNAM` at `qo = none` and uses `applyBuiltNAOnQ ... q` at `qo = some q`. -/
abbrev applyBuiltNAMOpt (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName)
    (qo : Option Qp := none) : IProp GF :=
  match qo with
  | none => applyBuiltNAM s γ ci b E γr ai₀ c₀ x₀ lw
  | some q => applyBuiltNAOnQ s γ ci b E γr ai₀ c₀ x₀ lw q

/-- I-L. Meta-snapshot row for `bootOkKP`: at `none`, the exact unfolded `metaTMR` law (so default callers like
`bootOkKP_of_partsF` require zero edits); at `some MS`, `□ MS γA` (always persistent even for abstract `MSo`). -/
abbrev bootMetaSnapOpt (cl : Cluster) (γA : ApplyNames) (MSo : Option (ApplyNames → IProp GF)) : IProp GF :=
  match MSo with
  | none => iprop(□ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
        applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)))
  | some MS => iprop(□ MS γA)

instance bootMetaSnapOpt_persistent (cl : Cluster) (γA : ApplyNames) (MSo : Option (ApplyNames → IProp GF)) :
    Persistent (bootMetaSnapOpt (GF := GF) cl γA MSo) := by
  cases MSo <;> unfold bootMetaSnapOpt <;> infer_instance

/-- I-L. Built-server meta-snapshot row: at `none`, `srvMetaSnap cl γA`; at `some MS`, `□ MS cl γA`. -/
abbrev srvMetaSnapOpt (cl : Cluster) (γA : ApplyNames) (MSo : Option (Cluster → ApplyNames → IProp GF)) : IProp GF :=
  match MSo with
  | none => srvMetaSnap cl γA
  | some MS => iprop(□ MS cl γA)

/-- I-L. Higher-order binder law for threading a boot cursor `gBoot` (with its evidence, e.g. `bootSeal gBoot 0`)
from `bootFreshK.law` through `NewServer.wp_proofFreshCore` into `NewServer.specFreshK` without adding an extra
existential at the ordinary default `fun k => k 0`. -/
def SelGLaw (SelG : (GName → IProp GF) → IProp GF) : Prop :=
  ⊢ ∀ (k : GName → IProp GF) (P : IProp GF),
    (∀ g, (∀ k', k' g -∗ SelG k') -∗ k g -∗ P) -∗ SelG k -∗ P

theorem selGLaw_default : SelGLaw (GF := GF) (fun k => k 0) := by
  unfold SelGLaw
  iintro %k %P H Hk
  iapply H $$ %0 [] Hk
  iintro %k' Hk'; iexact Hk'

theorem selGLaw_exists (E : GName → IProp GF) :
    SelGLaw (GF := GF) (fun k => iprop(∃ g : GName, E g ∗ k g)) := by
  unfold SelGLaw
  iintro %k %P H ⟨%g, HE, Hk⟩
  iapply H $$ %g [HE] Hk
  iintro %k' Hk'; iexists g; iframe HE Hk'

/-- **`srvBuiltGL` with the snapshot rows at the removal facts `Rm`** (`srvSnapBootF`). -/
def srvBuiltGF (t : Option Fs.Ino) (Rm : w64 → IProp GF) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (Own : w64 → IProp GF := fun _ => iprop(True))
    (Cb : Nat → IProp GF := fun _ => iprop(True)) (Hn : IProp GF := iprop(True))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none)
    -- (2026-12-14, #92 7694885888, post-24b; ledger) the lock's hook data (`srvBeHooked`), stored hook's triple,
    -- index's pair predicate (`isServerCI`) and meta-snapshot row; constant defaults matching `srvBuiltRCL`
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (MS : IProp GF := srvMetaSnap γr.raft.raft.cl γ) : IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv Lk CIP ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    -- (I-L, D67 lead 25) the server's backend at the installed write protocol `PrW`
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuiltNA s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v PrW TMs HkS) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuiltM s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuiltNK s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    -- (M2, S4) the compactor's run, once (`start` spends it)
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    "#Hai" ∷ srvAppliedInvM s E γr ∗
    "#Hkvi" ∷ srvKVInvsU s E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "%HEr" ∷ ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      -- (R2d'a A6, DRAFT) a first start: the restart point's backend log `γn.a0` empty; (keepfix (c)
      -- step 1, T2, 2026-11-28) and its start term `0` (`StartNode`'s)
      γn.a0 = [] ∧ γn.t0 = W64 0⌝ ∗
    -- (2026-10-30, the repair) the apply side's half of the node's running token
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    -- (2026-10-31) the WAL's open token: the apply side's half (its disk snapshot's `SaveSnap`, which
    -- `run` gives the raft loop with `raftNode.stop`) and the loop's (`raftNode.start`'s); the disk
    -- cooperating (`storage.diskOk`, `NewServer`'s premise)
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half Own Cb Hn ∗ "Hwtl" ∷ rnWalTokLK γn (srvRAddr s) ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    -- (2026-11-02, the lease-grant plan's D2) in a cluster that grants leases, the open
    -- cases (`srvGrantOpen`, `NewServer`'s precondition); (2026-11-04, the lease-expiry plan's
    -- Part C) as the lease subsystem's sealed premise at some mode (`lease.runCfg`)
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    -- (J8b, 2026-11-01) the server's member id is the raft node's (`srvBuilt`'s)
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    -- (2026-11-02, the cluster-rows stage) the member id a voter (the monitors' permission,
    -- `srvMonitorPermitM_of`: its attribute requests name it)
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    -- (J8b, 2026-11-01) the meta reads of the backends a snapshot opens (`bootOk`'s `#HmetaSnap`)
    "#HmetaSnap" ∷ MS ∗
    "Hloop" ∷ rnLoopTokPreK γn ∗ "Hsend" ∷ Er.S ∗ "Happly" ∷ rnApplyTok γn [] ∗ "Hrdone" ∷ rnWorkerStartTok Er γn (srvRAddr s) ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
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
    "Happ" ∷ applyBuiltNAMOpt s γ ci b E γr ai₀ c₀ x₀ ρ.lw qo ∗
    "Hlr" ∷ srvLgReader s ∗
    "Hlrl" ∷ srvLgReader s ∗
    "Hfcr" ∷ (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n) ∗
    "#Hkv" ∷ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
    "HWB" ∷ srvWTBudget E ∗
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "#Hcv" ∷ clusterVersionOk s ∗
    -- (the backend-auth-split stage, 2026-11-02) within the backend's pool of readers (`2 ^ 28`;
    -- until then `2 ^ 31`, `GoAttach`'s)
    "%Hbound" ∷ ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (revoke-open, 2026-11-06) what `NewServer` built for the revocation
    "#Hrvkb" ∷ srvRevokeBuilt s E ∗
    "Hua" ∷ srvUberRowM s E x₀ γ ρ.lw ∗
    "Hwtok" ∷ idWaitTok ρ.ids ∗
    -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction (`SnapRO.lean`)
    "Hsnapb" ∷ srvSnapBootF t Rm s ci E γr γ TMs)

/-- **The crash-aware built member of a first start** (L8: `ImgR.BuiltC`'s realization, G2; DECISIONS.md "Law (4)'s
post", option (1)): what `NewServer`'s constructors build at a first start over the skeleton (`etcdserver/server.go`
`NewServer`, before `Start`; `NewServer.wp_proofFreshCore`'s success rows but the Start kit): the server's built part
at the backend's crash tag `some i0` at the data store's removal facts `Rm` (`srvBuiltGF`, P0), the build gap, the serve, monitor,
network and lease rows, and the stop's keep with code's share of the data directory (`srvStop.keepL … dataHalfKA`, D30 route (A)), at
some configuration `cfg` with the run's logger `lg`. In place of `memberBuiltLK true …`, whose `isServerBuiltC` is
plain-mode. A realization choice (the lead's ruling): the facade sets `R.BuiltC L := builtCF` (at `⟨G, atCtx L⟩`). -/
def builtCF (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64)
    (lm : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γa : auth.AuthNames) (x : CrashNames)
      (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (i0 : Fs.Ino) (h : WalH GF)
      (Rm : w64 → IProp GF),
    ⌜cfg.Logger' = lg ∧ envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
      γrn.wal.h = h ∧ γrn.walK.x = x⌝ ∗
    srvServeStock srv E ∗
    srvWatchBuilt srv E ∗
    srvBuiltGF (some i0) Rm srv γA ci TM E ρ ρ.rd
      (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn idm (srvTrKey γn γk) (srvTrStopK γk) true) γrn b (W64 0) (W64 0) bootKVOn
      (2 ^ 48 - 1) ∗
    srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
    srvServeBuilt srv E cfg ∗
    srvSVRes srv E ∗
    srvMonitorCfg srv cfg ∗
    srvReadyCloser srv E ∗
    srvNetMember γn srv idm τ ∗ srvTrTok γn τ ∗
    srvServeSlots γn τ ∗
    lease.srvInv srv E lm ∗
    leaseTTLRowR srv ρ.rd.raft.raft.vs ∗
    srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
    □ srvAuthStoreOn srv E.authMode E.RD ∗
    srvStop.keepL srv cfg E γrn γk (dataHalfKA cfg.DataDir'))



end rows

section bootokkp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- (I-L; D67 lead 23, codex-1 #92 7681585391) **The open's hook certificate `Hk`, as the installed writer needs it**:
I-L's certificate of a saved view at its stored index (`ilCert`, at the apply names' opened index) gives `Hk`, and the
hook's last step keeps it. These are `srvFreezeCert_of`'s inputs about `Hk`; the core adds the running link
(`lkCertW_writer`) to make `srvFreezeCert`. -/
def srvHkRow (γA : ApplyNames) (P : backend.BParams) (γr : ReadNames) (k0 : Nat) (Hk : backend.Data → IProp GF) :
    IProp GF :=
  iprop(□ (∀ (S : backend.Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
      □ ilCert γr k0 (uint.nat γA.ph.m0.1) (backend.rbData P S) mm.1 -∗ □ Hk S) ∗
    □ (∀ (st1 st' : backend.BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S))

instance srvHkRow_persistent (γA : ApplyNames) (P : backend.BParams) (γr : ReadNames) (k0 : Nat)
    (Hk : backend.Data → IProp GF) : Persistent (srvHkRow γA P γr k0 Hk) := by
  unfold srvHkRow; infer_instance

/-- (I-B, I-F; D67 lead 23, codex-1 #92 7681585391, 7681693064) **The open's one-use alarm observation**: given the
raft log's empty lower bound and the server's auth resource at the boot state, the observation `restoreAlarms` runs at
the synced writer (`alarmSyncObs`, at the installed `srvPr`, the kit's buckets at the boot rest state), giving the
auth resource back and `R` (the store's handover part, which the born store can only make after this sync). -/
def srvAlarmK (γA : ApplyNames) (d : mvcc.KBReal) (Pk : IProp GF) (γr : ReadNames) (k0 : Nat) (R : IProp GF) :
    IProp GF :=
  iprop(∀ (γa : auth.AuthNames) (stl : Loc) (RD : IProp GF) (q : Qp),
    srvRLogLb γr.raft [] -∗ authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD -∗
    backend.alarmSyncObs d.γB d.P (mvcc.api.mvccW d.gx) Pk (srvPr γr k0 γA.ph.ls) d.be q
      (kitSet (.on γa)) restBootBk iprop(authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗ R))

/-- **`bootOkK` with the backend record's field read-only** (`"#Hbk" ∷ sto.backend' ↦□ bk`; the data helper's ruling:
the data store holds the bootstrapped backend's field persistently, as `bootstrap.lean:229` persists it, since
`backendClose` and the server's rows both read it). Otherwise `bootOkK`'s text (`InvBoot.lean:366`), copied, with the crash arm's directory row `dataHalfKA` (D30 route (A),
the archive's `dataHalfKSel true`). I-B exposes the backend names to index the handle passed to handover. -/
def bootOkKP (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (b : Loc) (t : Option Fs.Ino) (γB₀ : backend.BNames)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (hw : Option (WalH GF) := none)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) (rd : Bool := false)
    -- (I-B, I-L; G1, D67 lead 16) the batch lock's installed resource at the crash tag (the server's `srvPr` at the open's
    -- read names: `bootFreshK.law`), indexed by the apply names
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    -- (I-L, I-B; D67 lead 23) a row beside the open's `newPostKM`, at its hook certificate `Hk` (`bootFreshK.law`'s:
    -- `srvHkRow` and the alarm observation `srvAlarmK`)
    (X : ApplyNames → mvcc.KBReal → (backend.Data → IProp GF) → IProp GF := fun _ _ _ => iprop(True))
    (q : Qp := (1 : Qp).half)
    -- (2026-12-14, #92 7694885888, post-24b; ledger) CI pair predicate, lock metadata predicate, and meta-snapshot row
    (CIP : ApplyNames → GName → GName → w64 → w64 → w64 → IProp GF := fun _ => srvCIP γ.cl)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γ.cl)
    (MSo : Option (ApplyNames → IProp GF) := none) : IProp GF :=
  iprop(∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
      (bw : bootstrappedWAL) (bc : bootstrappedCluster) (bv : bootstrappedRaft) (cv : Config)
      (lok : GoInterfaceOk) (γs : MemStorNames) (pv : List Peer) (ps : List w64)
      (rms : List Loc) (cid : w64) (cil : Loc) (γA : ApplyNames)
      (d : mvcc.KBReal) (D : backend.Data),
    "%HγBtie" ∷ ⌜γB₀ = d.γB⌝ ∗
    -- the records
    "Hb" ∷ b ↦ bs ∗ "Hsto" ∷ bs.storage' ↦ sto ∗ "#Hbk" ∷ sto.backend' ↦□ bk ∗
    "Hbw" ∷ sto.wal' ↦ bw ∗ "Hbc" ∷ bs.cluster' ↦ bc ∗ "Hbv" ∷ bs.raft' ↦ bv ∗
    -- (the keep-alive stage's K7, 2026-11-01, the user's decision) the peers' round tripper a
    -- `*http.Transport` (`bootstrap`'s `prt`, from `rafthttp.NewRoundTripper`, `bootstrap.go:72`:
    -- `transport.NewTimeoutTransport`'s), which `NewServer` stores in `peerRt` and `LeaseRenew`
    -- forwards a follower's renewal through (`srvPeerRt`)
    -- (T5(b) (i), 2026-12-05) and a round tripper of every network (`transport.peerRtOk`)
    "#Hprt" ∷ transport.peerRtOk bs.prt' ∗
    -- (2026-10-31, `notes/axiom-review/savesnap.md`) the WAL, which `NewStorage`'s contract takes
    -- (2026-11-03, the WAL's API, approved change 2; its slot, the slot convention) the new WAL
    -- opened in the configuration's WAL directory, and the purge's right (`wal.bootOk`)
    -- (hNS H3) at the tag `t`: crash mode, lent (`wal.bootOkL`; `wal.bootOkL_bundle` rebuilds `wal.bootOk`)
    "Hwal" ∷ (match t with
      | none => wal.bootOk cfg id cid bw.w'
      | some _ => ∃ h : WalH GF, ⌜hw = none ∨ hw = some h⌝ ∗ wal.bootOkL cfg id cid bw.w' h ∗
          (∃ qp, walAreaHeld h.toWalA qp)) ∗
    -- (D22 S-i, 2026-10-19) the snapshotter (`bootstrapSnapshot`'s `snap.New(lg, cfg.SnapDir())`,
    -- its fields set once), which the transport's snapshot handler and `applySnapshot` use
    -- (restart S6a, approved by the user 2026-11-13 via etcd-grove-81) in the data directory's
    -- snapshot directory (`cfg.SnapDir()`, a function of `DataDir`: `config.snapDirOf`), so that a
    -- restart's snapshotter writes the files of the first start's (wal-link, 2026-11-19, approved
    -- by the user via etcd-grove-03: the directory is the snapshotter's `dir` field, inside
    -- `isSnapshotter`; until then the opaque `snap.snapDBPath bs.ss'` and an equation `Hssp`, a pure
    -- function of the run's location, which made the premise of a cluster of several members
    -- unsatisfiable: `notes/snapdir-crossworld.md`)
    "#Hss" ∷ snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
    -- (restart S6a, M1, approved by the user 2026-11-13 via etcd-grove-81; the first start only,
    -- not `bootOkR`) the right to that snapshot directory (`snap.snapDirOwn`; claim #34, 2026-11-23,
    -- approved by the owner via the coordinator: the file extension's claim on every name of the
    -- directory but `db` and the canonical `.snap.db` names, which `bootstrapSnapshot` carves and the
    -- directory's invariant keeps, `snapDir_init`; until then an environment right over an opaque
    -- predicate)
    -- (hNS H3) at the tag `t`: crash mode, code's half (`snapDirOwnQ`); (hNS H7, T3, 2026-12-08) none: code's halves of
    -- the snapshot directory's claims are `HrDirs`'s `dataHalfK` (the slot's keys), split into this row at H5
    "Hsdo" ∷ (match t with
      | none => snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir'))
      | some _ => iprop(True)) ∗
    -- (S5, 2026-11-18) and the claims on that directory's snapshot names, every index's, free
    -- (`snapFreeAll`: the shared mode's claims on the names `bootstrap`'s new snapshot directory has,
    -- none of them a file), which the directory's invariant keeps for `SaveDBFrom`
    -- (hNS H3) at the tag `t`: crash mode, code's half (`snapFreeAllQ`); (hNS H7, T3) none: in `HrDirs`'s `dataHalfK`,
    -- split into this row at H5
    "Hsfree" ∷ (match t with
      | none => snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir'))
      | some _ => iprop(True)) ∗
    -- `b.raft`: `NodeStartSpec`'s premises
    -- (2026-11-03, S2: until then `heartbeat ≠ 0`, false at `TickMs = 2 ^ 58`) the heartbeat as Go
    -- computes it (`time.Duration(cfg.TickMs) * time.Millisecond`, `bootstrap.go:563`, wrapping)
    -- (2026-11-05: until then `rnStartCfg`'s conjuncts spelled out) the configuration and the
    -- peers (`rnStartCfg`), this node's id, the peers distinct, non-zero, this node among them,
    -- the cluster's voters, and the bootstrap log theirs
    -- (premise-fixes-6) the wrapper's logger the configuration's (`bootstrapRaft`'s
    -- `lg: cfg.Logger`, `bootstrap.go:546,557`), so a zap logger by the contracts' precondition
    -- (`newRaftNode` logs through it; until then only `rnStartCfg`'s `bv.lg' ≠ null`)
    "%Hraft" ∷ ⌜rnStartCfg bv cv lok pv ps ∧ bv.heartbeat' = cfg.TickMs' * W64 1000000 ∧
      bv.lg' = cfg.Logger' ∧
      cv.ID' = id ∧ ps.Nodup ∧ W64 0 ∉ ps ∧
      cv.ID' ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot⌝ ∗
    "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
    "#Hreg" ∷ memStorReg bv.storage' γs ∗
    -- (out_size C2, 2026-11-12; approved by the user via etcd-grove-81) the fresh storage is sized
    -- (`MemStorNames.sz`, a ghost choice: `Append` then takes only entry objects at contents with
    -- `entSizeOk`, and `Entries` returns them cut at `maxSize`), as the node API's `isStorage` asks
    -- of a cluster that bounds proposed data (the server's: `maxData = some 2^30`). True of Go: a
    -- new member's storage is `bootstrapWAL`'s `MemoryStorage()` -- `raft.NewMemoryStorage()`,
    -- `SetHardState`, and `Append` of the fresh WAL's entries, of which there are none
    -- (`bootstrap.go`, `bootstrappedWAL.MemoryStorage`) -- so it holds only the dummy entry `{}`,
    -- without data, which `Entries` never returns; every later entry is one the server's raft loop
    -- appends from a `Ready` (`isRNMemStor`, `entsROz true`)
    "%Hγsz" ∷ ⌜γs.sz = true⌝ ∗
    -- (D19r (B), 2026-10-18) the registry's authority, given empty, back with the new storage
    "Hrauth" ∷ memStorRegAuth (GMap.insert bv.storage' γs.tuple (∅ : GMap Loc MemStorNamesRec)) ∗
    -- (2026-10-30, the repair: raft's two-writer `MemoryStorage` specs) the fresh storage as
    -- `NewMemoryStorage` leaves it: its lock, dummy entry and end, the "no snapshot taken yet"
    -- token (which `run`'s `Snapshot()` reads), its hard state and fresh state (which
    -- `StartNode`'s `bootStorage` takes, `srvMem_bootStorage`). Until then the storage's
    -- `isStorage`/`ownStorage`, the trusted `InitialState` closure, the snapshot token, the
    -- certificate registry's authority and the cap `1`.
    "#Hmlock" ∷ memStorLock bv.storage' γs ∗
    "#Hlog0" ∷ memLog γs 0 DFrac.discard [(zero_val EntryM : EntryM)] ∗ "Hend" ∷ memEnd γs 1 ∗
    "Hsnone" ∷ memSnapNone γs memSnapEmpty ∗
    "Hmeta" ∷ memStorMeta bv.storage' γs (HardStateM.mk (W64 0) (W64 0) (W64 0)) ∗
    "Hfresh" ∷ memStorFresh bv.storage' γs 0 memSnapEmpty ∗
    "Hpeers" ∷ bv.peers' ↦* pv ∗ "#Hctx" ∷ peersCtx pv ctxs ∗
    -- the cluster
    -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1, I1-I2: the approved interim claim) `Hrc`'s lock
    -- invariant now holds the cluster's version slot (`rcVerSlot`: `c.version` nil, or read-only and
    -- known); at boot `NewCluster` leaves it nil (`rcLockInv_boot`)
    "#Hcl" ∷ rnClusterOk bc.cl' ∗ "#Hrc" ∷ membership.isRaftCluster bc.cl' ∗
    -- (lease 7(b), 2026-12-09, coordinator-E #84 7554080062: an exception to #92's pause) the members' peer
    -- URLs the directory's (`srvClusterDir`): the request path's plain leader URLs
    "#Hrcd" ∷ srvClusterDir bc.cl' dir ∗
    "#Hcid" ∷ membership.clusterCid bc.cl' cid ∗ "%Hid" ∷ ⌜bc.nodeID' = id⌝ ∗
    -- (D43 M5e, 2026-10-26, the user's decision) its logger, read-only, a zap logger (sweep
    -- repairs 1, L4: until then only not nil) (`NewClusterFromURLsMap` sets `lg` from the
    -- configuration's logger): what `AddMember` and `RemoveMember` log through, `applyConfChange`'s
    "#Hclg" ∷ (∃ lgc : Loc, membership.rcLgAddr bc.cl' ↦□ lgc ∗ zapLoggerOk lgc) ∗
    -- (audit B4a, 2026-10-18) its `versionChanged` field, owned (the cluster not yet shared):
    -- `NewServer`'s `SetVersionChangedNotifier` writes it without the lock, and the cluster's
    -- apply contract `Hisc` (whose `SetVersion` reads it) is for after, the field read-only
    "Hvcn" ∷ (∃ v : Loc, membership.rcVersionChangedAddr bc.cl' ↦ v) ∗
    "#Hrms" ∷ bc.remotes' ↦*□ rms ∗ "#Hrmsi" ∷ ([∗list] m ∈ rms, memberRO dir m) ∗
    -- (the partition plan's S1, 2026-10-20) no remotes: the contract describes a new cluster's
    -- bootstrap (`Hnosnap`: raft started by `StartNode` with the members as peers, which
    -- `bootstrapRaft` does only for `!haveWAL && cfg.NewCluster`, where `bootstrapCluster` is
    -- `bootstrapNewClusterNoWAL`, whose `remotes` is nil; `remotes` is set only for a member
    -- joining an existing cluster). So `NewServer` calls `AddRemote` never, and the member's
    -- transport has no remote (`transportRemotes t []`, `srvNetMember`), which `CutPeer` needs.
    "%Hrms0" ∷ ⌜rms = []⌝ ∗
    -- (2026-11-03, the final whole-`bootOk` review's M2: until then `Hdirps`, the directory's
    -- members raft's peers, at most `2 ^ 20`, a fact of the caller's `dir` and `γ.vs`, now
    -- `NewServer`'s premise, the transport's slot `rafthttp.bootCfg dir γ.vs`)
    -- (D21 M2, 2026-10-19) the members' records name each member's own URLs (`dir`, D21b's
    -- deployment fact): `Members()` returns members whose peer URLs are the directory's;
    -- (2026-10-24, rafthttp stage 6d) raft's peers, in order (both sorted by id: `Members()`'s
    -- `MembersByID`, `bootstrapRaftFromCluster`'s peers from `MemberIDs()`)
    -- (2026-12-11, `notes/specs-only/ledger.md`, "`bootClusterRows.spec` …", as `bootOkK`: until then the persistent
    -- `Members()` contract, false once the members change) the members `bootstrap` made (`Hmem`'s) the
    -- directory's, `ps` in order (`membersDirOk`; `Members()` of them: `members_wp_dir`)
    "#Hmembers" ∷ ⌜membersDirOk (memBoot γ.boot) ps dir⌝ ∗
    -- the cluster's apply contract (unit N4, 2026-10-17) at the backend's batch lock and any frozen
    -- hook (its writes: one write-back each, `membershipBackend`'s `LockInsideApply`/`Unlock`, as the
    -- stores', D14f); (D22, 2026-10-23: the backend over every bucket) its writes' effect on the
    -- tracked buckets and its in-memory members (`srvRestOwn`), `SetDowngradeInfo` with the write
    -- right (`srvRestRW`); (D22 receiver epochs, S7e, 2026-10-23) on whichever backend its `be` field
    -- names, which `bootstrap` set to the boot backend and gives owned (`clusterBeOn`: no lock guards
    -- it, the apply thread is its only user); until then for the boot backend's batch lock only.
    -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1, `notes/bootstrap-proof-plan.md` §7.1 I3) Only
    -- its rows not yet proved (`clusterApplyRest`: `SetVersion`, `UpdateAttributes`,
    -- `SetDowngradeInfo`, the cluster not nil); its `Version`/`ID` rows, the lessor's contract
    -- (`lease.clusterOk`, until then `Hclok`) and the monotone `Version()` (`clusterVersionMono`,
    -- until then `Hcvm`) are proved of `Hrc` (the lock's version slot) and `Hcid`: `ClusterLaws.lean`
    -- (cluster-writers, 2026-12-08, coordinator-E #84 7525570448) the rows themselves no longer here:
    -- proved (`clusterApplyRest_of`, `ClusterLaws.lean`, of the writers' specs); only the cluster not nil
    "%Hclnn" ∷ ⌜bc.cl' ≠ null⌝ ∗
    "HclBe" ∷ clusterBeOnU bc.cl' d.be (membership.memUrls (memBoot γ.boot)) ∗
    -- (D22, 2026-10-23; option (i) of "D22c decided") the cluster's in-memory members, as
    -- `bootstrap` made them: the boot log's (`memBoot`, the members whose JSON the bootstrap
    -- entries' contexts are, each with its entry's node as its id: `ccMemberAt`, 2026-11-02, the
    -- backend-auth-split stage)
    -- (2026-12-22) with the apply thread's half of the version field
    "Hmem" ∷ (membership.clusterMem bc.cl' (memBoot γ.boot) ∗ membership.clusterVerTie bc.cl' restBootBk) ∗
    -- the consistent index and the apply protocol
    -- (2026-11-01, the user's decision, "bootOk's boot metadata": until then also `γA.m0 = (0, 0)`,
    -- a literal; now the data's facts `Hm0` and `HmEmpty`)
    "%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    -- (keepfix (c), step 1) the certificate-free triple predicate (step 2: `srvCITriple`); (bootstrap restart
    -- S4-A, 2026-12-02) the pair predicate `srvCIP` (a boot index at raft term 0), the boot ended
    "#HisCI" ∷ isCI cil γA.ci (CIP γA γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
    -- (D43 M5e, 2026-10-26, the user's decision) the backend's hooks, as `NewBackendHooks(cfg.Logger,
    -- ci)` makes them (`bootstrapBackend`, `bootstrap.go:258`): the server's `s.beHooks`, whose
    -- `SetConfState` `applyConfChange` calls, and (D22 J1a, 2026-10-26) which the snapshot path's
    -- `OpenSnapshotBackend` installs on each new backend (2026-11-03, the whole-`bootOk` review,
    -- I: stated once; until then a second copy for J1a)
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    -- (2026-11-01: `consInv_alloc`'s state, processed through the stored index `γA.m0.1`; until
    -- then `⟨0, 0, 0, false⟩`, a hidden copy of the literal)
    -- (keepfix-d, Hthr correction, 2026-11-27) the consistent index as Go leaves it: `bootstrapBackend` loads
    -- it (`bootstrap.go:316/324`, `recoverSnapshot` `:537/:542` at the pin 251a430ce), so its value is the
    -- stored index `γA.m0.1` (until then `0`, which a restart's loaded field contradicts)
    "Hthr" ∷ applyThreadQ γA q ⟨γA.m0.1, γA.m0.1, W64 0, false⟩ ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    -- (keepfix (c), 2026-11-28, R3/7e, approved) the apply thread's mirror of the raft term field: 0 on a
    -- first start (`NewConsistentIndex` zero-values it; no `SetRaftTerm` before `run`)
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    -- the boot backend's meta reads: `#HmetaSnap`'s output at the boot open (`boot_create`,
    -- `SnapApplyOpen.lean`: from the fresh keys and payment rights inside `OpenBackend`'s `openPre`,
    -- with `Hm0`), which `bootstrap`, names-only, does not let `NewServer` derive
    -- (2026-11-29, the meta-read fix: a wand the caller pays with one of the backend's reader slots,
    -- `metaSlot` (`mvcc.bkRTx`), which `applyMeta` owns: its `RLock` takes it, its `RUnlock` gives it
    -- back, its unlocked reads hold it with the batch lock's token, and a `Close` takes its open share
    -- back; until then `#Hmeta`, `isMetaBackend bk.be' (⊤ \ ↑applyN) (readView γA)`, persistent,
    -- whose token-free `RLock`/`RUnlock`/reads the real `readTx` does not meet)
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    -- (2026-11-29, the meta-read fix) the protocol's physical names carry the boot backend's open
    -- token's names (`bootstrap` makes `γA` as `γ0.withPh (futPhys π0 γB)`, `bootstrapBackend.lean`,
    -- and `futPhys` sets them from `γB`): what a `Close` of the backend needs to take the meta
    -- reader's open share back (`applyMeta_share`)
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      -- (I-R; D67 lead 10) the names' meta-read mode, `consInv_alloc`'s
      γA.rd = rd⌝ ∗
    -- (J8a-4, 2026-11-01, the user's decision: `notes/decisions.md`, "J8a-4") the meta reads of a
    -- backend the apply thread opens (`applySnapshot`'s `OpenSnapshotBackend`) at the protocol's
    -- names `π`, over an image whose meta keys are `π.m0`, at its fresh keys and payment rights
    -- (they come back): what `applySnapshot.specSnapM` takes
    "#HmetaSnap" ∷ bootMetaSnapOpt γ.cl γA MSo ∗
    -- the backend of the real instance, with the server's hooks (2026-11-01, J8a-1, approved: and
    -- its parameters `newBackend` configures, well-formed with the batch limit `openLimit cfg`, as
    -- `OpenSnapshotBackend`'s `openPre` requires of a snapshot's backend)
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      -- (the lease-revoke plan, 2026-10-31) the `Lease` bucket in the table, tracked, no hook
      -- keys: what a revocation's deletions from it take (`mvcc.storeRb`)
      mvcc.leaseParams d.P ∧
      -- (2026-11-02, the backend-auth-split stage, item E of the approved restatements) the alarm
      -- and auth buckets in the table (schema's `Alarm`, `Auth`, `AuthUsers`, `AuthRoles`, of
      -- `MustCreateBackendBuckets`' `AllBuckets`): what `NewAlarmStore` and `NewAuthStore` take of
      -- the buckets they create, so that they are among the backend's ghost names
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      -- (2026-11-22, the user's approval, branch `prove-ps2-members`) the membership's buckets in the
      -- table (schema's `Members`, `MembersRemoved`, `Cluster`, which `bootstrap`'s `cl.SetBackend`
      -- creates, `MustCreateBackendBuckets`, and `%HDr` says present): what `RaftCluster.SetBackend`
      -- and `MustDeleteMemberFromBackend` take of them since they were proved, so that they are among
      -- the backend's ghost names
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    -- (2026-11-02, the user's approval, branch `snap-window`) the backend's hooks are the server's
    -- `s.beHooks` (`bootstrapBackend`'s `OpenBackend(cfg, beHooks)`: `bcfg.Hooks = hooks`, which
    -- `New` stores in `b.hooks`): what the merged snapshot's window needs of its commit
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗

    -- (the integration with `construct`, 2026-10-17) what `backend.New` gives (item 6's
    -- `newPostK`, at the server's batch-lock resources: its hooks the server's, so its
    -- `isBackend` names the apply protocol's batch lock), as `bootstrap` leaves it: `D` the data
    -- at its return (the opened file and the empty buckets its sessions created), with an empty
    -- key bucket (a new cluster's); (2026-11-03, the whole-`bootOk` review, A) `N + 7` write-back
    -- tokens (`N` for the entries, seven for the construction) and the open token (`bootLeft`),
    -- not every token (`bFresh`: false after `bootstrap`'s own two write-backs; the bound is the
    -- contract's premise, `N + 7 + bootWB ≤ wbInit`, until then the post's `%HN`); and what
    -- `bootstrap` adds: the store's registration right (`bootBackend_of_bootLeft`
    -- turns `newPostK` into the resources `NewServer` uses)
    -- (hNS H3) at the tag `t` (`newPostKM`; `newPostK` is the tag `none`'s, `backend.newPostK_eq`)
    "Hnew" ∷ (match t with
      | none => backend.newPostK d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D
      | some _ => ∃ Hk : backend.Data → IProp GF, backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D t
          (fun _ => Pr γA) (fun _ => Hk) ∗ X γA d Hk) ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the backend's claim ghost, at no claim (a new
    -- cluster's backend: an empty `Meta` bucket; the batch lock's half is `metaTMR`'s row)
    "Hck" ∷ dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    -- (2026-11-01, the user's decision, "bootOk's boot metadata") the boot data's meta keys are the
    -- protocol's initial ones: the consistent index and term stored in `D`'s `Meta` bucket are
    -- `γA.m0` (what `HmetaB`'s reads return and `batchLockInv γA`'s mirror starts at; a restart's
    -- `D` holds the last commit's)
    "%Hm0" ∷ ⌜metaIs D γA.m0 ∧
      -- (keepfix (c), R1f) the raft-term key the protocol's opened one
      metaRaftTermOf D = γA.rk0⌝ ∗
    "%HD" ∷ ⌜mvcc.keyView (backend.vData d.P (D, ⟨∅, W64 0⟩)) ∅⌝ ∗
    -- (premise fixes 5, 2026-11-10) no `#Hsz`: the Key bucket's size bound `mvcc.keySized` is proved
    -- (`mvcc.keySized_at`, from bbolt's `rtxSnap_size`); until then assumed here (D22 J1a)
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    -- (D22, 2026-10-23: the backend over every bucket; a widening of the fresh data directory's
    -- facts, until then the opaque tokens `bkFresh d.γB "lease"`, `"auth"`, `"alarm"`) every rest
    -- bucket of the fresh file empty (absent or empty), the membership's three present
    -- (`bootstrap`'s `cluster.SetBackend` creates them: `MustCreateBackendBuckets`)
    "%HDr" ∷ ⌜(∀ n ∈ mvcc.restBuckets, (D.lookup n).getD ∅ = ∅) ∧
      D.lookup go!"members" = some ∅ ∧ D.lookup go!"members_removed" = some ∅ ∧
      D.lookup go!"cluster" = some ∅⌝ ∗
    -- the fresh data directory's file (the environment assumption of `HD`/`HDr`) holds nothing in
    -- `Meta` (absent, or empty as `bootstrapBackend`'s `CreateMetaBucket` leaves it; a new
    -- cluster's bootstrap stores no meta key: `UnsafeSave` never stores index 0, nothing calls
    -- `SetConfState`): no consistent index stored, so `γA.m0 = (0, 0)` (`m0_of_metaEmpty`), and no
    -- compaction recorded (`noCmpData_of_metaEmpty`, `mvcc.store.restore`'s). (2026-11-01, the
    -- user's decision, "bootOk's boot metadata": until then `"%HnoCmp" ∷ ⌜mvcc.noCmpData D⌝`; until
    -- 2026-10-29 the token `mvcc.bkNoCmp d.γB` beside `Hnew`; until D22 S-g, D19l (v) (A), the
    -- opaque premise `mvcc.backendNoCompaction` of `NewServer.spec`)
    "%HmEmpty" ∷ ⌜(D.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName).getD ∅ = ∅⌝ ∗
    -- (D22 S-j2, 2026-10-20; an environment assumption the user approved, "D22's environment
    -- assumptions approved") the backend file's directory entry is the server's: nothing else
    -- creates, renames or deletes a file at `<DataDir>/member/snap/db`. `applySnapshot`'s
    -- `storage.OpenSnapshotBackend` renames a received image onto it (`os.Rename`'s axiom takes it).
    -- (S5, 2026-11-18) The claim on that name, which names the backend's file (`backend.bPath`, what
    -- `backend.New` gives with the backend; until then the opaque `pathOwn`)
    -- (hNS H3) at the tag `t`: crash mode, code's share in some directory `J`, as `bootOkRK`'s (the keep slot's
    -- `KeepB` holds the name `db`, `srvDbName`; Q4, the claim's split, as B4-R settles it)
    "Hpath" ∷ (match t with
      | none => backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')
      | some _ => ∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) ∗
    -- (2026-11-04, the restart plan's R2b-3d, the user's approval) the backend's file is the
    -- configuration's backend path (`bootstrapBackend`'s `OpenBackend(cfg, ...)`, whose post gives it)
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir') ∗
    -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7394149881) the data and member directories as a
    -- restart's `TouchDirAll`s take them (`srvRestartDirs`), for the graceful image (first start: `bootFs.touchMember.law` and `bootstrapSnapshot` give them)
    -- (hNS H3) at the tag `t`: crash mode, code's half (`srvRestartDirsQ`); (hNS H7, T3, 2026-12-08, coordinator-E #84
    -- 7503642509) code's halves of the data, member and snapshot directories' claims at the keep slot's keys
    -- (`dataHalfK`), which H5 joins with the slot's and splits into `srvRestartDirsQ`, `snapDirOwnQ`, `snapFreeAllQ`
    "HrDirs" ∷ (match t with
      | none => srvRestartDirs cfg.DataDir'
      | some _ => dataHalfKA cfg.DataDir'))
    -- (R-D1, 2026-11-04) no row for the error paths' close: `bootstrappedServer.Close` is
    -- translated and proved (`bootstrappedServer.Close.spec`, one-shot: it takes the backend's whole
    -- open token), and `NewServer`'s proof reassembles what it takes; until then the opaque
    -- `"#Hclose" ∷ □ {{ True }} b.Close() {{ True }}`, false (a second call panics)

end bootokkp

end Skel
end etcd_dist
end EtcdGrove
end Perennial
