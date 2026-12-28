/- Lean-first (no Rocq counterpart).

**`NewServer` at a lent (crash-mode) first start: the vocabulary** (d4-hsc core, 2026-12-10; the hSC lead's map, defects
D1-D5 of #92). What `NewServer.wp_proofLent` (`NewServerLent.lean`, the port of `NewServer.wp_proofGAtA_keeps` to a
first start whose `bootstrap` opens the backend in crash mode and lends the WAL) is stated in:

* `NSLentKit`: the abstract parameters of a lent start (what code lends `bootstrap`, `bootstrap`'s extra posts, raft's
  lend, the stop image's directory row), one record so that the hSC lead instantiates it at `compK`;
* `bootContractL`: `bootstrap`'s contract at a lent first start (`bootstrapContractF`'s shape, `wal.bootRes` replaced by
  the kit's `Pb`, the post `bootOkK … (some i0) (hw := some h)` with the kit's `Qb i0 h`; the thread token passed
  through, as `bootFirstS`'s);
* D5, the post's rows at the backend's mode tag `t` (`none` is today's row, by `rfl` or by the plain intro): the stop
  channels `srvStopChansM`, the snapshot path's resources `srvSnapResM` (the path claim at the tag: whole at `none`,
  code's share `bPathQ … srvRowShare` in crash mode, `bootOkK`'s `Hpath`), `srvSnapBootM`; the built part
  `srvBuiltGL` (`srvBuiltGK`'s rows with the loop's token but for its WAL view, `rnLoopTokPreK`, and the snapshot rows
  at the tag); the stop's keep `srvStop.keepL` at a directory row `RD` (`srvStop.keep` at `srvRestartDirs`);
* `boot_storageM.law`: `BootStore.boot_storage` at the tag `t` (another helper proves it; a named hypothesis until then);
* `bootstrappedServer.Close.specTag`: the error paths' close at the tag (`bootstrappedBackend.Close.spec` is already at
  any tag; `bootstrappedServer.Close.spec` is the plain instance).

**Why copies, not in place (yet).** D5 asks these rows generalized in place, the existing names their plain
instances. Here they are new definitions whose plain instances are the existing ones (`srvStopChansM_none`,
(D67 lead 25: `srvStopChansM_none` an entailment, plain ⊢ mode tag `none`, since the mode's stop channels are at an
installed `Pr`; the `rfl`s `srvSnapResM_none`, `srvSnapBootM_none` and `srvBuiltGL_none`, unused, removed);
`srvStop.keepL_plain`: an entailment, since the plain
rows hold strictly more), so that nothing outside these two files rebuilds while the port is checked. The swap
(`srvSnapRes := srvSnapResM none`, ...) is mechanical once the consumers at the crash tag (the snapshot path, the stop)
are written.

**The loop's WAL view (found by the port; D6 for the lead).** At a lent first start, raft's lend (`rnFreshLendK`) puts
the loop's WAL view (`rnWalViewKF … rnViewK0 true`) into the lender's `Qa`: the keep slot parks it until the first image
is committed (`rnLoopTokPreK`'s docstring). `srvBuiltG`'s `Hloop` (`rnLoopTok γn []`) holds that view, so
`specCaseComp`'s `MemberDir.srvBuiltS` cannot be given at a lent start; `srvBuiltGL` holds `rnLoopTokPreK` instead
(`rnLoopTok_of_preK` rebuilds `Hloop` from it and the view).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStoreM
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedServer__Close
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaRT0
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapAuthRecover
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalReopenLaw
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__createMergedSnapshotMessage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__sendMergedSnap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootClusterRowsR
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries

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
variable [MemStorReg GF]

/-- **What a lent first start's `NewServer` is generic in** (see the file header). Each field is what the real
custody (`compK`'s `.fresh` arm, `bootFirstS`) gives:
- `Pb`: what code lends `bootstrap` beyond the rows every first start's contract takes (at `compK`: the WAL area's
  leftovers, code's WAL witness, the stores' invariants and laws, the data store's code side, the network's bound;
  `bootFirstS`'s pre less `bootContractL`'s shared rows);
- `Qb i0 h`: `bootstrap`'s success post beside `bootOkK … (some i0) (hw := some h)` (at `bootFirstS`: `walCreatedF`, the
  data store's `S.Qk`, `S.Fr`); `Eb`: its error post;
- `x`: the arm raft's vacancy is armed at (`compK` `.fresh`'s `∃ x, nodeVacantA …`);
- `Qr h`, `Qa h`: raft's lend at the created WAL `h` (`RNLend`'s `Qr`, `Qa`: what the lender takes back after
  `StartNode`'s read and at the durability's allocation);
- `Qk i0 h`: what `Qb i0 h` leaves once the lend is made (`NewServer.wp_proofLent`'s `Hlend`);
- `RD`: the stop image's directory row (`srvStop.keepL`), what the snapshot directory's law leaves of code's halves
  `dataHalfK` (the plain start's `srvRestartDirs`);
- `Qs i0 h`: what the snapshot directory's law leaves of `Qk i0 h` (the law takes the snapshot map `ghostMapAuth γd`
  from `Qk`: at the comp custody `bootstrap` hands it over at its pin step, `compX_takeSnapMap`), in the post. -/
structure NSLentKit (GF : BundledGFunctors) where
  Pb : IProp GF
  Qb : Fs.Ino → WalH GF → IProp GF
  Eb : IProp GF
  x : CrashNames
  Qr : WalH GF → IProp GF
  Qa : WalH GF → WalNamesK GF → IProp GF
  Qk : Fs.Ino → WalH GF → IProp GF
  RD : IProp GF
  Qs : Fs.Ino → WalH GF → IProp GF


/-- **`bootstrap`'s contract at a lent first start** (persistent): `bootstrapContractF` with `wal.bootRes cfg` replaced
by the kit's `Pb`, the thread token lent and given back (as `bootFirstS`'s), and the success post at the backend's
crash-mode tag `some i0` with the created WAL `h` lent (`bootOkK`'s crash rows) beside the kit's `Qb i0 h`; on an
error, the kit's `Eb`. The link and row `Lk`, `Ir` are the caller's, as `bootstrapContractF`'s and
`bootstrapContractK`'s: `NewServer` passes the server's link `srvLink γ ρ.lw` (its consensus invariant names it).
At `compK`: `bootFirstS` (its pre's rows that are not here are `Pb`), once it quantifies `Lk`/`Ir` (it is stated at the
trivial ones; the lead's to settle). -/
def bootContractL (K : NSLentKit GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : IProp GF :=
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
      ({{ R ∗ K.Pb ∗ threadTok ∗ ⌜bootCfgOk cfg ∧ Fr cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧
          storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        R ∗ threadTok ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ K.Eb) ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (i0 : Fs.Ino) (h : WalH GF),
            bootOkK cfg γ id ctxs N dir b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗ K.Qb i0 h) }}))

instance bootContractL_persistent (K : NSLentKit GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop) :
    Persistent (bootContractL (GF := GF) K R cfg U γ id ctxs N dir Fr) := by
  unfold bootContractL; infer_instance

end defs

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (D5) **`srvStopChans` at the backend's mode tag `t`**: the stop channels `isStopChansM … t` (a crash-mode backend's
`Close` leaves the file in the open's commit invariant, `bClosedM … (some i0)`). `srvStopChans` is `t = none`
(`srvStopChansM_none`). -/
def srvStopChansM (t : Option Fs.Ino) (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 held family") the held lock's family (default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  -- (D11 (b) layer 2) the backend at its hooks' held resources (`newPostKM`'s), for the stop commit's request;
  -- (I-L, D67 lead 25) at the installed protocol `Pr` and the hook's certificate `Hk`, with the freeze certificate
  -- that serves the stop commit's request (`commitReq_freezeAt`)
  iprop(∃ (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF),
    backend.isBackendS d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
      (batchLockInv γA (TMh γA γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) iprop(True) d.be Pr Hk ∗
    srvFreezeCert γA d.P Pr Hk ∗
    backend.isStopChansM d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) d.be t Pr ∗
    -- (ledger "Amendment D1 held family, layer 2"; codex-1 #92 7714455571) the window's conversion to the held lock
    srvHeldConv γA (batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
      (batchLockInv γA (TMh γA γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))))

instance srvStopChansM_persistent (t : Option Fs.Ino) (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyNames → TMFam GF) :
    Persistent (srvStopChansM (GF := GF) t cl γA d TMs TMh) := by
  unfold srvStopChansM; infer_instance

/-- I-L. `srvStopChansM` from the backend at a protocol `Pr` with the trivial hook certificate (`Hk := True`). -/
theorem srvStopChansM_triv (t : Option Fs.Ino) (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    backend.isBackendS d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P))
      (batchLockInv γA (metaTMR cl γA.ph d.γB d.P)) iprop(True) d.be Pr ∗
    backend.isStopChansM d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P)) d.be t Pr ⊢
      srvStopChansM (GF := GF) t cl γA d := by
  iintro ⟨#HB, #HSC⟩
  iunfold srvStopChansM
  iexists Pr, (fun _ => iprop(True))
  iframe HB HSC
  isplitr
  · iapply srvFreezeCert_triv
  iapply srvHeldConv_refl

theorem srvStopChansM_none (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal) :
    srvStopChans (GF := GF) cl γA d ⊢ srvStopChansM none cl γA d := by
  iintro #H
  iunfold srvStopChans at H
  iapply srvStopChansM_triv
  iexact H

/-- (D5) **The backend file's path claim at the mode tag `t`** (`bootOkK`'s `Hpath`): whole at `none`; in crash mode
code's share `srvRowShare` in some directory, the keep slot holding the name `db`. -/
def srvBkPathM (t : Option Fs.Ino) (db : backend.VDB) (p : GoString) : IProp GF :=
  match t with
  | none => backend.bPath db p
  | some _ => iprop(∃ J : Fs.Ino, backend.bPathQ db p srvRowShare J)

/-- (D5) **`srvSnapRes` at the mode tag `t`**: the stop channels and the path claim at the tag. `srvSnapRes` is
`t = none` (but for the stop channels' installed `Pr`, D67 lead 25). -/
def srvSnapResM (t : Option Fs.Ino) (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop(∃ (d : mvcc.KBReal) (al : Loc) (dd : GoString),
    ⌜E.BkTie = srvBkTie d⌝ ∗
    srvStopChansM t cl γA d TMs TMh ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
    srvAlarmStoreAddr s ↦□ al ∗
    srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ srvBkPathM t d.γB.db (config.backendPathOf dd) ∗
    srvDfOff E.γbe ∗ backend.bFile d.γB (config.backendPathOf dd))

/-- (D5) **`srvSnapBoot` at the mode tag `t`**. -/
def srvSnapBootM (t : Option Fs.Ino) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) :
    IProp GF :=
  iprop(∃ γm : GName, srvSnapRO s ci E γr γm ∗ monoNatAuthOwn γm 1 0 ∗ srvSnapResM t s E γA γr.raft.raft.cl)

/-- (D5, D6) **The keep-mode built part at a lent first start** (`srvBuiltGK`'s rows, copied from `srvBuiltG` at
`LW := rnWalTokLK`): the loop's token but for its WAL view (`Hloop` is `rnLoopTokPreK γn`: the view is the lender's,
`rnFreshLendK`) and the snapshot path's rows at the backend's mode tag `t` (`Hsnapb` is `srvSnapBootM t`). At `t = none`
and with the view it gives `srvBuiltGK` (but for the stop channels' installed `Pr`, D67 lead 25). -/
def srvBuiltGL (t : Option Fs.Ino) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (Own : w64 → IProp GF := fun _ => iprop(True))
    (Cb : Nat → IProp GF := fun _ => iprop(True)) (Hn : IProp GF := iprop(True)) : IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuiltNA s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v) ∗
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
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    "Hloop" ∷ rnLoopTokPreK γn ∗ "Hsend" ∷ Er.S ∗ "Happly" ∷ rnApplyTok γn [] ∗ "Hrdone" ∷ rnWorkerStartTok Er γn (srvRAddr s) ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
    "Hw" ∷ (∃ w : GoInterface, srvWAddr s ↦ w) ∗
    "Haw" ∷ (∃ aw : GoInterface, srvApplyWaitAddr s ↦ aw) ∗
    -- (auth-schema-fix S1 option A) the right to fire the token provider's readiness
    "Htpp" ∷ srvTpPend s E.authMode ∗
    "Hdone" ∷ (∃ c : Loc, srvDoneAddr s ↦ c) ∗
    "Hstop" ∷ (∃ c : Loc, srvStopAddr s ↦ c) ∗
    "Hstopping" ∷ srvStoppingBuilt s ∗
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
    "Happ" ∷ applyBuiltNAM s γ ci b E γr ai₀ c₀ x₀ ρ.lw ∗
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
    "Hsnapb" ∷ srvSnapBootM t s ci E γr γ)

/-- (D5) **The stop's keep at the image's directory row `RD`** (`srvStop.keep_intro`'s premise with `RD` for
`srvRestartDirs cfg.DataDir'`): at a lent first start code holds only its halves of the data directory's claims
(`bootOkK`'s crash-mode `HrDirs`, `dataHalfK`), what the snapshot directory's law leaves of them. At the plain row it
gives `srvStop.keep` (`srvStop.keepL_plain`). -/
def srvStop.keepL (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (RD : IProp GF) : IProp GF :=
  iprop(rnStopClaim γrn ∗ srvTrKeyOf γrn.node γrn.id s γk ∗
      srvReqRdStock E.γ E.γlv ∗
      (∃ lp : Loc, srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorStopTok lp) ∗
      srvCleanupOn s E ∗
      mvcc.api.mvccReaders E.γ srvKeepRdN ∗
      srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ cfg.AutoCompactionRetention' ∗
      (∃ cp : GoInterface, srvCompactorAddr s ↦□ cp) ∗
      (letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗
      srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ cfg.DedicatedWALDir' ∗
      (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
        ⌜γrn.wal.h.dir = cfg.DedicatedWALDir'⌝) ∗
      (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗
      RD)

/-- (#102 item 6, C0, 2026-12-22) **One store reader token out of the lent start's keep, and the keep back from it** (`srvStop.keep_borrow`'s). -/
theorem srvStop.keepL_borrow (hRdS : mvcc.api.mvccReaders_split.law (GF := GF)) (s : Loc)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName)
    (RD : IProp GF) :
    srvStop.keepL (GF := GF) s cfg E γrn γk RD ⊢ mvcc.api.mvccReaders E.γ 1 ∗
      (mvcc.api.mvccReaders E.γ 1 -∗ srvStop.keepL s cfg E γrn γk RD) := by
  obtain ⟨m, hm⟩ := srvKeepRdN_two
  unfold srvStop.keepL
  iintro ⟨Hc, Hk, Hg, Hl, Ha, H, Hrest⟩
  rw [hm]
  icases (hRdS E.γ (m + 1) 1).1 $$ H with ⟨H, H1⟩
  iframe H1
  iintro H1
  iframe Hc Hk Hg Hl Ha
  isplitl [H H1]
  · iapply (hRdS E.γ (m + 1) 1).2
    iframe H H1
  iexact Hrest

theorem srvStop.keepL_plain (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keepL (GF := GF) s cfg E γrn γk
      iprop(srvRestartDirs cfg.DataDir' ∗ srvSnapSlot γrn.node γrn.id (config.snapDirOf cfg.DataDir')) ⊢
      srvStop.keep s cfg E γrn γk := by
  unfold srvStop.keepL
  exact srvStop.keep_intro s cfg E γrn γk

end rows

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (D5; another helper proves it) **`BootStore.boot_storage` at the backend's mode tag `t`**: the same statement with
the constructor's post `newPostKM … t` in place of `newPostK` and the stop channels `isStopChansM … t` in place of
`isStopChans` (the tag `none` is `boot_storage`). A named hypothesis of `NewServer.wp_proofLent` until the theorem
`boot_storageM` (from `hfresh`, `hopen`, `hrest`, as `boot_storage`) lands, then passed by the `Link`. (D11 (b) layer 2,
ledger 2026-12-11) The backend in the post at its hooks' held resources (`isBackendS … Pk True`, `newPostKM`'s); discharged
by `boot_storageM_law_holds`. -/
abbrev boot_storageM.law : Prop :=
  ∀ (N : Nat) (bk : mvcc.KBReal) (Pk : backend.BNames → IProp GF) (D : backend.Data)
    (E₁ : apply.AEnv GF) (γbe : GName) (t : Option Fs.Ino)
    -- (I-B, I-L; D67 lead 14, G1, ledger 2026-12-13) the batch lock's installed `Pr` and the hook's certificate `Hk`,
    -- carried from the constructor's post to the backend the server uses
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF) (Hk : backend.BNames → backend.Data → IProp GF),
  threadBound GF ≤ backend.rdPoolN → receiptBound GF ≤ N + 1 →
  mvcc.bridgeParams bk.P → mvcc.leaseParams bk.P → bk.cm = true →
  (∀ k, backend.dget D mvcc.keyName k = none) → mvcc.noCmpData D →
  (backend.newPostKM bk.γB bk.P (fun _ => mvcc.api.mvccW bk.gx) Pk (bootLeft N) bk.be D t Pr Hk ∗
      mvcc.api.mvccWReg bk.gx ∗ mvcc.rbUpdAll (Pr bk.γB) ∗ □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized γ' bk.P b') ∗
      dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey bk) ⊢ |={⊤}=>
    ∃ γp : WTNames,
      □ (∀ E : apply.AEnv GF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) ∗ srvWTAt γp.cnt (W64 0) ∗
      srvWTReg γp ∗ srvWTStockInv γp.cnt bk ∗
      mvcc.api.mvccStorageFor (mvcc.api.etcdStorage bk) (Pk bk.γB) mvcc.api.mvccStart.log
        mvcc.api.mvccStart.crev false ∗
      backend.isBackendS bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pk bk.γB) iprop(True) bk.be (Pr bk.γB)
        (Hk bk.γB) ∗
      backend.isStopChansM bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) bk.be t (Pr bk.γB) ∗
      backend.plHook bk.γB func.nil ∗ backend.rbOwn bk.γB (backend.rbData bk.P D) ∗
      backend.bkRPool bk.γB bk.P bk.be ∗ backend.bOpen bk.γB backend.rdOpen ∗
      (backend.rdAuth bk.γB bk.P bk.be ∗ backend.rbClaimToks bk.γB bk.P (fun _ => True)) ∗
      backend.bOpen bk.γB (1 : Qp).half ∗ apply.bkRT bk ∗ ownToks bk.γB.wb 5 ∗ apply.bkRT bk ∗
      -- (claim tie step 4, G1(a) part 2) the client's half of the open-value keys' flag, with the open's record
      backend.okCl bk.γB bk.P D)


/-- (D11 (b) layer 2, ledger 2026-12-11) **`boot_storageM.law` holds** (`BootStoreM.boot_storageM`, over mvcc's three open
laws, each proved: `mvccApi_mvccImage_fresh_law_holds`, `mvccApi_etcdStorage_openM_law_holds`,
`mvccApi_backendRestM_open_law_holds`): no open hypothesis of `NewServer.wp_proofLent`. It formalizes the developer's
invariant that the boot's backend is the one `backend.New` made, whose pre-commit hook returns the lock's resource whole. -/
theorem boot_storageM_law_holds
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hopen : mvcc.api.etcdStorage_openM.law (GF := GF))
    (hrest : mvcc.api.backendRestM_open.law (GF := GF)) :
    boot_storageM.law (GF := GF) := by
  intro N bk Pk D E₁ γbe t Pr Hk hT hrb hbp hlp hcm hk hnc
  exact boot_storageM hfresh hopen hrest hT N hrb bk Pk D E₁ γbe hbp hlp hcm hk hnc t Pr Hk

end laws

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (D5) **`(*bootstrappedServer).Close()` at the backend's mode tag `t`**: `bootstrappedServer.Close.spec` with the
stop channels `isStopChansM … t` (a lent first start's error paths close a crash-mode backend). Its proof is
`bootstrappedServer.Close.wp_proof`'s over `bootstrappedStorage.Close` at the tag, whose callee
`bootstrappedBackend.Close.spec` is already at any tag (hNS H7, N4); `bootstrappedServer.Close.spec` is `t = none`. -/
abbrev bootstrappedServer.Close.specTag : Prop :=
  ∀ (b : Loc) (bs : bootstrappedServer) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (be : Loc) (t : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      b ↦□ bs ∗ bs.storage' ↦□ sto ∗ sto.backend' ↦□ bk ∗
      ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
      backend.isBackend γ P W Pk be Pr ∗ backend.isStopChansM γ P W Pk be t Pr ∗ backend.bOpen γ 1 }}
    (App (Val (b @!! go.GoType.PointerType bootstrappedServer.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
