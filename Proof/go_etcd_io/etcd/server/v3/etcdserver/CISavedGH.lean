/- Lean-first (no Rocq counterpart).
I-L, I-B, I-F. **Guarded + distinct-`Pkh` saved-CI restart backend definitions and `metaRT0Q_realG`**
(companion to `CISaved.lean`, leaving `CISaved.lean` and all existing callers untouched):
* `newPostKMInH` + `newPostKMGInH_release`: unguarded distinct-`Pkh` backend postcondition and release lemma.
* `bootBackendRowsRXQSG`, `bootBackendRowsRAtXQSG`, `bootBackendRowsRAtXQSG_release`: guarded twins of
  `bootBackendRowsRXQS` / `bootBackendRowsRAtXQS` carrying `monoNatLbOwn gBoot 0`, `storage.isBackendHooksG R`,
  and guarded `isBackendG G` meta-snap law.
* `bootBackendNewInMSelTMGH`: guarded + distinct-`Pkh` twin of `bootBackendNewInMSelTM`.
* `bootOpenLawRPTMGH` / `bootOpenLawRFPTMGH`: linear open laws taking `(R, G, TM, TMh, ExOut)` so callers
  can allocate `restartOpenGateInv` once `γB` is known inside `openPreRGH` and return it via `ExOut`.
* `bootstrapBackend.metaRT0Q.lawG` & `bootstrapBackend.metaRT0Q_realG`: guarded twin of `metaRT0Q_real`.

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedStorageSpecs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section guardedCISaved
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Unguarded distinct-`Pkh` twin of `backend.newPostKMIn` (preserving `isBackendS ... Pk Pkh` after
releasing `G` via `isBackendSG_release` + `isStopChansMG_release`). -/
def newPostKMInH (γ : BNames) (P : BParams) (W Pk Pkh K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) ∗
    isStopChansM γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗
    rbOwnIn γ (fun _ => True) (rbData P D) ∗ backendReaderTokens rdSlotsN γ P b ∗
    dlInit γ ∗ fkCl γ P D ∗ srSlot γ b ∗ rbClaimToks γ P (fun _ => True) ∗
    okCl γ P D)

/-- Release `newPostKMGInH G` into `newPostKMInH` under `□ (∀ S, G γ S)`. -/
theorem newPostKMGInH_release (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams)
    (W Pk Pkh K : BNames → IProp GF) (b : Loc) (D : Data) (t : Option Fs.Ino)
    (Pr Hk : BNames → Data → IProp GF) :
    newPostKMGInH (GF := GF) G γ P W Pk Pkh K b D t Pr Hk -∗ □ (∀ S, G γ S) -∗
      newPostKMInH γ P W Pk Pkh K b D t Pr Hk := by
  unfold newPostKMInH newPostKMGInH
  iintro ⟨#Hb, #Hsc, Hpost⟩ #Hall
  iframe Hpost
  isplitr
  · iapply isBackendSG_release (G γ) γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) $$ Hb Hall
  · iapply isStopChansMG_release (G γ) γ P (W γ) (Pk γ) b t (Pr γ) $$ Hsc Hall

/-- Guarded pre-`SetRaftTerm` selected restart backend rows carrying `monoNatLbOwn gBoot 0`,
`storage.isBackendHooksG R`, and guarded `isBackendG G` meta-snap law. -/
def bootBackendRowsRXQSG (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (bk : bootstrappedBackend) (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (ciSaved gBoot cl γA) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hseal" ∷ bootSeal gBoot γA.m0.1 ∗
    "#Hseal0" ∷ monoNatLbOwn gBoot 0 ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooksG R bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThreadQ γA q ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "#HbootM" ∷ bootMetaAt γA d.γB d.P d.be bk.be' ∗
    "#HbootRT0" ∷ bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (G : backend.Data → IProp GF) (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackendG G γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ Hp ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

/-- Guarded post-`SetRaftTerm` selected restart backend rows carrying `monoNatLbOwn gBoot 0` and
`storage.isBackendHooksG R`. -/
def bootBackendRowsRAtXQSG (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (bk : bootstrappedBackend) (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (ciSaved gBoot cl γA) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hseal" ∷ bootSeal gBoot γA.m0.1 ∗
    "#Hseal0" ∷ monoNatLbOwn gBoot 0 ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooksG R bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThreadQ γA q ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci t ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "#HbootM" ∷ bootMetaAt γA d.γB d.P d.be bk.be' ∗
    "#HbootRT0" ∷ bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (G : backend.Data → IProp GF) (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackendG G γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ Hp ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

/-- Release `bootBackendRowsRAtXQSG R` into `bootBackendRowsRAtXQS ∗ monoNatLbOwn gBoot 0` under `□ R`. -/
theorem bootBackendRowsRAtXQSG_release (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (bk : bootstrappedBackend) (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF)
    (Lk : TLink GF) (rd : Bool) :
    bootBackendRowsRAtXQSG (GF := GF) R cfg bk gBoot TM γA q cil d cl t Hp Lk rd -∗ □ R -∗
      bootBackendRowsRAtXQS cfg bk gBoot TM γA q cil d cl t Hp Lk rd ∗ monoNatLbOwn gBoot 0 := by
  iintro H #HR
  iunfold bootBackendRowsRAtXQSG at H
  iNamed H
  iframe Hseal0
  iunfold bootBackendRowsRAtXQS
  iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hseal Hcons HbootM HbootRT0 HhkAt Hbfile
  isplitr; · ipureintro; exact Hci
  isplitr
  · icases Hbh with ⟨%lgh, #Hbh0⟩
    iexists lgh
    iapply storage.isBackendHooksG_release R bk.beHooks' _ lgh $$ Hbh0 HR
  isplitr; · ipureintro; exact HγB
  isplitr
  · iintro !> %π %γB %P %D %h Hk Hf
    icases HmetaSnap $$ %π %γB %P %D %h Hk Hf with ⟨Hk, Hf, Hw⟩
    iframe Hk Hf
    iintro %Ir' %Q' %W %b #Hb Hsl
    iapply Hw $$ %(fun _ => iprop(True)) %Ir' %Q' %W %b [] Hsl
    iapply isBackendG_of_true $$ Hb
  ipureintro; exact Hbe

/-- Guarded + distinct-`Pkh` twin of `bootBackendNewInMSelTM`. -/
def bootBackendNewInMSelTMGH [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (G : backend.BNames → backend.Data → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (t : Option Fs.Ino := none)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKMGInH G d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB)))
      (fun γB => batchLockInv γA (TMh γA.ph γB d.P (Ir γB) (Q γB)))
      (bootLeft N) d.be D t (fun _ => Pr) (fun _ => Hk) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- Linear guarded + distinct-`Pkh` open law for the initial restart open (`OpenBackend.specInGH`):
consumes `ExIn` once inside `openPreRGH`'s fupd (once `γB` is known) to allocate `restartOpenGateInv`
and returns `ExOut γA π0 gx γB` through `K γB`. -/
def bootOpenLawRPTMGH
    (R : IProp GF) (cl : Cluster)
    (CP : GName → ApplyNames → w64 → w64 → w64 → IProp GF)
    (G : ApplyNames → ApplyPhys → backend.BNames → backend.Data → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyNames → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : backend.BParams) (md : ApplyNames → ApplyPhys → backend.BModeF HasLC.hasLC GF) (D : backend.Data)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop)
    (ExOut : ApplyNames → ApplyPhys → GName → backend.BNames → IProp GF) : IProp GF :=
  iprop(∀ (gBoot : GName) (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooksG R bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (CP gBoot γA) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) ={⊤}=∗
    ∃ Hk : backend.BNames → backend.Data → IProp GF, ⌜HkOk Hk⌝ ∗
      backend.hooksOkGH (G γA π0) P (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TMh (γA.withPh (futPhys π0 γB)) (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      (∀ (i0 : Fs.Ino) (γB : backend.BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        backend.kbIcMRH P (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TMh (γA.withPh (futPhys π0 γB)) (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          ((md γA π0).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB) ∗
        G γA π0 γB D ∗ ExOut γA π0 gx γB) ∗
      □ (∀ γB : backend.BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (backend.rbData P D)))

/-- Linear guarded + distinct-`Pkh` open law for the snapshot recovery open (`RecoverSnapshotBackend.specPrInGH`). -/
def bootOpenLawRFPTMGH
    (R : IProp GF) (cl : Cluster)
    (CP : GName → ApplyNames → w64 → w64 → w64 → IProp GF)
    (G : ApplyNames → ApplyPhys → backend.BNames → backend.Data → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyNames → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : backend.BParams) (bm : ApplyNames → ApplyPhys → Fs.Ino → backend.BModeF HasLC.hasLC GF)
    (D : backend.Data) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop)
    (ExOut : ApplyNames → ApplyPhys → GName → backend.BNames → IProp GF) : IProp GF :=
  iprop(∀ (gBoot : GName) (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooksG R bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (CP gBoot γA) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) ={⊤}=∗
    ∃ Hk : backend.BNames → backend.Data → IProp GF, ⌜HkOk Hk⌝ ∗
      backend.hooksOkGH (G γA π0) P (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TMh (γA.withPh (futPhys π0 γB)) (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      (∀ (is i0 : Fs.Ino) (γB : backend.BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        backend.kbIcMRH P (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TMh (γA.withPh (futPhys π0 γB)) (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          ((bm γA π0 is).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB) ∗
        G γA π0 γB D ∗ ExOut γA π0 gx γB) ∗
      □ (∀ γB : backend.BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (backend.rbData P D)))

/-! ### Guarded `metaRT0Q_realG` (twin of `ApplyThreadQ.metaRT0Q_real` over `isBackendG G`) -/

private theorem rtUR_heldG_ci (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView)
    (qo : Qp) (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString)
    (dk de : DFrac) (limit : w64)
    (he : endKey = slice.nil ↔ eb = []) (hl : sint.Z (rangeLimit eb limit) ≤ 1 ∨ bi.safe = true) (hbi : P.has bi)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG G γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeldN γ P b rtx nm rv ∗ bOpen γ qo ∗
        isBucket bk bi ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
      (App (App (App (App (Val (rt @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty @!! go!"UnsafeRange"))
        (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
    {{ (keys vals : GoSlice), RET (PairV #keys #vals); rtHeldN γ P b rtx nm rv ∗ bOpen γ qo ∗
        key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗ kvsOutRd nm rtx keys vals (rtRange rv bi kb eb limit) }} := by
  have h := hUR G γ P W Pk Pr b rt rtx (nm := nm) rv sync.rfrac.half bk bi key endKey kb eb dk de limit he hl hbi
  rw [← rtHeldN_eq] at h
  iintro %Φ ⟨#Hpkg, #Hb, #Hrt, Hh, Ho, #Hbk, Hk, He⟩ HΦ
  iapply h $$ %Φ [Hh Hk He]
  · iframe Hh Hk He; iframe #
  inext
  iintro %keys %vals ⟨Hh, Hk, He, Hout⟩
  iapply HΦ
  iframe Hh Ho Hk He Hout

private theorem rt_metaViewG_ci (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γ : ApplyNames) (γB : BNames) (P : BParams) (hci : ciKeys P) (hhkc : γ.ph.hkc = γB.hkc)
    (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (kn : GoString) (sel : MetaCI → w64) (hks : keySel kn sel) (E : CoPset) (Acc : MetaCI → IProp GF)
    (Fr : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG G γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩ kn sel E
        (bootView γ) Acc iprop(mvcc.rtTok γB P b rtx nm rv qo ∗ Fr) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeSpec
  iintro %bk %key %Φ #HM #Hkey ⟨Ht, HFr⟩ HAU
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (rtUR_heldG_ci hUR G γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil kn []
      DFrac.discard DFrac.discard (W64 0) (by simp) (Or.inl (by simp [rangeLimit])) hci.1 Pr)
      $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  icases rtHeldN_fkRd γB P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %HhR := fkRd_hkRdV γB P rv $$ Hfk
  unfold readAU
  imod HAU with ⟨%m, Hv, Hcl⟩
  icases bootView_agree γ γB P hhkc m (rtHeldN γB P b rtx nm rv) rv.1 (fun d => rtHeldN_hkc γB P b rtx rv d)
    $$ [$Hh $Hv] with ⟨Hh, Hv, %Hm⟩
  have hv := vOf_meta_sel hci hks HhR Hm
  imod Hcl $$ Hv with HΨ
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI kn (W64 0) hci.1 HrW, hv]
  unfold encMeta
  by_cases h0 : sel m = W64 0
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hvs⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh Ho HFr]
    · unfold metaValsA; rw [ite_eq_left rfl]; iexact Hvs
    · iunfold mvcc.rtTok; iframe
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs kn (u64Be (sel m)) $$ Hout with ⟨%ksl, %vsl, -, -, #Hvs, #Hrv1⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh Ho HFr]
    · unfold metaValsA
      rw [ite_eq_right (fun h => absurd h h0)]
      iexists vsl
      iframe Hvs
      imodintro; imodintro
      iintro ⟨HA, Ht, HFr⟩
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read γB P b rtx rv qo vsl (u64Be (sel m)) $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hback⟩
      iexists dq; iframe Hs
      iintro Hs
      icases Hback $$ Hs with ⟨Hh, Ho⟩
      iframe HA HFr; iunfold mvcc.rtTok; iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

private theorem rt_svRangePG_ci (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γB : BNames) (P : BParams) (hci : ciKeys P) (W Pk : IProp GF)
    (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG G γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      svRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (mvcc.rtTok γB P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold svRangeSpec
  iintro %bk %key %Φ #HM #Hkey Ht HΦ
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (rtUR_heldG_ci hUR G γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil
      go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes [] DFrac.discard DFrac.discard (W64 1) (by simp)
      (Or.inl (by simp [rangeLimit])) hci.1 Pr) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes (W64 1) hci.1 HrW]
  cases hvo : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes with
  | none =>
    dsimp only; iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro; iapply HΦ $$ %ks %vs
    isplitr [Hh Ho]
    · unfold svValsA; iexists []; iframe Hv; ileft; ipureintro; rfl
    · iunfold mvcc.rtTok; iframe
  | some v =>
    dsimp only; iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes v $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro; iapply HΦ $$ %ks %vs
    isplitr [Hh Ho]
    · unfold svValsA; iexists [vsl]; iframe Hv; iright; iexists vsl, []
      isplitr; · ipureintro; rfl
      iintro !> Ht; iunfold mvcc.rtTok at Ht; icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read γB P b rtx rv qo vsl v $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
      iexists dq, v; iframe Hs; iintro Hs
      icases Hcl $$ Hs with ⟨Hh, Ho⟩; iunfold mvcc.rtTok; iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

private theorem rt_metaRangeRG (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γB : BNames) (P : BParams) (hci : ciKeys P) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (D : backend.Data) (Frame : IProp GF)
    (hv : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes =
      dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG G γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeSpecR
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (fun x => iprop(⌜x = metaRaftTermOf D⌝))
        iprop(mvcc.rtTok γB P b rtx nm rv qo ∗ Frame) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeSpecR
  iintro %bk %key %Φ #HM #Hkey ⟨Ht, HFr⟩ HΦ
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (rtUR_heldG_ci hUR G γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil
      go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes [] DFrac.discard DFrac.discard (W64 0) (by simp)
      (Or.inl (by simp [rangeLimit])) hci.1 Pr)
      $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes (W64 0) hci.1 HrW]
  cases hvo : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes with
  | none =>
    dsimp only; iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    have hmr : metaRaftTermOf D = none := by unfold metaRaftTermOf; rw [← hv, hvo]
    iapply HΦ $$ %none %ks %vs
    · ipureintro; exact hmr.symm
    isplitr [Hh Ho HFr]
    · unfold metaValsR; ileft; iexact Hv
    · iunfold mvcc.rtTok; iframe Hh Ho HFr
  | some v =>
    dsimp only; iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes v $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    by_cases h16 : v.length = 16
    · have hlen1 : (v.take 8).length = 8 := by simp [List.length_take, h16]
      have hlen2 : (v.drop 8).length = 8 := by simp [List.length_drop, h16]
      have hinv : ∀ bs : List w8, bs.length = 8 → u64Be (beToU64 bs) = bs := fun bs hbs => by
        unfold u64Be beToU64
        rw [leToU64_le _ (by simp [hbs]), List.reverse_reverse]
      have hv_eq : u64Be (beToU64 (v.take 8)) ++ u64Be (beToU64 (v.drop 8)) = v := by
        rw [hinv (v.take 8) hlen1, hinv (v.drop 8) hlen2, List.take_append_drop]
      have hmr : metaRaftTermOf D = some (beToU64 (v.take 8), beToU64 (v.drop 8)) := by
        simp only [metaRaftTermOf, ← hv, hvo, h16, ↓reduceIte]
      iapply HΦ $$ %(some (beToU64 (v.take 8), beToU64 (v.drop 8))) %ks %vs
      · ipureintro; exact hmr.symm
      isplitr [Hh Ho HFr]
      · unfold metaValsR; iexists vsl; iframe Hv
        iintro !> ⟨Ht, HFr⟩; iunfold mvcc.rtTok at Ht; icases Ht with ⟨Hh, Ho⟩
        icases rtHeldN_read γB P b rtx rv qo vsl v $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
        iexists dq; rw [hv_eq]; iframe Hs
        iintro Hs; icases Hcl $$ Hs with ⟨Hh, Ho⟩; iunfold mvcc.rtTok; iframe Hh Ho HFr
      · iunfold mvcc.rtTok; iframe Hh Ho HFr
    · have hmr : metaRaftTermOf D = none := by simp only [metaRaftTermOf, ← hv, hvo, h16, ↓reduceIte]
      iapply HΦ $$ %none %ks %vs
      · ipureintro; exact hmr.symm
      isplitr [Hh Ho HFr]
      · unfold metaValsR; iright; iexists vsl; iframe Hv
        iintro !> ⟨Ht, HFr⟩; iunfold mvcc.rtTok at Ht; icases Ht with ⟨Hh, Ho⟩
        icases rtHeldN_read γB P b rtx rv qo vsl v $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
        iexists dq, v; isplitr; · ipureintro; exact h16
        iframe Hs; iintro Hs; icases Hcl $$ Hs with ⟨Hh, Ho⟩; iunfold mvcc.rtTok; iframe Hh Ho HFr
      · iunfold mvcc.rtTok; iframe Hh Ho HFr

/-- Guarded twin of `bootstrapBackend.metaRT0Q.law` accepting `backend.isBackendG G`. -/
abbrev bootstrapBackend.metaRT0Q.lawG : Prop :=
  ∀ (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF),
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (G : Data → IProp GF) (γB : backend.BNames) (P : backend.BParams),
        ⌜ciKeys P ∧ γA.ph.hkc = γB.hkc ∧ γA.ph.rs = γA.ci.rs⌝ -∗
        ∀ (W Pk : IProp GF) (b : Loc) (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackendG G γB P W Pk b Pr -∗
          bootMetaAtRT0Q γA γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

/-- Guarded twin of `bootstrapBackend.metaRT0Q_real` proved from the 7 guarded backend specs. -/
theorem bootstrapBackend.metaRT0Q_realG
    (hRT : backend.backend.ReadTx.specG (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.specG (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.specG (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.metaRT0Q.lawG (GF := GF) := by
  intro γA Rw Lk
  iintro ⟨#Hinv, #Hepkg⟩
  iintro !> %G %γB %P %Hp %W %Pk %b %Pr #Hb
  obtain ⟨hci, hhkc, hrs⟩ := Hp
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAtRT0Q
  isplitr; · ipureintro; rfl
  iintro !> %q %s %hs
  iunfold isMetaBackendRL
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #b⟩
  isplitr; · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT G γB P W Pk Pr b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  iunfold metaReadTxR
  iintro !> %Φ' !> ⟨⟨Hsl, Hrt0⟩, Hthr⟩ HΦ'
  iunfold metaSlot at Hsl
  icases Hsl with ⟨Hrd, Ho⟩
  iapply wp_fupd
  wp_apply (hRL G γB P W Pk Pr b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  icases rtHeldN_fkRd γB P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %HhR := fkRd_hkRdV γB P rv $$ Hfk
  imod (rt_curQ (Rw := Rw) γA q γB P rv.1 s hhkc hrs (rtHeldN γB P b rtx nm rv)
      (fun d => rtHeldN_hkc γB P b rtx rv d) Lk) $$ Hinv Hthr Hrt0 Hh with ⟨Hthr, Hrt0, Hh, %Hrk⟩
  have hrk : metaRaftTermOf rv.1 = γA.ph.rk0 := by rw [← hkRk_hkData hci]; exact Hrk
  have hv : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes =
      dget rv.1 go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes :=
    HhR _ _ (ciKeys_hk_rt hci) (BParams.ok_of_not_okKey (by decide))
  iapply HΦ'
  iexists iprop(iprop(mvcc.rtTok γB P b rtx nm rv rdOpen ∗ ciRaftTerm γA.ci (W64 0)) ∗
    applyThreadQ γA q s)
  isplitl [Hh Ho Hrt0 Hthr]
  · iunfold mvcc.rtTok; iframe Hh Ho Hrt0 Hthr
  isplitr
  · ihave #HL := bootLendQ (Lk := Lk) γA q s hs $$ Hinv
    iapply metaReader_gate $$ HL
    iunfold metaReader
    isplitr
    · repeat imodintro
      iapply rt_metaViewG_ci hUR hID hName hSafe G γA γB P hci hhkc W Pk Pr b rt rtx rv rdOpen _ Prod.fst
        (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) (ciRaftTerm γA.ci (W64 0))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · repeat imodintro
      iapply rt_metaViewG_ci hUR hID hName hSafe G γA γB P hci hhkc W Pk Pr b rt rtx rv rdOpen _ Prod.snd
        (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) (ciRaftTerm γA.ci (W64 0))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  isplitr
  · repeat imodintro
    iapply svRangeSpec_frame
    iapply svRangeSpec_frame
    iapply rt_svRangePG_ci hUR hID hName hSafe G γB P hci W Pk b rt rtx rv rdOpen Pr $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  isplitr
  · repeat imodintro
    iapply metaRangeSpecR_frame
    rw [← hrk]
    iapply rt_metaRangeRG hUR hID hName hSafe G γB P hci W Pk Pr b rt rtx rv rdOpen rv.1
      (ciRaftTerm γA.ci (W64 0)) hv $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · iintro !> %Φ'' !> !> ⟨⟨Ht, Hrt0⟩, Hthr⟩ HΦ''
    iunfold mvcc.rtTok at Ht
    icases Ht with ⟨Hh, Ho⟩
    ihave Hh := rtHeld_intro γB P b rtx rv $$ Hh
    wp_apply (hRU G γB P W Pk Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
    iapply HΦ''
    iunfold metaSlot
    iframe Hrd Ho Hrt0 Hthr

end guardedCISaved

end EtcdGrove
end Perennial
