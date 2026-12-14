/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Selected-owner first-start `bootstrapBackend(cfg, false)` contract**
(`bootstrapBackend.specFirstExistSel`, twin of `bootstrapBackend.specFirstExist` in `BootFirstExistLaws.lean`):
* `mf : ApplyNames → ApplyPhys → BModeF` depends on the freshly allocated `(γ0, π0)` before open (for `pendingMd`).
* Uses `storage.OpenBackend.specIn` (passing `∃ path, γB.db.ns = dbNs path` to `kbIcMR`) and `bootOpenLawRP`.
* Uses `consistentIndex.SetBackend.specNC` with a caller-supplied `SwapAu0` trading `dghostVar π0.wr 1 false`
  (deposited in `mf`'s `KB` during open) for `ghostVar γ0.cur (1/4) (futPhys π0 γB)`, leaving
  `bootBackendRowsQ ... (1/4)`.
* Exposes `γ0`, `π0`, and `γA = γ0.withPh (futPhys π0 d.γB)` in the postcondition so the caller can construct
  `selectedWriterB` and `selectedRunCode` at the actual returned `γA`.
* Returns `£ 1 ∗ £ 1` (from `wp_apply (lc := 3) wp_with_defer`, spending `£ 1` in open and keeping `£ 2` for
  the fresh `.ropen → .running` sync + `runPinB` deposit).
Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootOpenLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedStorageSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

section firstExistSel
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B, I-F, I-L. **Selected-owner first-start `bootstrapBackend(cfg, false)` contract**:
uses `OpenBackend.specIn` (`bootOpenLawRP`), `SetBackend.specNC` with caller-supplied `SwapAu0`,
returns `bootBackendRowsQ ... (1/4)`, exposes `γ0`, `π0`, `γA = γ0.withPh (futPhys π0 d.γB)`,
and returns two later credits (`£ 1 ∗ £ 1`). -/
abbrev bootstrapBackend.specFirstExistSel (E_swap : CoPset) (rd : Bool) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat)
    (cl : Cluster)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF)
    (mf : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D0 : backend.Data)
    (Qc0 Qo0 Qs0 Qo0Out Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      (⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
          dghostVar π0.wr (DFrac.own 1) false -∗
          ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0
              (Qc0 γ0 π0) (Qo0 γ0 π0) P W Pk (mf γ0 π0)) ∗
        bootOpenLawRP cl (bootP (storage.openLimit cfg)) mf D0 Lk Ir Q Pr HkOk ∗
        (∀ γB : backend.BNames, Q γB (W64 0)) ∗
        (∀ γ0 π0, bootSyncLaw (mf γ0 π0) (Qo0 γ0 π0) (Qs0 γ0 π0)) ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (io : Fs.Ino) (gx : GName)
            (Hk : backend.BNames → backend.Data → IProp GF) (b : Bool),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
            (fun _ => mvcc.api.mvccW gx)
            (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
            (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk -∗
          ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
          |NC={⊤ \ ↑ciN, E_swap}=>
            applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
            (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
              storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
                (fun _ => mvcc.api.mvccW gx)
                (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                  (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
                cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
                (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (γA : ApplyNames)
          (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ γA = γ0.withPh (futPhys π0 d.γB) ∧
            d.P = bootP (storage.openLimit cfg) ∧ bootBackendData γA d D
            ∧ (bk.beExist' = false → D0 = ∅) ∧ (bk.beExist' = true → xb)⌝ ∗ ⌜HkOk Hk⌝ ∗
          bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d cl (Lk := Lk) (rd := rd)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0)) i0 (mf γ0 π0)
              (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          bootBackendNewM cl N γA d D ((mf γ0 π0).at i0).tagOf (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB ∗ £ 1 ∗ £ 1 }}

/-! ### Guarded selected-owner first-start definitions (`isBackendG`, `isBackendHooksG`, `newPostKMG`) -/

/-- Guarded twin of `bootstrappedBackend.Close.spec` taking `backend.isBackendG G` and `backend.isStopChansMG G`. -/
abbrev bootstrappedBackend.Close.specG : Prop :=
  ∀ (G : backend.Data → IProp GF) (s : Loc) (bk : bootstrappedBackend)
    (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF)
    (Pr : GMap GoString backend.BktData → IProp GF) (be : Loc) (t : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      s ↦□ bk ∗
      ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
      backend.isBackendG G γ P W Pk be Pr ∗ backend.isStopChansMG G γ P W Pk be t Pr ∗ backend.bOpen γ 1 }}
    (App (Val (s @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

/-- Guarded twin of `bootBackendRowsQ` carrying `storage.isBackendHooksG R` instead of `storage.isBackendHooks`. -/
def bootBackendRowsQG (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (R : IProp GF)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Hp : IProp GF := backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooksG R bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ applyThreadQ γA q ⟨γA.m0.1, γA.m0.1, W64 0, false⟩ ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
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

/-- Release `bootBackendRowsQG` to ordinary `bootBackendRowsQ` once `□ R` and the released `consInv` hold. -/
theorem bootBackendRowsQG_release (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (R : IProp GF)
    (Rw : TRow GF) (Lk Lk' : TLink GF) (Hp : IProp GF) (rd : Bool) :
    bootBackendRowsQG cfg bk γA q cil d cl R (Rw := Rw) (Lk := Lk) (Hp := Hp) (rd := rd) ∗
      □ R ∗ (inv applyN (consInv γA Rw Lk) -∗ inv applyN (consInv γA Rw Lk')) ⊢
      bootBackendRowsQ cfg bk γA q cil d cl (Rw := Rw) (Lk := Lk') (Hp := Hp) (rd := rd) := by
  iintro ⟨Hrows, #HR, Hrel⟩
  iunfold bootBackendRowsQG at Hrows
  icases Hrows with ⟨%Hci, #HisCI, #HbtEnd, #Hcons, ⟨%lgh, #Hbh⟩, Hthr, Happ, Hown, Hrt, HmetaB, %HγB,
    #HmetaSnap, %Hbe, #HhkAt, Hlate, Hpath, #Hbfile⟩
  ihave #Hcons' := Hrel $$ Hcons
  ihave #Hbh' := storage.isBackendHooksG_release R bk.beHooks' _ lgh $$ Hbh HR
  iunfold bootBackendRowsQ
  iframe HisCI HbtEnd Hcons' Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt Hlate Hpath Hbfile
  isplitr; · ipureintro; exact Hci
  isplitr; · iexists lgh; iexact Hbh'
  isplitr; · ipureintro; exact HγB
  ipureintro; exact Hbe

/-- Guarded twin of `bootBackendNewM` carrying `backend.newPostKMG (fun _ => G)` instead of `backend.newPostKM`. -/
def bootBackendNewMG (G : backend.Data → IProp GF) (cl : Cluster) (N : Nat) (γA : ApplyNames)
    (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKMG (fun _ => G) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
    (fun _ => Pr) (fun _ => Hk) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- Release `bootBackendNewMG G` to ordinary `bootBackendNewM` once `□ ∀ S, G S` holds. -/
theorem bootBackendNewMG_release (G : backend.Data → IProp GF) (cl : Cluster) (N : Nat) (γA : ApplyNames)
    (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF) :
    bootBackendNewMG G cl N γA d D tg Ir Q Pr Hk ∗ □ (∀ S, G S) ⊢
      bootBackendNewM cl N γA d D tg Ir Q Pr Hk := by
  unfold bootBackendNewMG
  iintro ⟨⟨Hnew, Hck⟩, #HG⟩
  iunfold bootBackendNewM
  iframe Hck
  iapply (backend.newPostKMG_release (fun _ => G) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
    (fun _ => Pr) (fun _ => Hk)) $$ [Hnew]
  iframe Hnew
  iexact HG

/-- Guarded twin of `bootOpenLawRP` taking `storage.isBackendHooksG R`, producing `hooksOkG (G_f γA π0)`
and seeding `G_f γA π0 γB D` alongside `Pr`. `HkOk` may depend on `(γA, π0)`. -/
def bootOpenLawRPG (R : IProp GF) (G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (cl : Cluster) (P : BParams) (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D : Data) (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : ApplyNames → ApplyPhys → (BNames → Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooksG R bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP cl γA.reg γA.dn) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) ={⊤}=∗
    ∃ Hk : BNames → Data → IProp GF, ⌜HkOk γA π0 Hk⌝ ∗
      hooksOkG (G_f γA π0) P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (i0 : Fs.Ino) (γB : BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) ((md γA π0).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (rbData P D) ∗ G_f γA π0 γB D))

instance bootOpenLawRPG_persistent (R : IProp GF) (G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (cl : Cluster) (P : BParams) (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D : Data) (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : ApplyNames → ApplyPhys → (BNames → Data → IProp GF) → Prop) :
    Persistent (bootOpenLawRPG (GF := GF) R G_f cl P md D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawRPG; infer_instance

/-- Guarded selected-owner first-start `bootstrapBackend(cfg, false)` contract returning
`bootBackendRowsQG ... R` and `bootBackendNewMG (G_f γ0 π0 d.γB)`. -/
abbrev bootstrapBackend.specFirstExistSelG (E_swap : CoPset) (rd : Bool) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (R : IProp GF) (G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat)
    (cl : Cluster)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : ApplyNames → ApplyPhys → (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF)
    (mf : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D0 : backend.Data)
    (Qc0 Qo0 Qs0 Qo0Out Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      (⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
          dghostVar π0.wr (DFrac.own 1) false -∗
          ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0
              (Qc0 γ0 π0) (Qo0 γ0 π0) P W Pk (mf γ0 π0)) ∗
        bootOpenLawRPG R G_f cl (bootP (storage.openLimit cfg)) mf D0 Lk Ir Q Pr HkOk ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (st : backend.BSess),
          G_f γ0 π0 γB st.S -∗ G_f γ0 π0 γB (st.create mvcc.metaBI).S) ∗
        (∀ γB : backend.BNames, Q γB (W64 0)) ∗
        (∀ γ0 π0, bootSyncLaw (mf γ0 π0) (Qo0 γ0 π0) (Qs0 γ0 π0)) ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (io : Fs.Ino) (gx : GName)
            (Hk : backend.BNames → backend.Data → IProp GF) (b : Bool),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
            (fun _ => mvcc.api.mvccW gx)
            (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
            (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk -∗
          ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
          |NC={⊤ \ ↑ciN, E_swap}=>
            applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
            (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
              storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
                (fun _ => mvcc.api.mvccW gx)
                (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                  (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
                cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
                (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (γA : ApplyNames)
          (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ γA = γ0.withPh (futPhys π0 d.γB) ∧
            d.P = bootP (storage.openLimit cfg) ∧ bootBackendData γA d D
            ∧ (bk.beExist' = false → D0 = ∅) ∧ (bk.beExist' = true → xb)⌝ ∗ ⌜HkOk γ0 π0 Hk⌝ ∗
          bootBackendRowsQG cfg bk γA (1 : Qp).half.half cil d cl R (Lk := Lk) (rd := rd)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0)) i0 (mf γ0 π0)
              (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          bootBackendNewMG (G_f γ0 π0 d.γB) cl N γA d D ((mf γ0 π0).at i0).tagOf
            (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB ∗ £ 1 ∗ £ 1 }}

/-! ### Guarded TM/CP/gBoot-parameterized selected-owner first-start definitions (`ciSavedFresh` + `freshRtMeta` + `bootSeal`) -/

theorem bootstrapBackend.metaSnap.lawAt_TM_of_lawAtG_TM {rd : Bool}
    (hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) rd) :
    bootstrapBackend.metaSnap.lawAt_TM (GF := GF) rd := by
  intro TM γA Rw Lk hrd
  iintro ⟨#Hinv, #Hpkg⟩
  ihave #H := hMS TM γA Rw Lk hrd $$ [$Hinv $Hpkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  icases H $$ %π %γB %P %D %Hp Hk Hf with ⟨Hk, Hf, HW⟩
  iframe Hk Hf
  iintro %Ir' %Q' %W %b %Pr #Hb
  iapply HW $$ %(fun _ => iprop(True)) %Ir' %Q' %W %b %Pr
  iapply backend.isBackendG_of_true $$ Hb

/-- Ungated twin of `bootBackendRowsQ` parameterized over CI predicate `CP` (taking `greg gdn`) and carrying
TM-generic `#HmetaSnap : □ ∀ TM', srvMetaSnap cl γA TM'`. -/
def bootBackendRowsQTM (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster)
    (CP : GName → GName → w64 → w64 → w64 → IProp GF)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Hp : IProp GF := backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (CP γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ applyThreadQ γA q ⟨γA.m0.1, γA.m0.1, W64 0, false⟩ ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ TM' : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF,
        srvMetaSnap cl γA TM') ∗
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

/-- Guarded twin of `bootBackendRowsQTM` carrying `storage.isBackendHooksG R`. -/
def bootBackendRowsQGTM (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (R : IProp GF)
    (CP : GName → GName → w64 → w64 → w64 → IProp GF)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Hp : IProp GF := backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (CP γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooksG R bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ applyThreadQ γA q ⟨γA.m0.1, γA.m0.1, W64 0, false⟩ ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ TM' : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF,
        srvMetaSnap cl γA TM') ∗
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

/-- Release `bootBackendRowsQGTM` to `bootBackendRowsQTM` once `□ R` and the released `consInv` hold. -/
theorem bootBackendRowsQGTM_release (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (R : IProp GF)
    (CP : GName → GName → w64 → w64 → w64 → IProp GF)
    (Rw : TRow GF) (Lk Lk' : TLink GF) (Hp : IProp GF) (rd : Bool) :
    bootBackendRowsQGTM cfg bk γA q cil d cl R CP (Rw := Rw) (Lk := Lk) (Hp := Hp) (rd := rd) ∗
      □ R ∗ (inv applyN (consInv γA Rw Lk) -∗ inv applyN (consInv γA Rw Lk')) ⊢
      bootBackendRowsQTM cfg bk γA q cil d cl CP (Rw := Rw) (Lk := Lk') (Hp := Hp) (rd := rd) := by
  iintro ⟨Hrows, #HR, Hrel⟩
  iunfold bootBackendRowsQGTM at Hrows
  icases Hrows with ⟨%Hci, #HisCI, #HbtEnd, #Hcons, ⟨%lgh, #Hbh⟩, Hthr, Happ, Hown, Hrt, HmetaB, %HγB,
    #HmetaSnap, %Hbe, #HhkAt, Hlate, Hpath, #Hbfile⟩
  ihave #Hcons' := Hrel $$ Hcons
  ihave #Hbh' := storage.isBackendHooksG_release R bk.beHooks' _ lgh $$ Hbh HR
  iunfold bootBackendRowsQTM
  iframe HisCI HbtEnd Hcons' Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt Hlate Hpath Hbfile
  isplitr; · ipureintro; exact Hci
  isplitr; · iexists lgh; iexact Hbh'
  isplitr; · ipureintro; exact HγB
  ipureintro; exact Hbe

/-- Guarded TM-generic twin of `bootBackendNewMG`. -/
def bootBackendNewMGTM (G : backend.Data → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKMG (fun _ => G) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
    (fun _ => Pr) (fun _ => Hk) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- Guarded TM/CP/gBoot-parameterized twin of `bootOpenLawRPG`. -/
def bootOpenLawRPGTM (R : IProp GF) (G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (cl : Cluster)
    (CP : GName → GName → GName → w64 → w64 → w64 → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : BParams) (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D : Data) (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : GName → ApplyNames → ApplyPhys → (BNames → Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (gBoot : GName) (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooksG R bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (CP gBoot γA.reg γA.dn) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) ={⊤}=∗
    ∃ Hk : BNames → Data → IProp GF, ⌜HkOk gBoot γA π0 Hk⌝ ∗
      hooksOkG (G_f γA π0) P (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (i0 : Fs.Ino) (γB : BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR P (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          ((md γA π0).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (rbData P D) ∗ G_f γA π0 γB D))

instance bootOpenLawRPGTM_persistent (R : IProp GF) (G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (cl : Cluster)
    (CP : GName → GName → GName → w64 → w64 → w64 → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : BParams) (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D : Data) (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : GName → ApplyNames → ApplyPhys → (BNames → Data → IProp GF) → Prop) :
    Persistent (bootOpenLawRPGTM (GF := GF) R G_f cl CP TM P md D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawRPGTM; infer_instance

/-- Guarded TM/CP/gBoot-parameterized twin of `bootstrapBackend.specFirstExistSelG`:
allocates `bootCursor gBoot 0` at the existing CI allocation, runs `NewConsistentIndex` at `CP gBoot greg gdn`,
keeps the actual zero/load `wp_ci_getAtQ` case, seals `bootSeal gBoot (W64 0)` via `finish_cursor`,
and returns `bootBackendRowsQGTM` + `bootBackendNewMGTM` + `bootSeal gBoot (W64 0)`. -/
abbrev bootstrapBackend.specFirstExistSelGTM (E_swap : CoPset) (rd : Bool) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (R : IProp GF) (G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat)
    (cl : Cluster)
    (CP : GName → GName → GName → w64 → w64 → w64 → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : GName → ApplyNames → ApplyPhys → (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF)
    (mf : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D0 : backend.Data)
    (Qc0 Qo0 Qs0 Qo0Out Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      (⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
          dghostVar π0.wr (DFrac.own 1) false -∗
          ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0
              (Qc0 γ0 π0) (Qo0 γ0 π0) P W Pk (mf γ0 π0)) ∗
        (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (gx : GName),
          ⌜π0.m0 = (W64 0, W64 0) ∧ π0.rk0 = none ∧ π0.rs = γ0.ci.rs⌝ -∗
          snapCreateLawTM cl TM γ0 π0 (bootP (storage.openLimit cfg)) D0 (mvcc.api.mvccW gx)
            Lk Ir Q (fun _ _ => iprop(True))) ∗
        bootOpenLawRPGTM R G_f cl CP TM (bootP (storage.openLimit cfg)) mf D0 Lk Ir Q Pr HkOk ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (st : backend.BSess),
          G_f γ0 π0 γB st.S -∗ G_f γ0 π0 γB (st.create mvcc.metaBI).S) ∗
        (∀ γB : backend.BNames, Q γB (W64 0)) ∗
        (∀ γ0 π0, bootSyncLaw (mf γ0 π0) (Qo0 γ0 π0) (Qs0 γ0 π0)) ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (io : Fs.Ino) (gx : GName)
            (Hk : backend.BNames → backend.Data → IProp GF) (b : Bool),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
            (fun _ => mvcc.api.mvccW gx)
            (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
            (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk -∗
          ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
          |NC={⊤ \ ↑ciN, E_swap}=>
            applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
            (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
              storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
                (fun _ => mvcc.api.mvccW gx)
                (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                  (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
                cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
                (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (gBoot : GName) (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (γA : ApplyNames)
          (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          bootSeal gBoot (W64 0) ∗
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ γA = γ0.withPh (futPhys π0 d.γB) ∧
            d.P = bootP (storage.openLimit cfg) ∧ bootBackendData γA d D
            ∧ (bk.beExist' = false → D0 = ∅) ∧ (bk.beExist' = true → xb)⌝ ∗ ⌜HkOk gBoot γ0 π0 Hk⌝ ∗
          bootBackendRowsQGTM cfg bk γA (1 : Qp).half.half cil d cl R (CP gBoot) (Lk := Lk) (rd := rd)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0)) i0 (mf γ0 π0)
              (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          bootBackendNewMGTM (G_f γ0 π0 d.γB) TM N γA d D ((mf γ0 π0).at i0).tagOf
            (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB ∗ £ 1 ∗ £ 1 }}

end firstExistSel

section preImageLemmas
open go_etcd_io.etcd.server.v3.etcdserver

theorem bkPreImage_dgetSel {D : backend.Data} (h : bkImage.bkPreImage D) (n k : GoString) :
    backend.dget D n k = none := by
  rcases h with rfl | rfl
  · rfl
  · unfold backend.dget; rw [GMap.lookup_insert_eq_iff]; split <;> rfl

theorem bkPreImage_lookupSel {D : backend.Data} (h : bkImage.bkPreImage D) (n : GoString) :
    (D.lookup n).getD ∅ = ∅ := by
  rcases h with rfl | rfl
  · rfl
  · rw [GMap.lookup_insert_eq_iff]; split <;> rfl

theorem bkPreImage_metaIsSel {D : backend.Data} (h : bkImage.bkPreImage D) :
    metaIs D (W64 0, W64 0) := by
  unfold metaIs; rw [bkPreImage_dgetSel h, bkPreImage_dgetSel h]; exact ⟨rfl, rfl⟩

theorem bkPreImage_rkSel {D : backend.Data} (h : bkImage.bkPreImage D) :
    metaRaftTermOf D = none := by
  unfold metaRaftTermOf; rw [bkPreImage_dgetSel h]

end preImageLemmas

end EtcdGrove
end Perennial
