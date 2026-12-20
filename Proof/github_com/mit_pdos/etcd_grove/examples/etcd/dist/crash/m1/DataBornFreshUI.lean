/- Lean-first (no Rocq counterpart).

**The born data store's fresh-path `DataUI` handles and credit-free `cmtInvKc` update** (X04 hole #9 / Step 2 of
switching `X04.member` from `FDU` to `DataBorn` + `RestDBw`; I-B, I-F, I-L, I-S).

* `bornPinD γd γf` (persistent, timeless, unique via `gnEnc`): binds `DataUI`'s generation name `γd` to `DataBorn`'s
  floor name `γf` (and through `gnAtB g γf`, uniquely to `g : DataGB`), so `dataInvB`, `PreDB`, `preFinB_U`,
  `finShotB_U`, `isDataStoreOB`, `backendB`, `backendHoB`, and `finB` all agree on `(γf, g)` without modifying
  `dataOpenB` or `DataGB`.
* `dataAllocB_pinned`: wraps `dataAllocB` allocating `γd` pinned to `γf` via `bornPinD`, producing `dataInvB`, `PreDB`,
  `preFinB_U`, and code's initial view `ghostVar g.γv ½ (.rest none none)`.
* `openCertB`: the born opener certificate (`FDB.openCertU`), replacing legacy `DataGU`/`openCertU p.cl`. Bound to the
  actual born generation `(γf, g)` via `bornPinD γd γf` and `⌜gnAtB g γf⌝` (stage `g.γb`), taking the open's actual
  constructor facts, held hook, and apply-link commit wand to existentially select `Hk` with `hooksOk` and
  `□ ∀ γB, liveStageR c g.γb γB … (Hk γB)`, directly feeding `OpenSeed.wp_openSeed`.
* `isDataStoreOB`, `backendRowsB`, `backendB`, `backendHoB`, `finB`: the post-open `DataUI` handles on `DataBorn`
  (ported onto `cmtInvLastR` at any `(Hk, Pr)` with concrete cap receipt `Out := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))`),
  consumed by `DataBornClose`, `DataBornFinalize`, and `DataBornHandover` (producing `ImgRCode.codeDFB` / `codeDFM`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestWCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenSeed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ImgRCode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CmtUpdOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILAgree

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

/-! ## Namespace disjointness -/

theorem dataBN_disj_cmtN : (↑dataBN : CoPset) ## (↑cmtN : CoPset) := by
  have h1 : (↑dataBN : CoPset) ## (↑bN : CoPset) := by
    unfold dataBN bN; exact ndot_ne_disjoint nroot (by decide)
  intro q ⟨hq1, hq2⟩
  exact h1 q ⟨hq1, nclose_subseteq bN "cmt" q hq2⟩

/-! ## Binding `γd` to `γf` (and hence `g : DataGB`) -/

section pin
variable [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors} [AllG GF]

/-- `γd` carries the pin ghost variable `γp` (`gnEnc γp k`). -/
def pinAtD (γd γp : GName) : Prop := ∃ k, γd = gnEnc γp k

theorem pinAtD_uniq {γd γp1 γp2 : GName} (h1 : pinAtD γd γp1) (h2 : pinAtD γd γp2) : γp1 = γp2 := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, h⟩ := h2
  exact (gnEnc_inj k1 k2 γp1 γp2 h).2

theorem pinAtD_infinite (γp : GName) : PredInfinite (fun γd => pinAtD γd γp) := by
  intro xs
  refine ⟨gnEnc γp (xs.foldr max 0 + 1), ⟨_, rfl⟩, fun hm => ?_⟩
  have h1 := foldr_max_ge xs _ hm
  have h2 := gnEnc_ge γp (xs.foldr max 0 + 1)
  omega

/-- **Persistent, timeless, injective binding from `DataUI`'s `γd` to `DataBorn`'s `γf`**. -/
def bornPinD (γd γf : GName) : IProp GF :=
  iprop(∃ γp : GName, ⌜pinAtD γd γp⌝ ∗ dghostVar γp DFrac.discard (some γf : Option GName))

instance bornPinD_persistent (γd γf : GName) : Persistent (bornPinD (GF := GF) γd γf) := by
  unfold bornPinD; infer_instance

instance bornPinD_timeless (γd γf : GName) : Timeless (bornPinD (GF := GF) γd γf) := by
  unfold bornPinD; infer_instance

theorem bornPinD_agree (γd γf1 γf2 : GName) :
    ⊢ bornPinD (GF := GF) γd γf1 -∗ bornPinD γd γf2 -∗ ⌜γf1 = γf2⌝ := by
  iintro H1 H2
  iunfold bornPinD at H1 H2
  icases H1 with ⟨%γp1, %h1, H1⟩
  icases H2 with ⟨%γp2, %h2, H2⟩
  obtain rfl := pinAtD_uniq h1 h2
  ihave %h := dghostVar_agree γp1 _ _ _ _ $$ H1 H2
  ipureintro
  exact Option.some.inj h

end pin

section pinAlloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- Allocate a fresh `γp` and `dataAbsU γd 1 dd` with `pinAtD γd γp`, returning the setter that binds `γd` to any
chosen `γf`. -/
theorem dataAbsU_alloc_pin (dd : DA) :
    ⊢ |==> ∃ γd : GName, dataAbsU (GF := GF) γd (1 : Qp).half dd ∗ dataAbsU (GF := GF) γd (1 : Qp).half dd ∗
        (∀ γf : GName, |==> bornPinD (GF := GF) γd γf) := by
  iintro
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%γp, Hp⟩
  imod ghostVar_alloc_strong (GF := GF) dd (fun γd => pinAtD γd γp) (pinAtD_infinite γp) with ⟨%γd, %hpin, Hda⟩
  have hsp := ((ghostVar_fractional (GF := GF) γd dd).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp
  icases hsp.1 $$ Hda with ⟨Hd1, Hd2⟩
  imodintro
  iexists γd
  isplitl [Hd1]; · iunfold dataAbsU; iexact Hd1
  isplitl [Hd2]; · iunfold dataAbsU; iexact Hd2
  iintro %γf
  imod dghostVar_update (some γf : Option GName) γp _ $$ Hp with Hp
  imod dghostVar_persist γp 1 (some γf : Option GName) $$ Hp with #Hp
  imodintro
  iunfold bornPinD
  iexists γp
  iframe Hp
  ipureintro; exact hpin

end pinAlloc

section closeB
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The born store's `Close` pieces at any batch-lock resource `Pr`** (`bkCloseU`'s twin on `DataBorn`, matching
`bootstrappedBackend.Close.spec` which quantifies `Pr`): the record read-only, the backend's persistent handles at
`Pr` and crash-mode tag `t`, and the whole open token `bOpen γB 1`. -/
def bkCloseB (bkl : Loc) (γB : BNames) : IProp GF :=
  iprop(∃ (bk : bootstrappedBackend) (P : BParams) (W Pk : IProp GF)
      (Pr : GMap GoString BktData → IProp GF) (be : Loc) (t : Option Ino),
    bkl ↦□ bk ∗
    ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
    backend.isBackend γB P W Pk be Pr ∗ backend.isStopChansM γB P W Pk be t Pr ∗ backend.bOpen γB 1)

end closeB

/-! ## The born store's `DataUI` handles (fresh path) -/

section linkCert
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. **The link certificate a first-start open needs of the caller's link `Lk`** (T3-open lead 5): at every
apply protocol `γA`, future physical names `π0` and backend names `γB`, the commit wand of `Lk` certifies the opener's
lock resource `openSeedPr γr k0 π0 γB` (`srvPr` at `π0.ls`) with I-L's certificate at the opened index. What
`openCertB` takes of the link; `ilTLink` has it (`bootLinkCert_il`); the server's actual link at the first start
(`srvLink γ ρ.lw`, `NewServerFreshCore`) does not yet (no counter half: v6 "fold the ILAgree counter half into
srvLink"). -/
def bootLinkCert (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (γB : BNames),
    lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB) (ilCert γr k0 (uint.nat π0.m0.1)))

instance bootLinkCert_persistent (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) :
    Persistent (bootLinkCert (GF := GF) Lk γr k0) := by
  unfold bootLinkCert; infer_instance

end linkCert

section handles
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The born store's persistent invariant handle** (`DataUI.dataInvU`): `dataStoreB` at `(γf, g)` bound to `γd`
via `bornPinD`, together with the at-rest boot WAL pin `walBootPin γf w0` (`noRecord w0` and
`¬ walSyncedPos (walOf w0)`). -/
def dataInvB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (w0 : WalAbs),
    bornPinD γd γf ∗ ⌜gnAtB g γf ∧ noRecord w0 ∧ ¬ Skel.Model.walSyncedPos (walOf w0)⌝ ∗
    dataStoreB c img eqD L g γd γf (WLb γf) ∗ walBootPin γf w0)

instance dataInvB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName)
    (WLb : GName → Nat → IProp GF) :
    Persistent (dataInvB (G := G) c img eqD L γd WLb) := by
  unfold dataInvB; infer_instance

/-- **The born store's pre-handover exclusive part** (`ImgR.PreD`): the store's crash token `dataTokB L g` and the
pending WAL-keep pin `walPinPend γf` with the cell permission `runPermitB γf`, timeless (as `FreshSpecs.preT` requires). (WAL lead 19, 2026-12-13; I-W) With
the boot pin the pending slot freezes, `walBootPin γf w0` at an unsynced, recordless `w0` (`dataInvB`'s): the WAL's
handover reads `walLbF`'s boot arm through it (`walLbF_setFresh`). -/
def PreDB (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataTokB L g ∗ (walPinPend γf ∗ runPermitB γf) ∗
    ∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜noRecord w0 ∧ ¬ Skel.Model.walSyncedPos (walOf w0)⌝)

instance PreDB_timeless (L : GooseLocalGS GF) (γd : GName) : Timeless (PreDB (G := G) L γd) := by
  unfold PreDB dataTokB; infer_instance

/-- **The born store's `Finalize` one-shot token** (`DataUI.preFinU`): `token g.γpf`, timeless. -/
def preFinB_U (γd : GName) : IProp GF :=
  iprop(∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ token g.γpf)

instance preFinB_U_timeless (γd : GName) : Timeless (preFinB_U (GF := GF) γd) := by
  unfold preFinB_U; infer_instance

/-- **The born store's `Finalize`-fired witness** (`DataUI.finShotU`): `monoNatLbOwn g.γb 2`, persistent. -/
def finShotB_U (γd : GName) : IProp GF :=
  iprop(∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ monoNatLbOwn g.γb 2)

instance finShotB_U_persistent (γd : GName) : Persistent (finShotB_U (GF := GF) γd) := by
  unfold finShotB_U; infer_instance

/-- **The born store's post-open handle** (`DataUI.isDataStoreO`): the store's persistent invariant and the opened
snapshot directory handle (`snapDirInvH` at `rmTB`), bound to `γd` via `bornPinD`. -/
def isDataStoreOB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataStoreB c img eqD L g γd γf (WLb γf) ∗
    snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb γf)))

/-- **The born open backend's rows, open token apart** (`backendRowsU`'s twin on `DataBorn`, parameterized by the
backend's `cmtInvKc` at `kbStageB c γc g.γb r`, concrete cap receipt `Out := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))`,
server batch-lock resource `Pr := srvPr γr k0 γA.ph.ls`, existential hook certificate `Hk`, and tag `some i0`, matching
`bootstrapBackend.spec`'s post at `OpenCertLaw.openCertB_bootOpenLaw` and `Finalize.specPr`). (I-R; D67 lead 11) At the
meta-read mode `rd = true`, the first start's (`specFirstExist true`), whose meta reads are proved. -/
def backendRowsB (c : DataNU) (p : BackendPU GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (L : GooseLocalGS GF) (γc : GName)
    (g : DataGB) (bkl : Loc) (i0 : Ino) (r : Option Nat) (γB : BNames) (be : Loc) (fin : Bool) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
      (gic gout γt : GName) (Hk : backend.Data → IProp GF),
    bkl ↦□ bk ∗ ⌜d.γB = γB ∧ d.be = be ∧ bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
    bootBackendRows cfg bk γA cil d p.cl (Lk := Lk) (rd := true)
      (Hp := iprop(cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB)))
          (kbStageB c γc g.γb r) (kbStageIC c g.γb)
          (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt Hk (srvPr γr k0 γA.ph.ls) ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    dataHalfKA cfg.DataDir' ∗
    (if fin then
      iprop(bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be
        (bootGo.withMemBkts D) (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts)
     else
      iprop(backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D
        (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗ backend.wbTok d.γB)))

/-- **The born store's open backend handle** (`DataUI.backendU`) at `Finalize`'s stage `fin`:
carries `dataStoreB`, code's view half at `BornPh.run 0 x` at the run pin `x` (its registry entry beside it),
the backend's `cmtInvKc` at `kbStageB c x.2.2.2 g.γb x.2.2.1` (with concrete cap receipt
`Out := fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))` and existential `(Hk, Pr)` over `cmtInvLastR`, for
`Finalize`'s credit-free stage bump to 2 via `backend.cmtInvKc_updKB_open`), the `Close` pieces `bkCloseB`
(at any `Pr`, with `bOpen γB 1`), and the same `backendRowsB` indexed by this exact backend at both stages. -/
def backendB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName)
      (γB : BNames) (be : Loc) (P : BParams) (W Pk : IProp GF)
      (gic gout : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗
    Robust.dataPinK g.γK (runOpenKeyB x) ∗
    cmtInvKc γB P W Pk (kbStageB c x.2.2.2 g.γb x.2.2.1) (kbStageIC c g.γb)
      (fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))) gic gout x.1 Hk Pr ∗
    -- (#92 landing 2b-2 stage 1) the opener's quarter parked at the open's file against its crashed-side token
    backend.inoPark γB.db x.2.1 (gqOf x.1) ∗
    bkCloseB bkl γB ∗
    backendRowsB c p cfg Lk γr k0 Ir L x.2.2.2 g bkl x.2.1 x.2.2.1 γB be fin)

/-- **I-B. The successful `Finalize` backend pointer** (`DataUI.finU`). The linear rows stay under
`backendB`'s run witnesses. The immutable record identifies their pointer with the one `Finalize` returned.
The persistent stage-2 lower bound is available for the later stage-3 narrowing. -/
def finB (c : DataNU) (p : BackendPU GF) (L : GooseLocalGS GF) (γd : GName) (bkl : Loc) (be : Loc)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(finShotB_U γd ∗ ∃ (bk : bootstrappedBackend), bkl ↦□ bk ∗
    ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝)

/-- **The born store's handover backend handle** (`DataUI.backendHoU`, returned once `NewServer` finishes its boot
commits and narrows stage `2 → 3` via `dataBorn_narrow`): carries `codeDFB`'s exact pieces (`dataStoreB`,
`ghostVar g.γv ½ (.run 0 x)` at the run pin `x`, `bkHandleHoU bkl γB`; its registry entry `dataPinK g.γK x` beside) plus `bootClosed g.γb` (so `dataHandover` yields
`ImgR.dataCrash` directly from `dataStoreB_crashCore`). -/
def backendHoB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γB : backend.BNames) (i0 : Ino)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗
    Robust.dataPinK g.γK (runOpenKeyB x) ∗ bkHandleHoU bkl γB ∗ bootClosed g.γb ∗
    ⌜x.2.1 = i0⌝ ∗ runHBAt c L γf g.γb x γB)

/-- **The born store's initial pre-open handle** (`DataUI.isDataStoreU`): `dataStoreB` at `(γf, g)` bound to `γd` via
`bornPinD`, with code's initial view `ghostVar g.γv ½ (.rest none none)` and (decision (A')) code's half of the
provenance's view `γpv`. -/
def isDataStoreUB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    ∃ p : Option Nat × Option backend.Data, ⌜∀ j, p.1 = some j → j = 0⌝ ∗ ghostVar g.γpv (1 : Qp).half p)

/-- (I-S, I-F; Data/K1 lead 23/25, #92 7666083999, 7666881615) **The born store's snapshotter handle, common core**
(first start and restart): the data roots' pin `g.γR` at `R`, code's fraction `q` of the root's call permission
(which refutes `os = none` and serves `dataBornRemove_wp`), and the snapshotter over `member/snap`. -/
def snapHB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (ss : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (R : Roots) (q : Qp), Robust.dataPin g.γR R ∗ osCallPerm (L := atCtxD L) (callKey R c.dd) q ∗
    snap.isSnapshotter ss (config.snapDirOf c.dd))

/-- (I-S, I-F; Data/K1 lead 23/25) **The born store's snapshotter handle at a first start** (`FDB.snapU`): `snapHB` at
the store pinned to `γd` (`bornPinD`, `gnAtB`), with the boot WAL pin at `noRecord w0`. -/
def snapUB (c : DataNU) (L : GooseLocalGS GF) (γd : GName) (ss : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (w0 : WalAbs), bornPinD γd γf ∗ ⌜gnAtB g γf ∧ noRecord w0⌝ ∗
    □ walBootPin γf w0 ∗ snapHB c L g ss)

/-- (I-F; Data/K1 lead 25, #92 7666881615) **Persistent witness that `member` exists durably under `c.dd`** (common
core, keyed by `g : DataGB`): refutes `om = none` in `RestDBwP`'s rest arm for `bootstrapSnapshot`. -/
def memberMadeB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (R : Roots) (jd jm : Ino), Robust.dataPin g.γR R ∗ ⌜(c.dd, jd) ∈ R⌝ ∗
    osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member"] jm)

instance memberMadeB_persistent (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) :
    Persistent (memberMadeB (G := G) c L g) := by
  unfold memberMadeB; infer_instance

/-- (I-F; #92 7666881615, 7666910684) **`γd`-keyed persistent witness that `member` exists durably** (carried in
`FDB.isDataStoreUM`). -/
def memberMadeUB (c : DataNU) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ memberMadeB c L g)

instance memberMadeUB_persistent (c : DataNU) (L : GooseLocalGS GF) (γd : GName) :
    Persistent (memberMadeUB (G := G) c L γd) := by
  unfold memberMadeUB; infer_instance

/-- (I-B, I-L, I-F; Stage 1 review P0 3, #92 7666715520, 7666971167) **The born store's opener certificate**
(`FDB.openCertU`), replacing legacy `DataGU`/`openCertU p.cl`.
Bound to `γd`'s actual born generation `(γf, g)` via `bornPinD γd γf` and `⌜gnAtB g γf⌝` (taking them as wand
inputs so `bootCert.law (FDB …)` is satisfiable without conjuring `bornPinD` from `emp`, while `isDataStoreUS γd`
supplies them at the open call). Given the open's actual config, params, `W`, apply/read names, opened pre-`Create`
data `D`, constructor facts, held hook `(bh, ci, lgh)`, and apply-link commit wand (`lkCertW` certifying `restImg` at
the stored index `m`), runs a `={⊤}=∗` update existentially selecting `Hk : BNames → backend.Data → IProp GF` with
both `hooksOk` and `□ ∀ γB, liveStageR c g.γb γB … (Hk γB)`, directly feeding `OpenSeed.wp_openSeed`. -/
def openCertB (c : DataNU) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (γf : GName) (g : DataGB)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (D : backend.Data),
    bornPinD γd γf -∗ ⌜gnAtB g γf⌝ -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      metaIs D π0.m0 ∧ bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP c.cl γA.reg γA.dn) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    srvRLogLb (GF := GF) γr.raft [] -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
    □ (∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB)
      (fun v m => iprop(∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝))) ={⊤}=∗
    ∃ Hk : BNames → backend.Data → IProp GF,
      hooksOk P (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) Hk ∗
      □ (∀ γB : BNames, liveStageR c g.γb γB P W
        (openSeedPk c.cl γA π0 P Ir Q γB) (openSeedPr γr k0 π0 γB) (Hk γB)))

instance openCertB_persistent (c : DataNU) (L : GooseLocalGS GF) (γd : GName) :
    Persistent (openCertB (G := G) c L γd) := by
  unfold openCertB; infer_instance

/-- (I-L; ledger "`dataU.bootstrapBackend.spec` takes the link certificate", Data/K1 lead 36) **What the born store's
open needs of the caller's link `Lk`** (`FDB.openLinkU`): read names `γr` of the member's raft at a first start (the
raft's names `c.γ`, no prefix, applied index 0, the key-value store's first revision 0), the raft log's invariant and
its empty prefix there, and the link certificate `bootLinkCert Lk γr k0` (`openCertB_bootOpenLawL`'s inputs beside
`openCertB`). The caller's, who chooses `Lk`: `ilTLink γr k0 γl` has it (`bootLinkCert_il`). (I-L; D67 lead 16, ledger
"the born store's open at the caller's read names") At the caller's names `γr, k0`, which the open's `srvPr` and the
backend rows (`backendRowsB`) are at: until then existential, which `Lk` does not determine. (I-L; D67 lead 17)
The names' raft is the member's up to its storage registry `reg`, which a run resets (`WriterRegistryLinked`); the
open's resources (`srvPr`, `srvRaftLogInv`, `srvRLogLb`, `bootLinkCert`) do not read `reg`, and `DataBornBackend`
opens at the names with `reg := c.γ.reg`. -/
def openLinkB (c : DataNU) (L : GooseLocalGS GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(
    ⌜{ γr.raft.raft with reg := c.γ.reg } = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0⌝ ∗
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb (GF := GF) γr.raft [] ∗ bootLinkCert Lk γr k0)

instance openLinkB_persistent (c : DataNU) (L : GooseLocalGS GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) :
    Persistent (openLinkB (G := G) c L Lk γr k0) := by
  unfold openLinkB; infer_instance

/-- **The client mask for `FDB`** (`DataUI.M`): `osAuMask` without `dataBN` and without the backend file invariants
(`etcdBackendDb`). -/
def dataMB : CoPset := (Fs.osAuMask \ ↑dataBN) \ ↑(ndot nroot "etcdBackendDb")

theorem memberUN_sub_dataMB : (↑memberUN : CoPset) ⊆ dataMB := by
  have h1 : (↑memberUN : CoPset) ## ↑Fs.osN := by unfold memberUN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑memberUN : CoPset) ## ↑Fs.osShN := by unfold memberUN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 : (↑memberUN : CoPset) ## ↑dataBN := by unfold memberUN dataBN; exact ndot_ne_disjoint nroot (by decide)
  have h4 : (↑memberUN : CoPset) ## ↑(ndot nroot "etcdBackendDb") := by
    unfold memberUN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hq, hn⟩⟩,
    fun hn => h4 q ⟨hq, hn⟩⟩

/-- I-B, I-S, I-W. The born store's `DataUI` at `X04.member`. The initial handle carries the
persistent `dataInvB` through both directory touches. The snapshot call uses its WAL bound
to construct `snapUB` and returns the ordinary pre-open handle. -/
def FDB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : DataUI GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  { isDataStoreU := fun γd => iprop(isDataStoreUB c img eqD L γd WLb ∗ dataInvB c img eqD L γd WLb)
    isDataStoreUD := fun γd => iprop(isDataStoreUB c img eqD L γd WLb ∗ dataInvB c img eqD L γd WLb)
    isDataStoreUM := fun γd => iprop((isDataStoreUB c img eqD L γd WLb ∗ memberMadeUB c L γd) ∗ dataInvB c img eqD L γd WLb)
    isDataStoreUS := fun γd => isDataStoreUB c img eqD L γd WLb
    isDataStoreO := fun γd => isDataStoreOB c img eqD L γd WLb
    dataInvU := fun γd => dataInvB c img eqD L γd WLb
    backendU := fun γd bkl Lk γr k0 Ir cfg fin => backendB c img eqD p L γd bkl Lk γr k0 Ir cfg fin WLb
    backendHoU := fun γd bkl Lk Ir cfg γB i0 => backendHoB c img eqD L γd bkl Lk Ir cfg γB i0 WLb
    snapU := snapUB c L
    openCertU := openCertB c L
    preFinU := preFinB_U
    preFinU_timeless := preFinB_U_timeless
    finShotU := finShotB_U
    finShotU_persistent := finShotB_U_persistent
    -- (P0, ledger "P0: one snapshot-directory invariant at a first start") the floor `γd` pins and the removal facts
    -- at it: `isDataStoreOB`'s and `restartDMB.Rm`'s row
    pinF := bornPinD
    pinF_persistent := bornPinD_persistent
    pinF_agree := bornPinD_agree
    Rm := fun _ γf => rmTB γf (WLb γf)
    openLinkU := openLinkB c L
    openLinkU_persistent := openLinkB_persistent c L
    cl := p.cl
    finU := finB c p L
    M := dataMB }

/-- **`dataU.snapIs.law` at `FDB`** (minimal client of `FDB.snapU := snapUB c L`): extracts the persistent
`snap.isSnapshotter ss (config.snapDirOf cfg.DataDir')` while keeping `snapUB`. -/
theorem dataU.snapIs_holdsB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.snapIs.law (FDB c img eqD p L WLb) cfg := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd ss
  simp only [FDB]
  iintro H
  iunfold snapUB at H
  icases H with ⟨%γf, %g, %w0, #Hpin, %hg, #HB0, Hh⟩
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  isplitr
  · rw [← hdd]; imodintro; iexact Hss
  iunfold snapUB
  iexists γf, g, w0
  iframe Hpin HB0
  isplitr; · ipureintro; exact hg
  iunfold snapHB
  iexists R, q
  iframe HpR Hq Hss

/-- Minimal client of `FDB.isDataStoreUM`: equates `(γf, g)` between `isDataStoreUB` and `memberMadeUB` in zero credits,
yielding `memberMadeB c L g` beside `CodeDB`. -/
theorem isDataStoreUM_codeB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF) (γd : GName)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    (FDB c img eqD p L WLb).isDataStoreUM γd ⊢
      ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        CodeDB c img eqD L γd γf (WLb γf) ∗ memberMadeB c L g := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [FDB]
  iintro ⟨⟨Hst, #Hm⟩, -⟩
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv, %pv, -, Hpc⟩
  iunfold memberMadeUB at Hm
  icases Hm with ⟨%γf', %g', #Hpin', %hg', #Hmb⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iexists γf, g
  iframe Hpin Hmb
  isplitr; · ipureintro; exact hg
  iunfold CodeDB
  iexists g
  iframe Hs Hv
  iexists pv; iexact Hpc

theorem FDB_M (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    (↑memberUN : CoPset) ⊆ (FDB c img eqD p L WLb).M := memberUN_sub_dataMB

/-- Extract the machine's `osSharedInv R0` from `RestDBwN`. -/
theorem restDBwN_si (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : WalAbs → IProp GF) (w : WalAbs) (L : GooseLocalGS GF) (dd : DA) :
    RestDBwN c img eqD NR w L dd ⊢ □ ∃ R0 : Fs.Roots, Fs.osSharedInv (L := atCtxD L) R0 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBwN at H
  iunfold RestDBwP at H
  icases H with ⟨-, ⟨%R0, %jd, %hd, %om, %os, %M, %E, -, -, -, -, Hroot⟩, -⟩
  iunfold dataRootW at Hroot
  icases Hroot with ⟨-, -, #Hsi, -⟩
  imodintro; iexists R0; iexact Hsi

/-- Extract the machine's `osSharedInv R0` from `RestDBwFN`. -/
theorem restDBwFN_si (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : WalAbs → IProp GF) (w : WalAbs) (L : GooseLocalGS GF) (dd : DA) :
    RestDBwFN c img eqD NR w L dd ⊢ □ ∃ R0 : Fs.Roots, Fs.osSharedInv (L := atCtxD L) R0 := by
  iintro H
  iunfold RestDBwFN at H
  icases H with ⟨Hr, -⟩
  iapply restDBwN_si $$ Hr

/-- Extract the machine's `osSharedInv R0` from `RestDBw`. -/
theorem restDBw_si (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : WalAbs) (L : GooseLocalGS GF) (dd : DA) :
    RestDBw c img eqD w L dd ⊢ □ ∃ R0 : Fs.Roots, Fs.osSharedInv (L := atCtxD L) R0 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBw at H
  iunfold RestDBwP at H
  icases H with ⟨-, ⟨%R0, %jd, %hd, %om, %os, %M, %E, -, -, -, -, Hroot⟩, -⟩
  iunfold dataRootW at Hroot
  icases Hroot with ⟨-, -, #Hsi, -⟩
  imodintro; iexists R0; iexact Hsi

/-- **`RestDBw` crosses a crash at rest with the same WAL `w`** (for `restTransfer` and `restTransferD`, with no
`walAbsCrash w w` premise). -/
theorem restDBw_crash_same [HasExt idIssueExt] (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (w : WalAbs) (d : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBw c img eqD w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBw c img eqD w L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDBw at HR
  iunfold RestDBw
  imod restDBwP_crash Q L L' V' c img eqD (fun h => h) noWin noWin False
    (fun _ _ h hu => (hu h).elim) (fun _ => rfl) (rmLawW w d) (rmLawW w d)
    (rmLawW w d.removed) d R hfs hdf $$ Himg [] [] HR Hin Hic with (H | ⟨%hF, -⟩)
  · iintro !> %k H; iexact H
  · iintro !> %k H
    iapply rmLawW_mono w d d.removed (fun _ _ D hD => by simp [DA.removed] at hD) k $$ H
  · imodintro; iexact H
  · exact hF.1.elim

/-- (I-S; WAL lead 60) **The member's floor at rest is global ghost state**: the same at every generation. -/
theorem floorRestW_gen (L L' : GooseLocalGS GF) (c : DataNU) (w : WalAbs) (d : DA) :
    floorRestW (hG := ⟨G, atCtxD L⟩) c w d ⊢ floorRestW (hG := ⟨G, atCtxD L'⟩) c w d := .rfl

/-- (I-F, I-B, I-S; WAL lead 60) **`restDBw_crash_same` with the member's floor** (`floorRestW_gen`). -/
theorem restDBwF_crash_same [HasExt idIssueExt] (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist)
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (w : WalAbs) (d : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBwF c img eqD w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBwF c img eqD w L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDBwF at HR
  icases HR with ⟨HR, Hf⟩
  imod restDBw_crash_same Q L L' V' c img eqD w d R hfs hdf $$ Himg HR Hin Hic with HR
  imodintro
  iunfold RestDBwF
  iframe HR
  iapply floorRestW_gen L L' c w d $$ Hf

/-- (I-F, I-B, I-S; WAL lead 60) **`restDBw_crash` with the member's floor**: the floor's positive-WAL evidence crosses
the WAL's crash (`floorRet_crash`). -/
theorem restDBwF_crash [HasExt idIssueExt] (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    {w w' : WalAbs} (hc : Perennial.EtcdGrove.Robust.walAbsCrash w w') (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBwF c img eqD w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBwF c img eqD w' L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDBwF at HR
  icases HR with ⟨HR, Hf⟩
  imod restDBw_crash Q L L' V' c img eqD hc d R hfs hdf $$ Himg HR Hin Hic with HR
  imodintro
  iunfold RestDBwF
  iframe HR
  ihave Hf := floorRestW_gen L L' c w d $$ Hf
  iunfold floorRestW at Hf
  iunfold floorRestW
  icases Hf with ⟨%γf0, #Hret, Hreg⟩
  iexists γf0
  iframe Hreg
  iapply floorRet_crash (hG := ⟨G, atCtxD L'⟩) γf0 d hc $$ Hret

/-- **`RestDBwN` crosses a crash at rest with the same WAL `w`** (shifting `NR` along `hnr`). -/
theorem restDBwN_crash_same [HasExt idIssueExt] (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (NR NR' : WalAbs → IProp GF) (w : WalAbs) (hnr : NR w ⊢ NR' w) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBwN c img eqD NR w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBwN c img eqD NR' w L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDBwN at HR
  iunfold RestDBwN
  imod restDBwP_crash Q L L' V' c img eqD (fun h => h) noWin noWin False
    (fun _ _ h hu => (hu h).elim) (fun _ => rfl) (rmLawWN NR w d) (rmLawWN NR' w d)
    (rmLawWN NR' w d.removed) d R hfs hdf $$ Himg [] [] HR Hin Hic with (H | ⟨%hF, -⟩)
  · iintro !> %k H
    iunfold rmLawWN at H; iunfold rmLawWN
    icases H with ⟨%h1, (%h2 | Hn)⟩
    · isplitr; · ipureintro; exact h1
      ileft; ipureintro; exact h2
    · isplitr; · ipureintro; exact h1
      iright; iapply hnr $$ Hn
  · iintro !> %k H
    iunfold rmLawWN at H; iunfold rmLawWN
    icases H with ⟨-, (%h2 | Hn)⟩
    · isplitr; · ipureintro; intro D hD; simp [DA.removed] at hD
      ileft; ipureintro; exact h2
    · isplitr; · ipureintro; intro D hD; simp [DA.removed] at hD
      iright; iexact Hn
  · imodintro; iexact H
  · exact hF.1.elim

/-- **`RestDBwFN` crosses a crash at rest with the same WAL `w`** (shifting `NR` along `hnr`). -/
theorem restDBwFN_crash_same [HasExt idIssueExt] (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (NR NR' : WalAbs → IProp GF) (w : WalAbs) (hnr : NR w ⊢ NR' w) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBwFN c img eqD NR w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBwFN c img eqD NR' w L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDBwFN at HR
  icases HR with ⟨HR, Hf⟩
  imod restDBwN_crash_same Q L L' V' c img eqD NR NR' w hnr d R hfs hdf $$ Himg HR Hin Hic with HR
  imodintro
  iunfold RestDBwFN
  iframe HR
  ihave Hf : floorRestWN (hG := ⟨G, atCtxD L'⟩) c NR w d $$ [Hf]
  · iExactEq Hf; rfl
  iunfold floorRestWN at Hf; iunfold floorRestWN
  icases Hf with ⟨%γf0, (Hret | ⟨Hret, Hn⟩), Hreg⟩
  · iexists γf0; iframe Hreg; ileft; iexact Hret
  · iexists γf0; iframe Hreg; iright; iframe Hret; iapply hnr $$ Hn

/-- **Pinned fresh-path allocation at `W* := walLbN NR L` (`dataAllocB_pinnedN`)**:
takes clean `RestDBwF` (fresh callers strip `RestDBwFN` via `RestDBwFN_strip` using `Hfa`), allocates `γd` bound
to `γf` via `bornPinD`, and returns `dataInvB`/`isDataStoreUB` at `walLbN NR L`. -/
theorem dataAllocB_pinnedN (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : WalAbs → IProp GF) (L : GooseLocalGS GF) (E : CoPset)
    (dd : DA) (Cl : List LogEntry) (w : WalAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hU : (skelK (GF := GF) c.γ.cl).armU Cl w dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L dd -∗ skelClb c.γ.cl Cl ={E}=∗
      ∃ γd : GName, dataAbsU (GF := GF) γd (1 : Qp).half dd ∗
        dataInvB c img eqD L γd (walLbN NR L) ∗ PreDB L γd ∗ preFinB_U γd ∗
        isDataStoreUB c img eqD L γd (walLbN NR L) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hnsp : ¬ Skel.Model.walSyncedPos (walOf w) := by
    obtain ⟨hwU, -⟩ := (skelK_armU_iff c.γ.cl Cl w dd).1 hU
    rintro ⟨md, H, m, heq, hm1⟩
    rcases hwU with h0 | ⟨md', H', m', h0, hle, hnil⟩
    · rw [h0] at heq; cases heq
    · rw [h0] at heq; cases heq; rw [hnil] at hle; simp at hle; omega
  obtain ⟨hw, hImg, hprov⟩ := armU_noRecord_img c.γ.cl Cl w dd hU
  iintro Hr #Hcl
  ihave HrN := RestDBwF_to_N c img eqD (fun _ => iprop(False)) w L dd $$ Hr
  imod dataAbsU_alloc_pin dd with ⟨%γd, Hd1, Hd2, Hpin⟩
  imod dataOpenB_pin_rawN c img eqD L E γd dd Cl (fun _ => False) (walLbN NR L) (fun _ => iprop(False)) w
      hfs hdf hImg (fun _ hj => by cases hj) (fun _ _ hj => by cases hj) (fun _ => hw) (fun h => absurd hw h)
      (by iintro %hF; exact hF.elim)
      $$ HrN Hcl Hd1 []
      with ⟨%γf, %g, %hgn, -, #Hbp, -, #HDS, Htok, Hv, Hpc, Hpf, Hpend⟩
  · iintro !> %γf #HB
    isplitr
    · iintro !> %j %hj
      iunfold walLbN; ileft; iunfold walLbF; iright; iexists w; iframe HB; ipureintro
      rcases hj with hp | hwj
      · exact hprov j hp
      · exact hwj
    · iintro !> %_ %hF; exact hF.elim
  icases Hpf with (%hnn | Hpf)
  · exact absurd hw hnn
  imod Hpin $$ %γf with #Hbd
  imodintro
  iexists γd
  iframe Hd2
  isplitr
  · iunfold dataInvB; iexists γf, g, w; iframe Hbd HDS Hbp; ipureintro; exact ⟨hgn, hw, hnsp⟩
  isplitl [Htok Hpend]
  · iunfold PreDB; iexists γf, g; iframe Hbd Htok Hpend
    isplitr
    · ipureintro; exact hgn
    iexists w; iframe Hbp; ipureintro; exact ⟨hw, hnsp⟩
  isplitl [Hpf]
  · iunfold preFinB_U; iexists γf, g; iframe Hbd Hpf; ipureintro; exact hgn
  · iunfold isDataStoreUB; iexists γf, g; iframe Hbd HDS Hv
    isplitr; · ipureintro; exact hgn
    iexists (dd.prov, dd.db)
    isplitr [Hpc]
    · ipureintro
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rfl
      · exact absurd ((hprov j hj).2 hpos) hnsp
    · iexact Hpc

/-- **Pinned fresh-path allocation (`dataAllocB_pinned`)**: allocates `γd` bound to `γf` via `bornPinD`, returning
`dataAbsU γd ½ dd`, `dataInvB`, `PreDB`, `preFinB_U`, and `isDataStoreUB`. -/
theorem dataAllocB_pinned (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (dd : DA) (Cl : List LogEntry) (w : WalAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hU : (skelK (GF := GF) c.γ.cl).armU Cl w dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L dd -∗ skelClb c.γ.cl Cl ={E}=∗
      ∃ γd : GName, dataAbsU (GF := GF) γd (1 : Qp).half dd ∗
        dataInvB c img eqD L γd ∗ PreDB L γd ∗ preFinB_U γd ∗ isDataStoreUB c img eqD L γd := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hnsp : ¬ Skel.Model.walSyncedPos (walOf w) := by
    obtain ⟨hwU, -⟩ := (skelK_armU_iff c.γ.cl Cl w dd).1 hU
    rintro ⟨md, H, m, heq, hm1⟩
    rcases hwU with h0 | ⟨md', H', m', h0, hle, hnil⟩
    · rw [h0] at heq; cases heq
    · rw [h0] at heq; cases heq; rw [hnil] at hle; simp at hle; omega
  obtain ⟨hw, hImg, hprov⟩ := armU_noRecord_img c.γ.cl Cl w dd hU
  iintro Hr #Hcl
  imod dataAbsU_alloc_pin dd with ⟨%γd, Hd1, Hd2, Hpin⟩
  imod dataOpenB_boot_pin_raw c img eqD L E γd dd Cl (fun _ => False) (walLbF (P := skelP) walOf) w
      (fun j => Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))
      hfs hdf hImg (fun _ hj => by cases hj) (fun _ _ hj => by cases hj) (fun _ => hw) (fun h => absurd hw h)
      (fun γf j hj => by iintro #HB; iunfold walLbF; iright; iexists w; iframe HB; ipureintro; exact hj)
      hprov (fun _ h1 h2 => ⟨h1, h2⟩) $$ Hr Hcl Hd1
      with ⟨%γf, %g, %hgn, -, #Hbp, -, #HDS, Htok, Hv, Hpc, Hpf, Hpend⟩
  icases Hpf with (%hnn | Hpf)
  · exact absurd hw hnn
  imod Hpin $$ %γf with #Hbd
  imodintro
  iexists γd
  iframe Hd2
  isplitr
  · iunfold dataInvB; iexists γf, g, w; iframe Hbd HDS Hbp; ipureintro; exact ⟨hgn, hw, hnsp⟩
  isplitl [Htok Hpend]
  · iunfold PreDB; iexists γf, g; iframe Hbd Htok Hpend
    isplitr
    · ipureintro; exact hgn
    iexists w; iframe Hbp; ipureintro; exact ⟨hw, hnsp⟩
  isplitl [Hpf]
  · iunfold preFinB_U; iexists γf, g; iframe Hbd Hpf; ipureintro; exact hgn
  · iunfold isDataStoreUB; iexists γf, g; iframe Hbd HDS Hv
    isplitr; · ipureintro; exact hgn
    iexists (dd.prov, dd.db)
    isplitr [Hpc]
    · ipureintro
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rfl
      · exact absurd ((hprov j hj).2 hpos) hnsp
    · iexact Hpc

end handles

section memberAllocB
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **Combined WAL + pinned born data store allocation at member `i` (`W41_D39_D40_alloc` for `FDB` + `PreDB`)**. -/
theorem allocB_stores_pinned (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU etcdDistGF) (Hd : d.WellFormed)
    (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset)
    (Cl : List LogEntry) (hU : (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).armU Cl w dd) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ skelClb (memberClD c d bl).γ.cl Cl -∗
      WalU.RestW (memberWalLoc (memberNameD d i)) L w -∗
      RestDBwF (memberDataNU c d bl i) img eqD w L dd ={E}=∗
      ∃ γw γd : GName,
        walAbsU γw (1 : Qp).half w ∗
        (WalU.FW (memberWalLoc (memberNameD d i)) L).walProbeU γw ∗
        (WalU.FW (memberWalLoc (memberNameD d i)) L).walInvU γw ∗
        dataAbsU γd (1 : Qp).half dd ∗
        (FDB (memberDataNU c d bl i) img eqD p L).isDataStoreU γd ∗
        (FDB (memberDataNU c d bl i) img eqD p L).dataInvU γd ∗
        WalU.PreW L γw ∗
        PreDB L γd ∗
        WalU.walUnlentU (hG := ⟨G, atCtx L⟩) γw ∗
        (FDB (memberDataNU c d bl i) img eqD p L).preFinU γd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  obtain ⟨-, hdf⟩ := memberDataNU_paths c d bl i Hd
  obtain ⟨hno, -, -⟩ := armU_noRecord_img (memberClD c d bl).γ.cl Cl w dd hU
  have hu : w = .none ∨ ∃ md m, w = .made md [] m := walOf_hist_nil.1 hno
  simp only [WalU.FW, WalU.PreW, WalU.RestW, FDB]
  iintro #Hcl Hw Hd0
  imod WalU.walU_alloc (memberWalLoc (memberNameD d i)) w E hu $$ Hw with ⟨%γw, Hwa, Hpr, Hwi, Hpw, HU⟩
  imod dataAllocB_pinned (memberDataNU c d bl i) img eqD L E dd Cl w etcd_theFs hdf hU $$ Hd0 [Hcl]
    with ⟨%γd, Hda, #Hdi, Hpd, Hpf, His⟩
  · iunfold skelClb at Hcl; iunfold skelClb; simp only [memberDataNU]; iexact Hcl
  imodintro
  iexists γw, γd
  isplitl [Hwa]; · iunfold walAbsU; iunfold walAbsU at Hwa; iexact Hwa
  isplitl [Hpr]; · iexact Hpr
  isplitl [Hwi]; · iexact Hwi
  isplitl [Hda]; · iunfold dataAbsU; iunfold dataAbsU at Hda; iexact Hda
  -- The caller keeps its own copy of the persistent invariant for the crash path.
  isplitl [His]; · iframe His Hdi
  iframe Hdi Hpw Hpd Hpf
  iunfold WalU.walUnlentU at HU
  iunfold WalU.walUnlentU
  iexact HU

/-- **Combined WAL + pinned born data store allocation at member `i` at `W* := walLbN NR L`**
(takes clean `RestDBwF`; fresh callers strip `RestDBwFN` via `RestDBwFN_strip` using `Hfa`). -/
theorem allocB_stores_pinnedN (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU etcdDistGF) (NR : WalAbs → IProp etcdDistGF)
    (Hd : d.WellFormed)
    (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset)
    (Cl : List LogEntry) (hU : (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).armU Cl w dd) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ skelClb (memberClD c d bl).γ.cl Cl -∗
      WalU.RestW (memberWalLoc (memberNameD d i)) L w -∗
      RestDBwF (memberDataNU c d bl i) img eqD w L dd ={E}=∗
      ∃ γw γd : GName,
        walAbsU γw (1 : Qp).half w ∗
        (WalU.FW (memberWalLoc (memberNameD d i)) L).walProbeU γw ∗
        (WalU.FW (memberWalLoc (memberNameD d i)) L).walInvU γw ∗
        dataAbsU γd (1 : Qp).half dd ∗
        (FDB (memberDataNU c d bl i) img eqD p L (walLbN NR L)).isDataStoreU γd ∗
        (FDB (memberDataNU c d bl i) img eqD p L (walLbN NR L)).dataInvU γd ∗
        WalU.PreW L γw ∗
        PreDB L γd ∗
        WalU.walUnlentU (hG := ⟨G, atCtx L⟩) γw ∗
        (FDB (memberDataNU c d bl i) img eqD p L (walLbN NR L)).preFinU γd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  obtain ⟨-, hdf⟩ := memberDataNU_paths c d bl i Hd
  obtain ⟨hno, -, -⟩ := armU_noRecord_img (memberClD c d bl).γ.cl Cl w dd hU
  have hu : w = .none ∨ ∃ md m, w = .made md [] m := walOf_hist_nil.1 hno
  simp only [WalU.FW, WalU.PreW, WalU.RestW, FDB]
  iintro #Hcl Hw Hd0
  imod WalU.walU_alloc (memberWalLoc (memberNameD d i)) w E hu $$ Hw with ⟨%γw, Hwa, Hpr, Hwi, Hpw, HU⟩
  imod dataAllocB_pinnedN (memberDataNU c d bl i) img eqD NR L E dd Cl w etcd_theFs hdf hU $$ Hd0 [Hcl]
    with ⟨%γd, Hda, #Hdi, Hpd, Hpf, His⟩
  · iunfold skelClb at Hcl; iunfold skelClb; simp only [memberDataNU]; iexact Hcl
  imodintro
  iexists γw, γd
  isplitl [Hwa]; · iunfold walAbsU; iunfold walAbsU at Hwa; iexact Hwa
  isplitl [Hpr]; · iexact Hpr
  isplitl [Hwi]; · iexact Hwi
  isplitl [Hda]; · iunfold dataAbsU; iunfold dataAbsU at Hda; iexact Hda
  isplitl [His]; · iframe His Hdi
  iframe Hdi Hpw Hpd Hpf
  iunfold WalU.walUnlentU at HU
  iunfold WalU.walUnlentU
  iexact HU

end memberAllocB

end Skel
end etcd_dist
end EtcdGrove
end Perennial
