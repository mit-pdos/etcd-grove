/- Lean-first (no Rocq counterpart).

**The born data store's fresh-path `DataUI` handles and credit-free `cmtInvKc` update** (X04 hole #9 / Step 2 of
switching `X04.member` from `FDU` to `DataBorn` + `RestDBw`; I-B, I-F, I-L, I-S).

* `bornPinD γd γf` (persistent, timeless, unique via `gnEnc`): binds `DataUI`'s generation name `γd` to `DataBorn`'s
  floor name `γf` (and through `gnAtB g γf`, uniquely to `g : DataGB`), so `dataInvB`, `PreDB`, `preFinB_U`,
  `finShotB_U`, `isDataStoreOB`, `backendB`, `backendHoB`, and `finB` all agree on `(γf, g)` without modifying
  `dataOpenB` or `DataGB`.
* `dataAllocB_pinned`: wraps `dataAllocB` allocating `γd` pinned to `γf` via `bornPinD`, producing `dataInvB`, `PreDB`,
  `preFinB_U`, and code's initial view `ghostVar g.γv ½ (.rest none)`.
* `cmtInvKc_upd_KB_open`: credit-free (`|={E}=>`), `bOpen`-guarded update of any timeless payload `KB` inside
  `cmtInvKc` (`notCrashed` refutes the crashed arm, `bOpen γB q` refutes `bStopped γB`, leaving only the running arm
  where `▷ KB` strips by timelessness). Used by both `Finalize` (`1 → 2`, `kbStageB_finalize`) and `dataBorn_narrow`
  (`2 → 3`, `kbStageB_narrow`).
* `isDataStoreOB`, `backendRowsB`, `backendB`, `backendHoB`, `finB`: the post-open `DataUI` handles on `DataBorn`,
  consumed by `DataBornClose`, `DataBornFinalize`, and `DataBornHandover` (producing `ImgRCode.codeDFB` / `codeDFM`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ImgRCode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps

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

/-! ## Credit-free update of a timeless payload `KB` inside an open `cmtInvKc` -/

section cmtUpd
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **Credit-free update of a timeless payload `KB` inside `cmtInvKc` while the backend is open**:
`notCrashed` refutes the crashed disjunct (`notCrashed_or_crashed`), `bOpen γ q` refutes `bStopped γ`, leaving only
the running arm where `▷ KB Dl Dc` strips by timelessness with zero later credits. -/
theorem cmtInvKc_upd_KB_open (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (KB : backend.Data → backend.Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
    (gic gout γt : GName) (q : Qp) (E : CoPset) (hE : (↑cmtN : CoPset) ⊆ E) (R Q : IProp GF)
    (hupd : ∀ Dl Dn : backend.Data, ⊢ KB Dl Dn -∗ R ={E \ ↑cmtN}=∗ KB Dl Dn ∗ Q) :
    ⊢ cmtInvKc γ P W Pk i0 KB IC Out gic gout γt -∗
      bOpen γ q -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ R ={E}=∗
      bOpen γ q ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q := by
  iintro #Hci Ho Hnc HR
  iunfold cmtInvKc at Hci
  icases Hci with ⟨-, -, -, -, -, -, -, #Hinv⟩
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyK at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, >HK, Hfk, Hregs, Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · iunfold bOpen at Ho
    icases Ho with ⟨Hopn, -⟩
    iunfold bStopped at Hst
    icombine Hopn Hst gives %hcb
    exact absurd hcb.2 (by decide)
  imod hupd Dl Dc $$ HK HR with ⟨HK, HQ⟩
  imod Hclose $$ [Hk HK Hfk Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyK
    ileft
    iexists Dc, Dl
    iframe Hk HK Hfk Hregs Hct
  imodintro
  iframe Ho Hnc HQ

end cmtUpd

/-! ## The born store's `DataUI` handles (fresh path) -/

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
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (w0 : WalAbs),
    bornPinD γd γf ∗ ⌜gnAtB g γf ∧ noRecord w0 ∧ ¬ Skel.Model.walSyncedPos (walOf w0)⌝ ∗
    dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗ walBootPin γf w0)

instance dataInvB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName) :
    Persistent (dataInvB (G := G) c img eqD L γd) := by
  unfold dataInvB; infer_instance

/-- **The born store's pre-handover exclusive part** (`ImgR.PreD`): the store's crash token `dataTokB L g` and the
pending WAL-keep pin `walPinPend γf`, timeless (as `FreshSpecs.preT` requires). -/
def PreDB (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataTokB L g ∗ walPinPend γf)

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
snapshot directory handle (`snapDirInvH`), bound to `γd` via `bornPinD`. -/
def isDataStoreOB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName × GName × GName × GName),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗
    Robust.dataPinK g.γK x ∗
    snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmRunB γf x.2.2.2.1 (walLbF (P := skelP) walOf γf)))

/-- **The born open backend's rows, open token apart** (`backendRowsU`'s twin on `DataBorn`, parameterized by the
backend's `cmtInvKc` at `kbStageB c γf g.γb r` and tag `some i0`). -/
def backendRowsB (c : DataNU) (p : BackendPU GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (bkl : Loc) (i0 : Ino) (r : Option Nat) (γB : BNames) (be : Loc) (fin : Bool) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
      (Out : backend.Data → IProp GF) (gic gout γt : GName),
    bkl ↦□ bk ∗ ⌜d.γB = γB ∧ d.be = be ∧ bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
    bootBackendRows cfg bk γA cil d p.cl (Lk := Lk)
      (Hp := iprop(cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) i0
          (kbStageB c γf g.γb r) (kbStageIC c g.γb) Out gic gout γt ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    dataHalfKA cfg.DataDir' ∗
    (if fin then
      iprop(bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be
        (bootGo.withMemBkts D) (some i0) ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts)
     else
      iprop(backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D
        (some i0) ∗ backend.wbTok d.γB)))

/-- **The born store's open backend handle** (`DataUI.backendU`) at `Finalize`'s stage `fin`:
carries `dataStoreB`, code's view half at `BornPh.run`, the run pin `x`, `bootOpened g.γb`, the backend's `cmtInvKc`
at `kbStageB c γf g.γb x.2.2.1` (for `Finalize`'s credit-free `1 → 2` stage bump), the `Close` pieces `bkCloseU`
(with `bOpen γB 1`), and at `fin = false` the pre-`Finalize` rows `backendRowsB … false`. -/
def backendB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName × GName × GName × GName)
      (γB : BNames) (be : Loc) (P : BParams) (W Pk : IProp GF)
      (Out : backend.Data → IProp GF) (gic gout : GName),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗
    ghostVar g.γv (1 : Qp).half BornPh.run ∗
    Robust.dataPinK g.γK x ∗ bootOpened g.γb ∗
    cmtInvKc γB P W Pk x.2.1 (kbStageB c γf g.γb x.2.2.1) (kbStageIC c g.γb) Out gic gout x.1 ∗
    bkCloseU bkl γB ∗
    (if fin then iprop(emp) else backendRowsB c p cfg Lk Ir L γf g bkl x.2.1 x.2.2.1 γB be false))

/-- **The born store's post-`Finalize` backend rows** (`DataUI.finU`). -/
def finB (c : DataNU) (p : BackendPU GF) (L : GooseLocalGS GF) (γd : GName) (bkl : Loc) (be : Loc)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (i0 : Ino) (r : Option Nat) (γB : BNames),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ backendRowsB c p cfg Lk Ir L γf g bkl i0 r γB be true)

/-- **The born store's handover backend handle** (`DataUI.backendHoU`, returned once `NewServer` finishes its boot
commits and narrows stage `2 → 3` via `dataBorn_narrow`): carries `codeDFB`'s exact pieces (`dataStoreB`,
`ghostVar g.γv ½ .run`, `dataPinK g.γK x`, `bkHandleHoU bkl γB`) plus `bootClosed g.γb` (so `dataHandover` yields
`ImgR.dataCrash` directly from `dataStoreB_crashCore`). -/
def backendHoB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName × GName × GName × GName) (γB : BNames),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗
    ghostVar g.γv (1 : Qp).half BornPh.run ∗
    Robust.dataPinK g.γK x ∗ bkHandleHoU bkl γB ∗ bootClosed g.γb)

/-- **Pinned fresh-path allocation (`dataAllocB_pinned`)**: allocates `γd` bound to `γf` via `bornPinD`, returning
`dataAbsU γd ½ dd`, `dataInvB`, `PreDB`, `preFinB_U`, and code's initial view `ghostVar g.γv ½ (.rest none)`. -/
theorem dataAllocB_pinned (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (dd : DA) (Cl : List LogEntry) (w : WalAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hU : (skelK (GF := GF) c.γ.cl).armU Cl w dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ RestDBw c img eqD w L dd -∗ skelClb c.γ.cl Cl ={E}=∗
      ∃ γd : GName, dataAbsU (GF := GF) γd (1 : Qp).half dd ∗
        dataInvB c img eqD L γd ∗ PreDB L γd ∗ preFinB_U γd ∗
        (∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
          dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗
          ghostVar g.γv (1 : Qp).half (BornPh.rest none none)) := by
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
  imod dataOpenB_boot_pin c img eqD L E γd dd Cl [] (walLbF (P := skelP) walOf) w
      (fun j => Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))
      hfs hdf hImg (fun _ hj => by cases hj) (fun _ => hw)
      (fun γf j hj => by iintro #HB; iunfold walLbF; iright; iexists w; iframe HB; ipureintro; exact hj)
      hprov (fun _ h1 h2 => ⟨h1, h2⟩) $$ Hr Hcl Hd1
      with ⟨%γf, %g, %hgn, -, #Hbp, -, #HDS, Htok, Hcode, Hpf, Hpend⟩
  icases Hpf with (%hnn | Hpf)
  · exact absurd hw hnn
  iunfold CodeDB at Hcode
  icases Hcode with ⟨%g', #HDS', Hv⟩
  iunfold dataStoreB at HDS'
  icases HDS' with ⟨-, %hgn', -⟩
  have hg' : g' = g := gnAtB_agree hgn'.1 hgn
  subst g'
  imod Hpin $$ %γf with #Hbd
  imodintro
  iexists γd
  iframe Hd2
  isplitr
  · iunfold dataInvB; iexists γf, g, w; iframe Hbd HDS Hbp; ipureintro; exact ⟨hgn, hw, hnsp⟩
  isplitl [Htok Hpend]
  · iunfold PreDB; iexists γf, g; iframe Hbd Htok Hpend; ipureintro; exact hgn
  isplitl [Hpf]
  · iunfold preFinB_U; iexists γf, g; iframe Hbd Hpf; ipureintro; exact hgn
  · iexists γf, g; iframe Hbd HDS Hv; ipureintro; exact hgn

end handles

end Skel
end etcd_dist
end EtcdGrove
end Perennial
