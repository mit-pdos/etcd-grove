/- Lean-first (no Rocq counterpart). I-B, I-L. **The first-start opener's certificate contract** (T3-open lead 4; ledger
2026-12-13, "`bootstrapBackend.spec`'s first-start certificate is the opener's lent-authority contract").

`bootOpenLaw` is what `bootstrapBackend`'s first open can feed a caller's certificate with, and what it needs back for
`storage.openPreR`: fed with the names it allocates before `OpenBackend` (`γA`, the boot backend's physical names `π0`,
the store registration `gx`, the hooks `bh`/`ci`/`lgh`), the facts it holds of them (the hooks' resources, the apply
invariant, the trivial hooks contract it proves from its callees), it returns an existential hook certificate `Hk` with
the hooks' contract at the caller's lock resource `Pr`, the certificate wand that **borrows** the lock floor's authority
`srvLockQ π0.q π0.m0.1` (the one `snap_create` then takes) and returns it with the commit invariant's private row and
law (`kbIcMR`), and the seeding of `Pr` from the lock's counter half. The server's instance is agy-1's `openCertB` with
`srvFloor_seed` (`m1/OpenCertLaw.lean`); the old law `bootIcLaw` gives it at `Pr := True`, `Hk := True`
(`bootOpenLaw_of_bootIcLaw`). `bootstrapBackend.spec`'s first-start premise; `bootIcLaw` (the restart arm's, and the old
first-start one) lives here too, so that the spec imports both. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The certificate law a backend open in the mode `md` needs, at the server's resources** (`openPre`'s
fresh-names update gives `kbIcM … md`): at every apply protocol `γA`, future physical names `π`, backend names `γB`,
store registration `gx` and caller's row `Ir'` (the names the arm allocates), the client law at the server's batch
lock (#50 7436498119, option (A): an explicit hypothesis of the crash-mode arm). `emp` in plain mode. (d6 4a′) At the
caller's index-indexed row `Q` (default `True`), a parameter, not a `∀`: a law that reads the row's authority holds
only at its own `Q`. -/
def bootIcLaw (cl : Cluster) (P : backend.BParams) (md : backend.BMode HasLC.hasLC GF)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π : ApplyPhys) (γB : backend.BNames) (gx : GName) (Ir' : backend.BNames → IProp GF),
    backend.kbIcM P (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir' γB) (Q γB))) md γB)

/-- I-L. The server's batch-lock resource at the boot backend's names (`bootstrapBackend`'s `Pk`). -/
abbrev bootOpenPk (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (γB : BNames) : IProp GF :=
  batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB))

/-- I-B, I-L. **The first-start opener's certificate contract** (see the file header), in the open's mode `md`, at
the opened data `D`, the caller's link `Lk`, row `Ir`, indexed row `Q`, lock resource `Pr` (a function of the
post-swap apply names) and requirement `HkOk` on the hook certificate it selects. -/
def bootOpenLaw (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP cl γA.reg γA.dn) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh) ={⊤}=∗
    ∃ Hk : BNames → Data → IProp GF, ⌜HkOk Hk⌝ ∗
      hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (i0 : Fs.Ino) (γB : BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (md.at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : BNames, monoNatAuthOwn π0.ls (1 : Qp).half 0 -∗ Pr (γA.withPh (futPhys π0 γB)) (rbData P D)))

instance bootOpenLaw_persistent (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    Persistent (bootOpenLaw (GF := GF) cl P md D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLaw; infer_instance

/-- I-B. **The old certificate law gives the contract at the trivial lock resource and certificate**: the hook
certificate `True`, the given hooks' contract, the private row from `kbIcM` (`kbIcM_R`), the authority returned
untouched. Old callers only: the direction old ⇒ new. -/
theorem bootOpenLaw_of_bootIcLaw (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) :
    □ (∀ i0 : Fs.Ino, bootIcLaw cl P (md.at i0) Q) ⊢
      bootOpenLaw (GF := GF) cl P md D Lk Ir Q (fun _ _ => iprop(True))
        (fun Hk => Hk = fun _ _ => iprop(True)) := by
  iintro #Hl
  iunfold bootOpenLaw
  iintro !> %γA %π0 %gx %bh %ci %lgh %_ _ _ _ _ _ _ _ _ #Hh
  imodintro
  iexists (fun _ _ => iprop(True))
  isplitr
  · ipureintro; rfl
  iframe Hh
  isplitr
  · iintro !> %i0 %γB Hq
    imodintro
    iframe Hq
    ihave Hl0 := Hl $$ %i0
    iunfold bootIcLaw at Hl0
    ihave Hk := Hl0 $$ %γA %π0 %γB %gx %Ir
    iapply kbIcM_R $$ Hk
  iintro !> %γB _
  itrivial

/-- I-B, I-L. **The restart opener's certificate contract** (single mode `md`, at any opened stored index `π0.m0.1`):
`bootOpenLaw` with the lock's counter half seeded at `uint.nat π0.m0.1` (matching `lsOwn_alloc (uint.nat π0.m0.1)` and
`consLk`'s boot part `lsOwn π0`). At `π0.m0.1 = 0` it coincides with `bootOpenLaw`. -/
def bootOpenLawR (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP cl γA.reg γA.dn) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh) ={⊤}=∗
    ∃ Hk : BNames → Data → IProp GF, ⌜HkOk Hk⌝ ∗
      hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (i0 : Fs.Ino) (γB : BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (md.at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (rbData P D)))

instance bootOpenLawR_persistent (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    Persistent (bootOpenLawR (GF := GF) cl P md D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawR; infer_instance

/-- I-B. The old certificate law `bootIcLaw` gives `bootOpenLawR` at `Pr := True`, `HkOk := (· = True)`. -/
theorem bootOpenLawR_of_bootIcLaw (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) :
    □ (∀ i0 : Fs.Ino, bootIcLaw cl P (md.at i0) Q) ⊢
      bootOpenLawR (GF := GF) cl P md D Lk Ir Q (fun _ _ => iprop(True))
        (fun Hk => Hk = fun _ _ => iprop(True)) := by
  iintro #Hl
  iunfold bootOpenLawR
  iintro !> %γA %π0 %gx %bh %ci %lgh %_ _ _ _ _ _ _ _ _ #Hh
  imodintro
  iexists (fun _ _ => iprop(True))
  isplitr
  · ipureintro; rfl
  iframe Hh
  isplitr
  · iintro !> %i0 %γB Hq
    imodintro
    iframe Hq
    ihave Hl0 := Hl $$ %i0
    iunfold bootIcLaw at Hl0
    ihave Hk := Hl0 $$ %γA %π0 %γB %gx %Ir
    iapply kbIcM_R $$ Hk
  iintro !> %γB _
  itrivial

/-- I-B, I-L. **The snapshot opener's certificate contract** (mode family `bm : Fs.Ino → BModeF`, for
`OpenSnapshotBackend` / `RecoverSnapshotBackend`): chooses one `Hk` independent of the renamed inode `is`, and supplies
`kbIcMR` at every `(is, i0, γB)`. -/
def bootOpenLawRF (cl : Cluster) (P : BParams) (bm : Fs.Ino → BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP cl γA.reg γA.dn) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh) ={⊤}=∗
    ∃ Hk : BNames → Data → IProp GF, ⌜HkOk Hk⌝ ∗
      hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (is i0 : Fs.Ino) (γB : BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) ((bm is).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (rbData P D)))

instance bootOpenLawRF_persistent (cl : Cluster) (P : BParams) (bm : Fs.Ino → BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    Persistent (bootOpenLawRF (GF := GF) cl P bm D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawRF; infer_instance

/-- I-B. The old certificate law `bootIcLaw` gives `bootOpenLawRF` at `Pr := True`, `HkOk := (· = True)`. -/
theorem bootOpenLawRF_of_bootIcLaw (cl : Cluster) (P : BParams) (bm : Fs.Ino → BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) :
    □ (∀ (is i0 : Fs.Ino), bootIcLaw cl P ((bm is).at i0) Q) ⊢
      bootOpenLawRF (GF := GF) cl P bm D Lk Ir Q (fun _ _ => iprop(True))
        (fun Hk => Hk = fun _ _ => iprop(True)) := by
  iintro #Hl
  iunfold bootOpenLawRF
  iintro !> %γA %π0 %gx %bh %ci %lgh %_ _ _ _ _ _ _ _ _ #Hh
  imodintro
  iexists (fun _ _ => iprop(True))
  isplitr
  · ipureintro; rfl
  iframe Hh
  isplitr
  · iintro !> %is %i0 %γB Hq
    imodintro
    iframe Hq
    ihave Hl0 := Hl $$ %is %i0
    iunfold bootIcLaw at Hl0
    ihave Hk := Hl0 $$ %γA %π0 %γB %gx %Ir
    iapply kbIcM_R $$ Hk
  iintro !> %γB _
  itrivial

/-- I-B. `bootOpenLawRF` is covariant in `HkOk`. -/
theorem bootOpenLawRF_weaken_HkOk (cl : Cluster) (P : BParams) (bm : Fs.Ino → BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    {HkOk HkOk' : (BNames → Data → IProp GF) → Prop} (h : ∀ Hk, HkOk Hk → HkOk' Hk) :
    bootOpenLawRF (GF := GF) cl P bm D Lk Ir Q Pr HkOk ⊢
      bootOpenLawRF cl P bm D Lk Ir Q Pr HkOk' := by
  iintro #Hl
  iunfold bootOpenLawRF at Hl
  iunfold bootOpenLawRF
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv #Hh
  imod Hl $$ %γA %π0 %gx %bh %ci %lgh %hm Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hh
    with ⟨%Hk, %hHk, #HhkR, #Hcert, #Hseed⟩
  imodintro
  iexists Hk
  iframe HhkR Hcert Hseed
  ipureintro; exact h Hk hHk

/-- I-B, I-L. **Parameterized restart opener's certificate contract** (`md : ApplyNames → ApplyPhys → BModeF`):
like `bootOpenLawR`, except the crash mode `md γA π0` may depend on the freshly allocated apply protocol `γA`
and future physical names `π0` (e.g., pending-guard mode carrying `dghostVar π0.wr 1 false ∨ ∃ πs, … ∗ ghostVar γA.cur q πs`). -/
def bootOpenLawRP (cl : Cluster) (P : BParams) (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP cl γA.reg γA.dn) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh) ={⊤}=∗
    ∃ Hk : BNames → Data → IProp GF, ⌜HkOk Hk⌝ ∗
      hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (i0 : Fs.Ino) (γB : BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) ((md γA π0).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (rbData P D)))

instance bootOpenLawRP_persistent (cl : Cluster) (P : BParams)
    (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    Persistent (bootOpenLawRP (GF := GF) cl P md D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawRP; infer_instance

/-- I-B, I-L. **Parameterized snapshot opener's certificate contract** (`bm : ApplyNames → ApplyPhys → Fs.Ino → BModeF`):
like `bootOpenLawRF`, allowing the recovery mode family to depend on `(γA, π0)`. -/
def bootOpenLawRFP (cl : Cluster) (P : BParams) (bm : ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF)
    (D : Data) (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP cl γA.reg γA.dn) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh) ={⊤}=∗
    ∃ Hk : BNames → Data → IProp GF, ⌜HkOk Hk⌝ ∗
      hooksOk P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (is i0 : Fs.Ino) (γB : BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR P (fun _ => mvcc.api.mvccW gx) (bootOpenPk cl γA π0 P Ir Q) ((bm γA π0 is).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (rbData P D)))

instance bootOpenLawRFP_persistent (cl : Cluster) (P : BParams)
    (bm : ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    Persistent (bootOpenLawRFP (GF := GF) cl P bm D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawRFP; infer_instance

theorem bootOpenLawRP_of_bootOpenLawR (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    bootOpenLawR (GF := GF) cl P md D Lk Ir Q Pr HkOk ⊢
      bootOpenLawRP cl P (fun _ _ => md) D Lk Ir Q Pr HkOk := .rfl

theorem bootOpenLawRFP_of_RP (cl : Cluster) (P : BParams)
    (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF) (D : Data) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (HkOk : (BNames → Data → IProp GF) → Prop) :
    bootOpenLawRP (GF := GF) cl P md D Lk Ir Q Pr HkOk ⊢
      bootOpenLawRFP cl P (fun γA π0 _ => md γA π0) D Lk Ir Q Pr HkOk := by
  iintro #Hl
  iunfold bootOpenLawRP at Hl
  iunfold bootOpenLawRFP
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv #Hh
  imod Hl $$ %γA %π0 %gx %bh %ci %lgh %hm Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hh
    with ⟨%Hk, %hHk, #HhkR, #Hcert, #Hseed⟩
  imodintro
  iexists Hk
  isplitr; · ipureintro; exact hHk
  iframe HhkR Hseed
  iintro !> %_ %i0 %γB Hq
  iapply Hcert $$ %i0 %γB Hq

end law

end EtcdGrove
end Perennial
