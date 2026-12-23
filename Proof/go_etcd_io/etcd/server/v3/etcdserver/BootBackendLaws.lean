/-
**`bootstrapBackend`'s two laws** (claim #34 step 4, 2026-11-25: moved here from
`bootstrapBackend.lean`, a proof module no spec may import, so that the server's link can name them as
specs, `Spec/.../etcdserver/bootstrapBackend{ExistFree,MetaSnap}.lean`). Definitions, and the meta law's form
as the server carries it (`bootstrapBackend.metaSnap.rows`). Lean-first.
-/
module

-- (hNS H7, N4) the spec's vocabulary, not the spec: `bootstrapBackend.spec`'s module imports `BootKB`, which imports this
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendR
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **TEMPORARY (a gap): `fileutil.Exist` of a free name answers `false`** (`bootstrap.go:260`).
True of Go: `os.Stat` of a name naming nothing fails (`ENOENT`), so `Exist` returns `false`. Not
taken from `Exist.spec` here: that spec is stated at the file extension's instances (section
variables), the free name's claim at the program's (`backend.onFs`); the proof is `Exist.spec` with
`os.Stat.wp_proofAbsentS` at `theFs`'s instances (`fileFreeF`'s claim is `wp_absentS`'s premise). -/
abbrev bootstrapBackend.existFree.law : Prop :=
  ∀ (p : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      backend.fileFree p }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #p))
  {{ RET #false; backend.fileFree p }}

/-- **TEMPORARY (a gap): `fileutil.Exist` of the backend's name at a restart** (`bootstrap.go:256`; bootstrap
restart S4-A, 2026-12-02, for the canonical `bootstrapBackend`'s restart arm): on a name that holds the
database `D` (`backend.fileHolds`: a file holding `D`, or no file and `D = ∅`, bbolt's `nameHolds`) `Exist`
answers some `b`, and `false` only when there is no file, so `D = ∅`. True of Go: `Exist` is
`os.Stat(name)`'s success (`client/pkg/fileutil/fileutil.go`); on a name of the program's own directory
(`fileHoldsF`'s claim: the whole claim on the name, a share of the directory's path and call permission),
`stat` succeeds on the file, and fails only with `ENOENT` when there is none. Not taken from `Exist.spec`
for `existFree.law`'s reason (that spec is stated at the file extension's instances, the claim at the
program's): the proof is `Exist.spec` with `os.Stat`'s specs at `theFs`'s instances, case by case on
`nameHolds`. -/
abbrev bootstrapBackend.existHolds.law : Prop :=
  ∀ (p : GoString) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      backend.fileHolds p D }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #p))
  {{ (b : Bool), RET #b; backend.fileHolds p D ∗ ⌜b = false → D = ∅⌝ }}

/-- **TEMPORARY (a gap): the meta reads of a backend opened at the apply protocol's names**
(`bootOk`'s `#HmetaSnap`, the trusted J8a-4 premise `notes/decisions.md` approved: "a sound trusted
premise at the open"), at any names `γA` whose protocol invariant is allocated (any image row `Rw`).
`bootstrapBackend.spec` states its consequence in its post (`bootBackendRows`'s `#HmetaSnap`, through
`bootstrapBackend.metaSnap.rows`), so its proof must make it; no callee's spec gives it (the real backend's
`ReadTx` is not proved to meet `metaReadTx`). (keepfix (c), S2: at the cluster `cl`, the lock resource
`metaTMR cl π`, and the raft-term key the one opened with.)

The conclusion (2026-12-02, one law for the first start and the restart: until then `applyMetaAt` at the
read view `readView`, and a twin law `bootstrapBackend.metaBoot.law` at the boot view for the restart) is
`bootMetaAt`: every read of the opened backend's meta keys (`ReadTx`'s, under `RLock` with a reader slot;
the unlocked `UnsafeConsistentIndex` reads, under the batch lock with its token `γ.pend`) made while the
protocol is in the boot window at the backend's names (`bootView`: nothing in flight, `ci` 0 or the loaded
index `π.m0.1`, the names current) returns the meta keys the backend was opened with, `π.m0`.
`bootMetaAt_gate` (`BootMetaView.lean`) reads it at the pure view of `π.m0`, for the restart's callees.

**Why it is true of Go.** The backend was opened holding the meta keys `π.m0` (`metaIs D π.m0`). From the
open until the protocol leaves the window at these names, the only writers of the two meta keys are the
commits' hooks (`OnPreCommitUnsafe` → `UnsafeSave`), which store `ci`'s pair: while `ci` is 0 they store
nothing (`UnsafeSave` of index 0), and once it is loaded (`ConsistentIndex`'s slow path, from these keys) it
is `π.m0` again (`metaAfterSave` of the same pair is the pair); a reset of `ci` to 0 (`recoverSnapshot`'s
same-backend `ci.SetBackend`) brings back the first case. The apply thread, the only other writer of `ci`,
leaves the window at its first step (`hook_set_au`, `ci_advance_au`), and a swap to another backend
(`ci_swap_au`) changes the names, so no read at `bootView` of these names follows either. So both the
backend's committed keys (`ReadTx`) and the batch transaction's buffered ones (the unlocked reads) are
`π.m0`. Not provable from the backend's proved model, which says nothing of what `ReadTx` reads of the
hook's keys (`CindexBackend.lean`), nor from the protocol's invariant, which keeps only bounds of the
stored index, not this history. (D67 lead 7, ledger 7b8931285ad) Beside the invariant, the package facts
`isPkgInit etcdserver`, which the reads' callee specs need. (T3-open lead 4, 2026-12-13) At every batch-lock resource `Pr` of the
opened backend's `isBackend`: the argument never reads it. (D67 lead 6, ledger 2eac123972d) At names whose committed
hook keys' name is the backend's (`π.hkc = γB.hkc`, `rfl` at every open at `futPhys`): the boot view's loan of the
protocol's half is the client's half of the opened backend's (`MetaViewBackend.lean`). -/
abbrev bootstrapBackend.metaSnap.law : Prop :=
  ∀ (cl : Cluster) (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF),
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc)
          (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b Pr -∗
          bootMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

/-- (I-R; D67 lead 11) **`bootstrapBackend.metaSnap.law` at one meta-read mode `rd`**: at the names whose mode is
`rd` (`γA.rd = rd`, `consInv_alloc`'s). A boot at the mode `rd` uses only this instance. At `rd = true` it is proved
from the real backend (`bootstrapBackend.metaSnap_rdTrue`, `MetaSnapLaw.lean`: its unlocked reads are the batch lock
holder's lent read, `rtBL_metaView`); at `rd = false` the unlocked reads hold no read (`metaBL`'s `rdHeld` is `emp`)
and it stays the open input `metaSnap.law`. -/
abbrev bootstrapBackend.metaSnap.lawAt (rd : Bool) : Prop :=
  ∀ (cl : Cluster) (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF), γA.rd = rd →
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc)
          (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b Pr -∗
          bootMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

/-- The law at every mode is the law at each. -/
theorem bootstrapBackend.metaSnap.lawAt_of_law (h : bootstrapBackend.metaSnap.law (GF := GF)) (rd : Bool) :
    bootstrapBackend.metaSnap.lawAt (GF := GF) rd :=
  fun cl γA Rw Lk _ => h cl γA Rw Lk

/-- (I-R; D67 lead 11) `metaSnap.rows` from the law at the names' mode. -/
theorem bootstrapBackend.metaSnap.rowsAt {rd : Bool} (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) rd) (cl : Cluster)
    (γA : ApplyNames) (hrd : γA.rd = rd) (Lk : TLink GF := TLink.triv)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b Pr -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) := by
  iintro ⟨#Hinv, #Hpkg⟩
  ihave #H := hMS cl γA TRow.triv Lk hrd $$ [$Hinv $Hpkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  icases H $$ %π %γB %P %D %Hp Hk Hf with ⟨Hk, Hf, HW⟩
  iframe Hk Hf
  iintro %Ir' %Q' %W %b Hb Hsl
  iapply applyMetaAt_of_boot
  iframe Hsl
  iapply HW $$ %Ir' %Q' %W %b %Pr Hb

/-- **The law as the server carries it** (`bootOk`'s and `bootBackendRows`'s `#HmetaSnap`, `srvMetaSnap cl γ`
in `InvRunRes.lean`): at the trivial image row, the meta reads with a reader slot the caller pays
(`applyMetaAt`, `applyMetaAt_of_boot`). -/
theorem bootstrapBackend.metaSnap.rows (hMS : bootstrapBackend.metaSnap.law (GF := GF)) (cl : Cluster)
    (γA : ApplyNames) (Lk : TLink GF := TLink.triv)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b Pr -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) := by
  iintro ⟨#Hinv, #Hpkg⟩
  ihave #H := hMS cl γA TRow.triv Lk $$ [$Hinv $Hpkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  icases H $$ %π %γB %P %D %Hp Hk Hf with ⟨Hk, Hf, HW⟩
  iframe Hk Hf
  iintro %Ir' %Q' %W %b Hb Hsl
  iapply applyMetaAt_of_boot
  iframe Hsl
  iapply HW $$ %Ir' %Q' %W %b %Pr Hb

end laws

end EtcdGrove
end Perennial
