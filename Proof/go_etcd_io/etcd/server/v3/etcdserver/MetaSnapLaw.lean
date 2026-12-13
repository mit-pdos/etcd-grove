/- Lean-first (no Rocq counterpart).

**`bootstrapBackend.metaSnap.law` from the real backend** (I-L, I-B; D67 lead 7, ledger 57772aee3a0, amendment 7b8931285ad). W02's `hMS`.

The law's conclusion `bootMetaAt` has three parts:
- `ReadTx()` returns the shared read transaction `b.readTx`, by the backend's `ReadTx` spec.
- The locked reads (`metaReadTx`). `RLock` takes the reader's slot `metaSlot` (`rdTok` and the share `rdOpen`) and
  holds the transaction (`mvcc.rtTok`). The two meta keys are read at the boot view's `hkc` loan (`rt_metaView`,
  `MetaViewBackend.lean`), the `storageVersion` key raw (`rt_svRangeP`). `RUnlock` gives the slot back.
- The unlocked reads by the batch lock's holder (`metaReader … (token γ.pend ∗ metaSlot)`). These are **not provable
  at today's batch-lock resource**, which gives the reader no `rtHeldBL`. They are the named input
  `bootstrapBackend.metaUnlocked.law` (moved, not discharged). Its producer is `rtBL_metaView`, once D67's 3c
  conclusion (`ulBL3c`, D67 lead 8) gives the batch lock's holder `rtHeldBL`.

`bootstrapBackend.metaSnap_of_unlocked` assembles the law from the callee specs and that input. Defs tier: a
theorem over specs, linked in `skel/RealWalkLinked.lean` (`X04.fresh_backend_exist`). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaViewBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage backend

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-L, I-B) **TEMPORARY (a gap, moved from `bootstrapBackend.metaSnap.law`): the unlocked meta reads of a
backend opened at the apply protocol's names.** These are the reads of the batch lock's holder without `RLock`
(`UnsafeConsistentIndex`'s `schema.UnsafeReadConsistentIndex(be.ReadTx())`, from the post-lock hook). Holding the
batch lock's token `γ.pend` with a reader's slot, the shared read transaction `rt` (`b.readTx`) reads the meta
keys at the boot view `bootView`.

The law takes the same names, premises and pass-through (`hkOwn`, `bFresh`) as `metaSnap.law`, and states only
the unlocked clause of its `bootMetaAt`, for every opened backend, at its read transaction.

**Why it is true of Go.** See `metaSnap.law`: while the protocol is in the boot window at these names, the batch
transaction's buffered meta keys are `π.m0`.

**Its producer** is `rtBL_metaView` (`MetaViewBackend.lean`), once the batch lock's resource gives its holder
`rtHeldBL`: D67's 3c conclusion (`ulBL3c`, D67 lead 8). Today's resource, `token γ.pend ∗ metaSlot`, does not. -/
abbrev bootstrapBackend.metaUnlocked.law : Prop :=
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
          □ ∀ rt : Loc, bF go!"readTx" b ↦□ rt -∗
            metaReader ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
              (⊤ \ ↑applyN) (bootView (γA.withPh π)) (fun _ => iprop(True))
              iprop(token (γA.withPh π).pend ∗ metaSlot γB P b))

/-- (I-L, I-B) **`bootstrapBackend.metaSnap.law`, from the real backend and the unlocked reads.** `ReadTx()`
returns `b.readTx`. Under `RLock`, at the reader's slot, the meta keys are read at the boot view's loan
(`rt_metaView`) and the `storageVersion` key raw (`rt_svRangeP`). `RUnlock` gives the slot back. The unlocked
reads are `metaUnlocked.law`'s. -/
theorem bootstrapBackend.metaSnap_of_unlocked
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hUL : bootstrapBackend.metaUnlocked.law (GF := GF)) :
    bootstrapBackend.metaSnap.law (GF := GF) := by
  intro cl γA Rw Lk
  iintro ⟨#Hinv, #Hepkg⟩
  ihave #HU := hUL cl γA Rw Lk $$ [$Hinv $Hepkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  have hci := Hp.1
  have hhkc : (γA.withPh π).ph.hkc = γB.hkc := Hp.2.2.2.2.2
  icases HU $$ %π %γB %P %D [] Hk Hf with ⟨Hk, Hf, HUb⟩
  · ipureintro; exact Hp
  iframe Hk Hf
  iintro %Ir' %Q' %W %b %Pr #Hb
  ihave #HUL := HUb $$ %Ir' %Q' %W %b %Pr Hb
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAt
  isplitr
  · ipureintro; rfl
  iunfold isMetaBackend
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #b⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT γB P W _ Pr b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  isplitr
  · iunfold metaReadTx
    iintro !> %Φ' !> HRT HΦ'
    iunfold metaSlot at HRT
    icases HRT with ⟨Hrd, Ho⟩
    wp_apply (hRL γB P W _ Pr b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
    iapply HΦ'
    iexists iprop(mvcc.rtTok γB P b rtx rv rdOpen ∗ True)
    isplitl [Hh Ho]
    · iunfold mvcc.rtTok; iframe
    isplitr
    · iunfold metaReader
      isplitr
      · iintro !>
        iapply rt_metaView hUR hID hName hSafe (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv rdOpen _ Prod.fst
          (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
      · iintro !>
        iapply rt_metaView hUR hID hName hSafe (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv rdOpen _ Prod.snd
          (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    isplitr
    · iintro !>
      iapply svRangeSpec_frame
      iapply rt_svRangeP hUR hID hName hSafe γB P hci W _ b rt rtx rv rdOpen Pr $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · iintro !> %Φ'' !> ⟨Ht, -⟩ HΦ''
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      wp_apply (hRU γB P W _ Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
      iapply HΦ''
      iunfold metaSlot
      iframe Hrd Ho
  · iapply HUL $$ %rt Hrtf

end laws

end EtcdGrove
end Perennial
