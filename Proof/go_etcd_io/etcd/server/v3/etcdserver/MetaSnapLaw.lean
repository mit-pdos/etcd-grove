/- Lean-first (no Rocq counterpart).

**`bootstrapBackend.metaSnap.law` from the real backend** (I-L, I-B; D67 lead 7, ledger 57772aee3a0, amendment 7b8931285ad). W02's `hMS`.

The law's conclusion `bootMetaAt` has three parts:
- `ReadTx()` returns the shared read transaction `b.readTx`, by the backend's `ReadTx` spec.
- The locked reads (`metaReadTx`). `RLock` takes the reader's slot `metaSlot` (`rdTok` and the share `rdOpen`) and
  holds the transaction (`mvcc.rtTok`). The two meta keys are read at the boot view's `hkc` loan (`rt_metaView`,
  `MetaViewBackend.lean`), the `storageVersion` key raw (`rt_svRangeP`). `RUnlock` gives the slot back.
- The unlocked reads by the batch lock's holder (`metaReader … (metaBL γ …)`). At `γ.rd = true` (D67 3c) `metaBL` lends
  the holder's read `rtHeldBL`, and the reads are `rtBL_metaView`'s (`metaReader_rdTrue`). At `γ.rd = false` it lends
  no read and they are not provable, so the theorem is the law at the mode `true`, `metaSnap.lawAt true`.

`bootstrapBackend.metaSnap_rdTrue` proves it from the callee specs (D67 lead 11; until then the unlocked reads were
the named input `bootstrapBackend.metaUnlocked.law`, W02's `hUL`). Defs tier: a theorem over specs, linked in
`skel/RealWalkLinked.lean` (`X04.fresh_backend_exist`). -/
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

/-- (I-R; D67 lead 11) **A meta range read with an equivalent token**: the read holding `T'` is one holding `T`
when the two are interchangeable (the token is given back with the result). -/
theorem metaRangeSpec_tokIff (r : GoInterfaceOk) (kn : GoString) (sel : MetaCI → w64) (E : CoPset)
    (V : MetaCI → IProp GF) (T T' : IProp GF) (h1 : T ⊢ T') (h2 : T' ⊢ T) :
    metaRangeSpec r kn sel E V (fun _ => iprop(True)) T' ⊢
      metaRangeSpec r kn sel E V (fun _ => iprop(True)) T := by
  iintro Hr
  iunfold metaRangeSpec at Hr
  iunfold metaRangeSpec
  iintro %b %key %Φ #HM #Hk HT HAU
  ihave HT' := h1 $$ HT
  iapply Hr $$ %b %key %Φ HM Hk HT'
  iunfold readAU at HAU
  iunfold readAU
  imod HAU with ⟨%m, Hv, Hcl⟩
  imodintro
  iexists m
  iframe Hv
  iintro Hv
  imod Hcl $$ Hv with HΨ
  imodintro
  iintro %ks %vs ⟨#Hvals, HT'⟩
  iapply HΨ $$ %ks %vs
  isplitr [HT']
  · have hm : iprop(iprop(True) ∗ T) ⊢ iprop(iprop(True) ∗ T') ∗ (iprop(iprop(True) ∗ T') -∗ iprop(iprop(True) ∗ T)) := by
      iintro ⟨-, HT⟩
      isplitl [HT]
      · isplitr
        · itrivial
        · iapply h1 $$ HT
      · iintro ⟨-, HT'⟩
        isplitr
        · itrivial
        · iapply h2 $$ HT'
    iapply (metaValsA_mono _ _ vs (sel m) hm) $$ Hvals
  · iapply h2 $$ HT'

/-- (I-R; D67 lead 11) **The unlocked meta reads at `γ.rd = true`**: the batch lock holder's resource `metaBL` is
its token, a reader slot and its lent read `rtHeldBL` (`rdHeld_true`), and the reads of the two meta keys holding it
are `rtBL_metaView`'s, at the boot view's loan. -/
theorem metaReader_rdTrue (hURB : backend.readTx.UnsafeRange.specBL (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (hrd : γ.rd = true) (γB : backend.BNames) (P : backend.BParams) (hci : ciKeys P)
    (hhkc : γ.ph.hkc = γB.hkc) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (b rt rtx : Loc) (rv : backend.RView) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaReader ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (⊤ \ ↑applyN) (bootView γ) (fun _ => iprop(True)) (metaBL γ γB P b rtx rv) := by
  iintro ⟨#Hbpkg, #Hschpkg, #Hb, #Hrtf⟩
  have h1 : metaBL (GF := GF) γ γB P b rtx rv ⊢
      iprop(backend.rtHeldBL γB P b rtx rv ∗ iprop(token γ.pend ∗ metaSlot γB P b)) := by
    unfold metaBL
    rw [rdHeld_true _ _ _ _ _ _ hrd]
    iintro ⟨Ht, Hs, Hh⟩
    isplitl [Hh]
    · iexact Hh
    · iframe Ht Hs
  have h2 : iprop(backend.rtHeldBL γB P b rtx rv ∗ iprop(token γ.pend ∗ metaSlot γB P b)) ⊢
      metaBL (GF := GF) γ γB P b rtx rv := by
    unfold metaBL
    rw [rdHeld_true _ _ _ _ _ _ hrd]
    iintro ⟨Hh, Ht, Hs⟩
    iframe Ht Hs Hh
  iunfold metaReader
  isplitr
  · iintro !>
    iapply metaRangeSpec_tokIff _ _ _ _ _ _ _ h1 h2
    iapply rtBL_metaView hURB hID hName hSafe γ γB P hci hhkc W _ Pr b rt rtx rv _ Prod.fst
      (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(token γ.pend ∗ metaSlot γB P b)
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · iintro !>
    iapply metaRangeSpec_tokIff _ _ _ _ _ _ _ h1 h2
    iapply rtBL_metaView hURB hID hName hSafe γ γB P hci hhkc W _ Pr b rt rtx rv _ Prod.snd
      (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(token γ.pend ∗ metaSlot γB P b)
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]

/-- (I-L, I-B, I-R; D67 leads 7 and 11) **`bootstrapBackend.metaSnap.law` at the mode `rd = true`, from the real
backend.** `ReadTx()` returns `b.readTx`. Under `RLock`, at the reader's slot, the meta keys are read at the boot
view's loan (`rt_metaView`) and the `storageVersion` key raw (`rt_svRangeP`); `RUnlock` gives the slot back. The
unlocked reads hold the batch lock holder's lent read (`metaBL` at `γ.rd = true`), and are `rtBL_metaView`'s
(`metaReader_rdTrue`). Until D67 lead 11 the unlocked reads were the named input `bootstrapBackend.metaUnlocked.law`
(W02's `hUL`), not provable at the earlier batch-lock resource `token γ.pend ∗ metaSlot`, which lends no read. -/
theorem bootstrapBackend.metaSnap_rdTrue
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hURB : backend.readTx.UnsafeRange.specBL (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.metaSnap.lawAt (GF := GF) true := by
  intro cl γA Rw Lk hrd
  iintro ⟨#Hinv, #Hepkg⟩
  iintro !> %π %γB %P %D %Hp Hk Hf
  have hci := Hp.1
  have hhkc : (γA.withPh π).ph.hkc = γB.hkc := Hp.2.2.2.2.2
  have hrdπ : (γA.withPh π).rd = true := hrd
  iframe Hk Hf
  iintro %Ir' %Q' %W %b %Pr #Hb
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAt
  isplitr
  · ipureintro; rfl
  iintro !> %rtxL %rvL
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
  · iapply metaReader_rdTrue hURB hID hName hSafe (γA.withPh π) hrdπ γB P hci hhkc W _ Pr b rt rtxL rvL
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]

end laws

end EtcdGrove
end Perennial
