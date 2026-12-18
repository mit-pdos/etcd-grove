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
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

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
    (b rt rtx : Loc) (nm : backend.DBNames) (rv : backend.RView) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaReader ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (⊤ \ ↑applyN) (bootView γ) (fun _ => iprop(True)) (metaBL γ γB P b rtx nm rv) := by
  iintro ⟨#Hbpkg, #Hschpkg, #Hb, #Hrtf⟩
  have h1 : metaBL (GF := GF) γ γB P b rtx nm rv ⊢
      iprop(backend.rtHeldBLN γB P b rtx nm rv ∗ iprop(token γ.pend ∗ metaSlot γB P b)) := by
    unfold metaBL
    rw [rdHeld_true _ _ _ _ _ _ _ hrd]
    iintro ⟨Ht, Hs, Hh⟩
    isplitl [Hh]
    · iexact Hh
    · iframe Ht Hs
  have h2 : iprop(backend.rtHeldBLN γB P b rtx nm rv ∗ iprop(token γ.pend ∗ metaSlot γB P b)) ⊢
      metaBL (GF := GF) γ γB P b rtx nm rv := by
    unfold metaBL
    rw [rdHeld_true _ _ _ _ _ _ _ hrd]
    iintro ⟨Hh, Ht, Hs⟩
    iframe Ht Hs Hh
  iunfold metaReader
  isplitr
  · iintro !>
    iapply metaRangeSpec_tokIff _ _ _ _ _ _ _ h1 h2
    iapply rtBL_metaView hURB hID hName hSafe γ γB P hci hhkc W _ Pr b rt rtx (nm := nm) rv _ Prod.fst
      (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(token γ.pend ∗ metaSlot γB P b)
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · iintro !>
    iapply metaRangeSpec_tokIff _ _ _ _ _ _ _ h1 h2
    iapply rtBL_metaView hURB hID hName hSafe γ γB P hci hhkc W _ Pr b rt rtx (nm := nm) rv _ Prod.snd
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
  iintro !> %rtxL %nmL %rvL
  iunfold isMetaBackend
  iexists #b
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
    iunfold backend.rtHeld at Hh
    icases Hh with ⟨%nm, Hh⟩
    iapply HΦ'
    iexists iprop(mvcc.rtTok γB P b rtx nm rv rdOpen ∗ True)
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
      ihave Hh := backend.rtHeld_intro γB P b rtx rv $$ Hh
      wp_apply (hRU γB P W _ Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
      iapply HΦ''
      iunfold metaSlot
      iframe Hrd Ho
  isplitr
  · iapply metaReader_rdTrue hURB hID hName hSafe (γA.withPh π) hrdπ γB P hci hhkc W _ Pr b rt rtxL nmL rvL
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · ipureintro; rfl

/-! ### Guarded meta-snap law (`isBackendG`) -/

/-- Guarded twin of `bootstrapBackend.metaSnap.lawAt` accepting `backend.isBackendG G` at any guard `G`. -/
abbrev bootstrapBackend.metaSnap.lawAtG (rd : Bool) : Prop :=
  ∀ (cl : Cluster) (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF), γA.rd = rd →
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (G : backend.Data → IProp GF) (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc)
          (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackendG G γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b Pr -∗
          bootMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

theorem bootstrapBackend.metaSnap.lawAt_of_lawAtG {rd : Bool}
    (hMS : bootstrapBackend.metaSnap.lawAtG (GF := GF) rd) :
    bootstrapBackend.metaSnap.lawAt (GF := GF) rd := by
  intro cl γA Rw Lk hrd
  iintro ⟨#Hinv, #Hpkg⟩
  ihave #H := hMS cl γA Rw Lk hrd $$ [$Hinv $Hpkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  icases H $$ %π %γB %P %D %Hp Hk Hf with ⟨Hk, Hf, HW⟩
  iframe Hk Hf
  iintro %Ir' %Q' %W %b %Pr #Hb
  iapply HW $$ %(fun _ => iprop(True)) %Ir' %Q' %W %b %Pr
  iapply backend.isBackendG_of_true $$ Hb

theorem bootstrapBackend.metaSnap.rowsAtG {rd : Bool}
    (hMS : bootstrapBackend.metaSnap.lawAtG (GF := GF) rd) (cl : Cluster)
    (γA : ApplyNames) (hrd : γA.rd = rd) (Lk : TLink GF := TLink.triv)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (G : backend.Data → IProp GF) (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackendG G γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b Pr -∗
          metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) := by
  iintro ⟨#Hinv, #Hpkg⟩
  ihave #H := hMS cl γA TRow.triv Lk hrd $$ [$Hinv $Hpkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  icases H $$ %π %γB %P %D %Hp Hk Hf with ⟨Hk, Hf, HW⟩
  iframe Hk Hf
  iintro %G %Ir' %Q' %W %b Hb Hsl
  iapply applyMetaAt_of_boot
  iframe Hsl
  iapply HW $$ %G %Ir' %Q' %W %b %Pr Hb

private theorem rtUR_heldG (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString)
    (dk de : DFrac) (limit : w64) (h1 : endKey = slice.nil ↔ eb = [])
    (h2 : sint.Z (rangeLimit eb limit) ≤ 1 ∨ bi.safe = true) (h3 : P.has bi)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG G γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeldN γ P b rtx nm rv ∗ bOpen γ qo ∗
        isBucket bk bi ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
      (App (App (App (App (Val (rt @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty @!! go!"UnsafeRange"))
        (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
    {{ (keys vals : GoSlice), RET (PairV #keys #vals); rtHeldN γ P b rtx nm rv ∗ bOpen γ qo ∗
        key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗ kvsOutRd nm rtx keys vals (rtRange rv bi kb eb limit) }} := by
  have h := hUR G γ P W Pk Pr b rt rtx (nm := nm) rv sync.rfrac.half bk bi key endKey kb eb dk de limit h1 h2 h3
  rw [← rtHeldN_eq] at h
  iintro %Φ ⟨#Hpkg, #Hb, #Hrt, Hh, Ho, #Hbk, Hk, He⟩ HΦ
  iapply h $$ %Φ [Hh Hk He]
  · iframe Hh Hk He; iframe #
  inext
  iintro %keys %vals ⟨Hh, Hk, He, Hout⟩
  iapply HΦ
  iframe Hh Ho Hk He Hout

private theorem rt_metaViewG (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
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
  wp_apply (rtUR_heldG hUR G γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil kn []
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
    · unfold metaValsA; rw [if_pos rfl]; iexact Hvs
    · iunfold mvcc.rtTok; iframe
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs kn (u64Be (sel m)) $$ Hout with ⟨%ksl, %vsl, -, -, #Hvs, #Hrv1⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh Ho HFr]
    · unfold metaValsA
      rw [if_neg h0]
      iexists vsl
      iframe Hvs
      imodintro
      imodintro
      iintro ⟨HA, Ht, HFr⟩
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read γB P b rtx rv qo vsl (u64Be (sel m)) $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hback⟩
      iexists dq
      iframe Hs
      iintro Hs
      icases Hback $$ Hs with ⟨Hh, Ho⟩
      iframe HA HFr
      iunfold mvcc.rtTok
      iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

private theorem rt_svRangePG (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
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
  wp_apply (rtUR_heldG hUR G γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil
      go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes [] DFrac.discard DFrac.discard (W64 1) (by simp) (Or.inl (by simp [rangeLimit]))
      hci.1 Pr) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes (W64 1) hci.1 HrW]
  cases hvo : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes with
  | none =>
    dsimp only
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hh Ho]
    · unfold svValsA
      iexists []
      iframe Hv
      ileft
      ipureintro; rfl
    · iunfold mvcc.rtTok; iframe
  | some v =>
    dsimp only
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes v $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hh Ho]
    · unfold svValsA
      iexists [vsl]
      iframe Hv
      iright
      iexists vsl, []
      isplitr
      · ipureintro; rfl
      iintro !> Ht
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read γB P b rtx rv qo vsl v $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
      iexists dq, v
      iframe Hs
      iintro Hs
      icases Hcl $$ Hs with ⟨Hh, Ho⟩
      iunfold mvcc.rtTok
      iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

private theorem rtBL_metaViewG (hURB : backend.readTx.UnsafeRange.specBLG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γ : ApplyNames) (γB : BNames) (P : BParams) (hci : ciKeys P) (hhkc : γ.ph.hkc = γB.hkc)
    (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView)
    (kn : GoString) (sel : MetaCI → w64) (hks : keySel kn sel) (E : CoPset) (Acc : MetaCI → IProp GF)
    (Fr : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG G γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩ kn sel E
        (bootView γ) Acc iprop(rtHeldBLN γB P b rtx nm rv ∗ Fr) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeSpec
  iintro %bk %key %Φ #HM #Hkey ⟨Hh, HFr⟩ HAU
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (hURB G γB P W Pk Pr b rt rtx (nm := nm) rv bk mvcc.metaBI key slice.nil kn [] DFrac.discard DFrac.discard (W64 0)
      (by simp) (Or.inl (by simp [rangeLimit])) hci.1)
      $$ [$Hpkg $Hb $Hrt $Hh $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, -, -, Hout⟩
  icases rtHeldBLN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  unfold readAU
  imod HAU with ⟨%m, Hv, Hcl⟩
  iunfold bootView at Hv
  icases Hv with ⟨Hv, %d, Hd, %Hm, #Hrr⟩
  ihave Hd : hkcOwn γB d $$ [Hd]
  · iunfold hkcOwn; rw [← hhkc]; iexact Hd
  icases rtHeldBLN_hkc γB P b rtx rv d $$ [$Hh $Hd] with ⟨Hh, Hd, %Hag⟩
  obtain ⟨rfl, HhR⟩ := Hag
  have hv := vOf_meta_sel hci hks HhR Hm
  ihave Hv : bootView γ m $$ [Hv Hd]
  · iunfold bootView
    iframe Hv
    iexists (hkData P rv.1)
    iunfold hkcOwn at Hd
    rw [hhkc]
    iframe Hd Hrr
    ipureintro; exact Hm
  imod Hcl $$ Hv with HΨ
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI kn (W64 0) hci.1 HrW, hv]
  unfold encMeta
  by_cases h0 : sel m = W64 0
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hvs⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh HFr]
    · unfold metaValsA; rw [if_pos rfl]; iexact Hvs
    · iframe
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs kn (u64Be (sel m)) $$ Hout with ⟨%ksl, %vsl, -, -, #Hvs, #Hrv1⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh HFr]
    · unfold metaValsA
      rw [if_neg h0]
      iexists vsl
      iframe Hvs
      imodintro
      imodintro
      iintro ⟨HA, Hh, HFr⟩
      icases rtHeldBLN_read γB P b rtx rv vsl (u64Be (sel m)) $$ [$Hh $Hrv1] with ⟨%dq, Hs, Hback⟩
      iexists dq
      iframe Hs
      iintro Hs
      ihave Hh := Hback $$ Hs
      iframe HA Hh HFr
    · iframe

private theorem metaReader_rdTrueG (hURB : backend.readTx.UnsafeRange.specBLG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γ : ApplyNames) (hrd : γ.rd = true) (γB : backend.BNames) (P : backend.BParams)
    (hci : ciKeys P) (hhkc : γ.ph.hkc = γB.hkc) (W Pk : IProp GF)
    (Pr : GMap GoString backend.BktData → IProp GF) (b rt rtx : Loc) (nm : backend.DBNames) (rv : backend.RView) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackendG G γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaReader ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (⊤ \ ↑applyN) (bootView γ) (fun _ => iprop(True)) (metaBL γ γB P b rtx nm rv) := by
  iintro ⟨#Hbpkg, #Hschpkg, #Hb, #Hrtf⟩
  have h1 : metaBL (GF := GF) γ γB P b rtx nm rv ⊢
      iprop(backend.rtHeldBLN γB P b rtx nm rv ∗ iprop(token γ.pend ∗ metaSlot γB P b)) := by
    unfold metaBL
    rw [rdHeld_true _ _ _ _ _ _ _ hrd]
    iintro ⟨Ht, Hs, Hh⟩
    isplitl [Hh]
    · iexact Hh
    · iframe Ht Hs
  have h2 : iprop(backend.rtHeldBLN γB P b rtx nm rv ∗ iprop(token γ.pend ∗ metaSlot γB P b)) ⊢
      metaBL (GF := GF) γ γB P b rtx nm rv := by
    unfold metaBL
    rw [rdHeld_true _ _ _ _ _ _ _ hrd]
    iintro ⟨Hh, Ht, Hs⟩
    iframe Ht Hs Hh
  iunfold metaReader
  isplitr
  · iintro !>
    iapply metaRangeSpec_tokIff _ _ _ _ _ _ _ h1 h2
    iapply rtBL_metaViewG hURB hID hName hSafe G γ γB P hci hhkc W _ Pr b rt rtx (nm := nm) rv _ Prod.fst
      (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(token γ.pend ∗ metaSlot γB P b)
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · iintro !>
    iapply metaRangeSpec_tokIff _ _ _ _ _ _ _ h1 h2
    iapply rtBL_metaViewG hURB hID hName hSafe G γ γB P hci hhkc W _ Pr b rt rtx (nm := nm) rv _ Prod.snd
      (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(token γ.pend ∗ metaSlot γB P b)
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]

/-- Guarded twin of `bootstrapBackend.metaSnap_rdTrue` over `isBackendG G`. -/
theorem bootstrapBackend.metaSnap_rdTrueG
    (hRT : backend.backend.ReadTx.specG (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.specG (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.specG (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hURB : backend.readTx.UnsafeRange.specBLG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.metaSnap.lawAtG (GF := GF) true := by
  intro cl γA Rw Lk hrd
  iintro ⟨#Hinv, #Hepkg⟩
  iintro !> %π %γB %P %D %Hp Hk Hf
  have hci := Hp.1
  have hhkc : (γA.withPh π).ph.hkc = γB.hkc := Hp.2.2.2.2.2
  have hrdπ : (γA.withPh π).rd = true := hrd
  iframe Hk Hf
  iintro %G %Ir' %Q' %W %b %Pr #Hb
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAt
  isplitr
  · ipureintro; rfl
  iintro !> %rtxL %nmL %rvL
  iunfold isMetaBackend
  iexists #b
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT G γB P W _ Pr b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  isplitr
  · iunfold metaReadTx
    iintro !> %Φ' !> HRT HΦ'
    iunfold metaSlot at HRT
    icases HRT with ⟨Hrd, Ho⟩
    wp_apply (hRL G γB P W _ Pr b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
    iunfold backend.rtHeld at Hh
    icases Hh with ⟨%nm, Hh⟩
    iapply HΦ'
    iexists iprop(mvcc.rtTok γB P b rtx nm rv rdOpen ∗ True)
    isplitl [Hh Ho]
    · iunfold mvcc.rtTok; iframe
    isplitr
    · iunfold metaReader
      isplitr
      · iintro !>
        iapply rt_metaViewG hUR hID hName hSafe G (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv rdOpen _ Prod.fst
          (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
      · iintro !>
        iapply rt_metaViewG hUR hID hName hSafe G (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv rdOpen _ Prod.snd
          (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    isplitr
    · iintro !>
      iapply svRangeSpec_frame
      iapply rt_svRangePG hUR hID hName hSafe G γB P hci W _ b rt rtx rv rdOpen Pr $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · iintro !> %Φ'' !> ⟨Ht, -⟩ HΦ''
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      ihave Hh := backend.rtHeld_intro γB P b rtx rv $$ Hh
      wp_apply (hRU G γB P W _ Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
      iapply HΦ''
      iunfold metaSlot
      iframe Hrd Ho
  isplitr
  · iapply metaReader_rdTrueG hURB hID hName hSafe G (γA.withPh π) hrdπ γB P hci hhkc W _ Pr b rt rtxL nmL rvL
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · ipureintro; rfl

/-! ### Guarded TM-generic meta-snap law (`isBackendG`, arbitrary lock-data predicate `TM`) -/

/-- Guarded TM-generic twin of `bootstrapBackend.metaSnap.lawAtG` accepting any lock-data predicate `TM`. -/
abbrev bootstrapBackend.metaSnap.lawAtG_TM (rd : Bool) : Prop :=
  ∀ (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF), γA.rd = rd →
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (G : backend.Data → IProp GF) (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc)
          (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackendG G γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b Pr -∗
          bootMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

theorem bootstrapBackend.metaSnap.rowsAtG_TM {rd : Bool}
    (hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) rd)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (hrd : γA.rd = rd) (Lk : TLink GF := TLink.triv)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (G : backend.Data → IProp GF) (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackendG G γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b Pr -∗
          metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) := by
  iintro ⟨#Hinv, #Hpkg⟩
  ihave #H := hMS TM γA TRow.triv Lk hrd $$ [$Hinv $Hpkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  icases H $$ %π %γB %P %D %Hp Hk Hf with ⟨Hk, Hf, HW⟩
  iframe Hk Hf
  iintro %G %Ir' %Q' %W %b Hb Hsl
  iapply applyMetaAt_of_boot
  iframe Hsl
  iapply HW $$ %G %Ir' %Q' %W %b %Pr Hb

/-- Guarded TM-generic twin of `bootstrapBackend.metaSnap_rdTrueG`. -/
theorem bootstrapBackend.metaSnap_rdTrueG_TM
    (hRT : backend.backend.ReadTx.specG (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.specG (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.specG (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hURB : backend.readTx.UnsafeRange.specBLG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) true := by
  intro TM γA Rw Lk hrd
  iintro ⟨#Hinv, #Hepkg⟩
  iintro !> %π %γB %P %D %Hp Hk Hf
  have hci := Hp.1
  have hhkc : (γA.withPh π).ph.hkc = γB.hkc := Hp.2.2.2.2.2
  have hrdπ : (γA.withPh π).rd = true := hrd
  iframe Hk Hf
  iintro %G %Ir' %Q' %W %b %Pr #Hb
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAt
  isplitr
  · ipureintro; rfl
  iintro !> %rtxL %nmL %rvL
  iunfold isMetaBackend
  iexists #b
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT G γB P W _ Pr b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  isplitr
  · iunfold metaReadTx
    iintro !> %Φ' !> HRT HΦ'
    iunfold metaSlot at HRT
    icases HRT with ⟨Hrd, Ho⟩
    wp_apply (hRL G γB P W _ Pr b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
    iunfold backend.rtHeld at Hh
    icases Hh with ⟨%nm, Hh⟩
    iapply HΦ'
    iexists iprop(mvcc.rtTok γB P b rtx nm rv rdOpen ∗ True)
    isplitl [Hh Ho]
    · iunfold mvcc.rtTok; iframe
    isplitr
    · iunfold metaReader
      isplitr
      · iintro !>
        iapply rt_metaViewG hUR hID hName hSafe G (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv rdOpen _ Prod.fst
          (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
      · iintro !>
        iapply rt_metaViewG hUR hID hName hSafe G (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv rdOpen _ Prod.snd
          (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    isplitr
    · iintro !>
      iapply svRangeSpec_frame
      iapply rt_svRangePG hUR hID hName hSafe G γB P hci W _ b rt rtx rv rdOpen Pr $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · iintro !> %Φ'' !> ⟨Ht, -⟩ HΦ''
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      ihave Hh := backend.rtHeld_intro γB P b rtx rv $$ Hh
      wp_apply (hRU G γB P W _ Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
      iapply HΦ''
      iunfold metaSlot
      iframe Hrd Ho
  isplitr
  · iapply metaReader_rdTrueG hURB hID hName hSafe G (γA.withPh π) hrdπ γB P hci hhkc W _ Pr b rt rtxL nmL rvL
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · ipureintro; rfl

end laws

end EtcdGrove
end Perennial
