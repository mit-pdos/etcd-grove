/-
**The held batch transaction as `schema.UnsafeMigrate`'s `UnsafeReadWriter`** (#102 item 11 stage 2, 2026-12-22):
`serverVersionAdapter.UpdateStorageVersion` runs the migration on the real backend's `batchTx`, under its lock. `migTok d st0`,
the migration's token: the lock, in a state the migration reached from the one `LockOutsideApply` gave (`st0`). Its laws:
the reads of the consistent index's two keys and of the storage version's (its value `storageVersionOk`), the put of a
`storageVersionOk` value and the delete, at `meta/storageVersion` only.

The backend checks the value at that key, as `storageVersionOk` (`svKey_hvk`, `svKey_HV`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.StorageMigrate
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MigrateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeDelete
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The session states a migration reaches from `st0` in `n` writes: the same bbolt transaction, nothing the readers see
changed, the tracked buckets as they were, out of the hook's window. -/
def migReach (P : backend.BParams) (st0 st : backend.BSess) (n : Nat) : Prop :=
  st.tx = st0.tx ∧ st.nm = st0.nm ∧ backend.viewSame P st ∧ st.cnt.hw = false ∧
    sint.Z st.pend ≤ sint.Z st0.pend + n ∧ backend.rbData P st.S = backend.rbData P st0.S

/-- The migration's token: the batch lock, in a state reached from `st0`, with a receipt for each write. -/
def migTok (d : mvcc.KBReal) (st0 : backend.BSess) : IProp GF :=
  iprop(∃ (st : backend.BSess) (n : Nat), backend.batchLocked d.γB d.P d.be st ∗ ⧗ n ∗ ⌜migReach d.P st0 st n⌝)

end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A real backend checks the stored storage version**: `meta/storageVersion` is one of its value-checked keys. -/
theorem svKey_hvk (d : mvcc.KBReal) : d.P.hvk go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes = true := by
  unfold backend.BParams.hvk
  simp only [mvcc.KBReal.P]
  decide

/-- The values checked there are the `storageVersionOk` ones. -/
theorem svKey_HV (d : mvcc.KBReal) (v : GoString) :
    d.P.HV go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes v ↔ storageVersionOk v := by
  show mvcc.kbHV _ v ↔ _
  unfold mvcc.kbHV
  constructor
  · exact fun h => h.2 rfl
  · intro h
    refine ⟨fun hk => ?_, fun _ => h⟩
    exfalso
    rcases hk with hk | hk <;> revert hk <;> decide

theorem migReach_init {P : backend.BParams} {st0 : backend.BSess} (h : backend.freeOk P st0) : migReach P st0 st0 0 :=
  ⟨rfl, rfl, backend.viewSame_of_freeOk h, h.2.2.2.2.1, by simp, rfl⟩

/-- A slice a read of the token's transaction gave is readable under the token. -/
theorem migTok_read (d : mvcc.KBReal) (st0 st : backend.BSess) (n : Nat) (hr : migReach d.P st0 st n)
    (s : GoSlice) (v : GoString) :
    backend.rdB (GF := GF) st.nm st.tx s v ∗
      □ (∀ (s : GoSlice) (v : GoString) (st' : backend.BSess), backend.rdB st.nm st.tx s v -∗
          backend.batchLocked d.γB d.P d.be st' false -∗ ⌜st'.tx = st.tx ∧ st'.nm = st.nm⌝ -∗
          ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ backend.batchLocked d.γB d.P d.be st' false)) ⊢
      □ (migTok d st0 -∗ ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ migTok d st0)) := by
  iintro ⟨#Hrv, #Hcap⟩ !> Hl
  iunfold migTok at Hl
  icases Hl with ⟨%st', %m, Hl, Hr, %hm⟩
  ihave Hc := Hcap $$ %s %v %st' Hrv Hl
  ihave Hc := Hc $$ []
  · ipureintro; exact ⟨hm.1.trans hr.1.symm, hm.2.1.trans hr.2.1.symm⟩
  icases Hc with ⟨%dq, Hs, Hcl⟩
  iexists dq
  iframe Hs
  iintro Hs
  ihave Hl := Hcl $$ Hs
  iunfold migTok
  iexists st', m
  iframe Hl Hr
  ipureintro; exact hm

/-- **The held batch transaction's read of a consistent-index key** (`rt_metaAny`'s counterpart): no value, or a nonzero
`u64Be`. -/
theorem bt_metaAny
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hhas : d.P.has mvcc.metaBI) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (t : Loc)
    (st0 : backend.BSess) {kn : GoString}
    (hk : kn = go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes ∨
      kn = go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bF go!"batchTx" d.be ↦□ t ∗ backend.hvV d.γB true ⊢
      □ metaRangeAny (btIface t) kn (migTok d st0) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht, #Hhv⟩
  imodintro
  unfold metaRangeAny
  iintro %bk %key %Φ #HM #Hkey Hl HΦ
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iunfold migTok at Hl
  icases Hl with ⟨%st, %n, Hl, Hr, %hr⟩
  ihave Hl := backend.batchLocked_hvWf d.γB d.P d.be st $$ [$Hhv $Hl]
  icases Hl with ⟨Hl, %hwf⟩
  iapply wp_fupd
  wp_apply (hUR d.γB d.P W Pk Pr d.be t st bk mvcc.metaBI key slice.nil kn [] DFrac.discard
      DFrac.discard (W64 0) (by simp) false)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hnil] as %ks %vs ⟨Hl, -, -, Hout, #Hcap⟩
  irevert Hout
  rw [backend.cursorRange_single _ _ _ (backend.bktEnts_sorted _), backend.lastVal_bktEnts]
  cases hv : (backend.bktOf st.S go_etcd_io.etcd.server.v3.storage.schema.metaName).lookup kn with
  | some v =>
    have hkb : mvcc.kbHV kn v := backend.hvWfD_dget (n := mvcc.metaBI.name) hwf
      (backend.BParams.hvk_of_hk (KBReal_hk_meta d hk)) ((backend.dget_eq_bktOf _ _ _).trans hv)
    have hx : ∃ x : w64, x ≠ W64 0 ∧ v = u64Be x := hkb.1 hk
    obtain ⟨x, hx0, rfl⟩ := hx
    iintro Hout
    imod backend.kvsOutRd_single _ _ st.tx ks vs kn (u64Be x) $$ Hout with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl Hr]
    · iexists x
      unfold metaValsA
      rw [if_neg hx0]
      iexists vsl
      iframe Hv
      iapply migTok_read d st0 st n hr vsl (u64Be x) $$ [$Hrv1 $Hcap]
    · iunfold migTok; iexists st, n; iframe Hl Hr; ipureintro; exact hr
  | none =>
    iintro Hout
    imod backend.kvsOutRd_nil _ _ st.tx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl Hr]
    · iexists (W64 0)
      unfold metaValsA
      rw [if_pos rfl]
      iexact Hv
    · iunfold migTok; iexists st, n; iframe Hl Hr; ipureintro; exact hr

/-- **The held batch transaction's read of the storage version**: no value, or a `storageVersionOk` one. -/
theorem bt_svRange
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (t : Loc) (st0 : backend.BSess) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bF go!"batchTx" d.be ↦□ t ∗ backend.hvV d.γB true ⊢
      □ schema.svRangeSpecIn (btIface t) storageVersionOk (migTok d st0) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht, #Hhv⟩
  imodintro
  unfold schema.svRangeSpecIn
  iintro %bk %key %Φ #HM #Hkey Hl HΦ
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iunfold migTok at Hl
  icases Hl with ⟨%st, %n, Hl, Hr, %hr⟩
  ihave Hl := backend.batchLocked_hvWf d.γB d.P d.be st $$ [$Hhv $Hl]
  icases Hl with ⟨Hl, %hwf⟩
  iapply wp_fupd
  wp_apply (hUR d.γB d.P W Pk Pr d.be t st bk mvcc.metaBI key slice.nil
      go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes [] DFrac.discard DFrac.discard (W64 1) (by simp) false)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hnil] as %ks %vs ⟨Hl, -, -, Hout, #Hcap⟩
  irevert Hout
  rw [backend.cursorRange_single _ _ _ (backend.bktEnts_sorted _), backend.lastVal_bktEnts]
  cases hv : (backend.bktOf st.S go_etcd_io.etcd.server.v3.storage.schema.metaName).lookup go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes with
  | some v =>
    have hok : storageVersionOk v :=
      (svKey_HV d v).1 (backend.hvWfD_dget (n := mvcc.metaBI.name) hwf (svKey_hvk d) ((backend.dget_eq_bktOf _ _ _).trans hv))
    iintro Hout
    imod backend.kvsOutRd_single _ _ st.tx ks vs go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes v $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl Hr]
    · unfold schema.svValsIn
      iexists [vsl]
      iframe Hv
      iright
      iexists vsl, []
      isplitr
      · ipureintro; rfl
      ihave #Hrd := migTok_read d st0 st n hr vsl v $$ [$Hrv1 $Hcap]
      iintro !> Hl
      icases Hrd $$ Hl with ⟨%dq, Hs, Hcl⟩
      iexists dq, v
      iframe Hs Hcl
      ipureintro; exact hok
    · iunfold migTok; iexists st, n; iframe Hl Hr; ipureintro; exact hr
  | none =>
    iintro Hout
    imod backend.kvsOutRd_nil _ _ st.tx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl Hr]
    · unfold schema.svValsIn
      iexists []
      iframe Hv
      ileft; ipureintro; rfl
    · iunfold migTok; iexists st, n; iframe Hl Hr; ipureintro; exact hr

/-- `meta/storageVersion` is no hook's own key: any writer under the batch lock may write it. -/
theorem svKey_hk (d : mvcc.KBReal) : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes = false := by
  unfold backend.BParams.hk
  simp only [mvcc.KBReal.P]
  decide

theorem svKey_ok (d : mvcc.KBReal) : d.P.ok go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes = false := by
  unfold backend.BParams.ok
  rw [svKey_hk]

/-- **The held batch transaction's put of a storage version**, a `storageVersionOk` one. -/
theorem bt_svPut (hrb : receiptBound GF ≤ 2 ^ 48)
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hhas : d.P.has mvcc.metaBI) (hWf : d.P.Wf) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (t : Loc) (st0 : backend.BSess) (hp0 : sint.Z st0.pend < sint.Z d.P.limit) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bF go!"batchTx" d.be ↦□ t ⊢
      schema.svPutSpec (btIface t) schema.svWritten (migTok d st0) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  have hHB : d.P.HB mvcc.metaBI.name = true := by simp only [mvcc.KBReal.P]; decide
  have hRB : d.P.RB mvcc.metaBI.name = false := by simp only [mvcc.KBReal.P]; decide
  have hSB : d.P.SB mvcc.metaBI.name = false := schema.kb_SB d _ (by decide)
  have hfk : ¬ backend.fkKey mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes := by
    unfold backend.fkKey; decide
  have hk : d.P.hk mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes = false := svKey_hk d
  have ho : d.P.ok mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes = false := svKey_ok d
  have hlim := hWf.2.2.1
  unfold schema.svPutSpec
  iintro !> %bk %key %val %bs %hbs %Φ' !> ⟨#HM, #Hk, #Hv, Hl, Hr1⟩ HΦ'
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  iunfold migTok at Hl
  icases Hl with ⟨%st, %n, Hl, Hr, %hr⟩
  ihave Hr := receipt_add_one_lt n $$ [$Hr1 $Hr]
  icases Hr with ⟨%hn, Hr⟩
  obtain ⟨htx, hnm, hvs, hhw, hpd, hrd⟩ := hr
  ihave Hhkp : backend.hkPut (GF := GF) d.γB d.P mvcc.metaBI.name
      go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes st.S $$ []
  · unfold backend.hkPut backend.hkPutH; rw [ho, hk]
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  ihave Hfkp := backend.fkPut_other (GF := GF) d.γB mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes hfk
  ihave Hrbp := backend.rbPut_other (GF := GF) d.γB d.P mvcc.metaBI.name st.S hRB
  wp_apply (hUP d.γB d.P W Pk Pr d.be t st bk mvcc.metaBI key val
      go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes bs hhas (by decide) (by unfold backend.maxKeySize; decide)
      (by omega) (fun h => absurd h (by rw [hSB]; decide)) (fun h => absurd h hfk)
      (fun _ => (svKey_HV d bs).2 (storageVersionOk_svWritten hbs))
      (fun h => by rw [hk] at h; cases h) false false (_hkc := by decide))
    $$ [$Hpkg $Hb $Ht $Hl $Hbk $Hk $Hv $Hhkp $Hrbp $Hfkp] as ⟨-, Hl, -, -, -⟩
  iapply HΦ'
  iunfold migTok
  iexists _, n + 1
  iframe Hl Hr
  ipureintro
  refine ⟨htx, hnm, mvcc.viewSame_putHB hWf hHB hhas hvs, hhw, ?_, ?_⟩
  · show sint.Z (st.pend + W64 1) ≤ _
    have : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
    omega
  · rw [backend.rbData_put_other _ _ _ _ _ hRB]; exact hrd

/-- **The held batch transaction's delete of the storage version.** -/
theorem bt_svDelete (hrb : receiptBound GF ≤ 2 ^ 48)
    (hUD : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hhas : d.P.has mvcc.metaBI) (hWf : d.P.Wf) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (t : Loc) (st0 : backend.BSess) (hp0 : sint.Z st0.pend < sint.Z d.P.limit) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bF go!"batchTx" d.be ↦□ t ⊢
      schema.svDeleteSpec (btIface t) (migTok d st0) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  have hHB : d.P.HB mvcc.metaBI.name = true := by simp only [mvcc.KBReal.P]; decide
  have hRB : d.P.RB mvcc.metaBI.name = false := by simp only [mvcc.KBReal.P]; decide
  have hSB : d.P.SB mvcc.metaBI.name = false := schema.kb_SB d _ (by decide)
  have hfk : ¬ backend.fkKey mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes := by
    unfold backend.fkKey; decide
  have hlim := hWf.2.2.1
  unfold schema.svDeleteSpec
  iintro !> %bk %key %Φ' !> ⟨#HM, #Hk, Hl, Hr1⟩ HΦ'
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  iunfold migTok at Hl
  icases Hl with ⟨%st, %n, Hl, Hr, %hr⟩
  ihave Hr := receipt_add_one_lt n $$ [$Hr1 $Hr]
  icases Hr with ⟨%hn, Hr⟩
  obtain ⟨htx, hnm, hvs, hhw, hpd, hrd⟩ := hr
  ihave Hrbp := backend.rbPut_other (GF := GF) d.γB d.P mvcc.metaBI.name st.S hRB
  ihave Hdlp := backend.dlPut_other (GF := GF) d.γB d.P mvcc.metaBI.name hSB
  ihave Hsrd := backend.srdPut_other (GF := GF) d.γB d.P d.be mvcc.metaBI.name 1 hSB
  have hDel := hUD d.γB d.P W Pk Pr d.be t st bk mvcc.metaBI key go_etcd_io.etcd.server.v3.storage.schema.svKeyBytes
    DFrac.discard true 1 hhas (by omega) (svKey_hk d) hfk (fun h => absurd h (by rw [hSB]; decide)) false false
    (_hkc := by decide)
  simp only [↓reduceIte] at hDel
  wp_apply hDel $$ [$Hpkg $Hb $Ht $Hl $Hbk $Hk $Hrbp $Hdlp $Hsrd] as ⟨Hl, -, -, -, -⟩
  iapply HΦ'
  iunfold migTok
  iexists _, n + 1
  iframe Hl Hr
  ipureintro
  refine ⟨htx, hnm, mvcc.viewSame_del hHB hvs, hhw, ?_, ?_⟩
  · show sint.Z (st.pend + W64 1) ≤ _
    have : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
    omega
  · rw [backend.rbData_del_other _ _ _ hRB]; exact hrd

end proofs

end EtcdGrove
end Perennial
