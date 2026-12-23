/-
**The real backend's meta reader with no view** (the backend-model predicate stage, part 2, 2026-12-05;
#85 7433628147). Lean-first (no Rocq counterpart).

`bk_metaReadTxAny`: the real backend's shared read transaction (`readTx`, the `ReadTx()` of a backend
`b`) is a `metaReadTxAny` (`InvCindexAny.lean`) for the reader's token `bkRTx` (a reader slot and the
reader's share of the backend open), given the backend's bit of its hook values at `true` (`hvV γ true`,
which the server holds of every backend it opens, `srvBeRO`): `RLock` takes the token and holds the
transaction (`rtTok`), under which `UnsafeRange` of the consistent index's two keys returns no value or one
`u64Be x` with `x ≠ 0` (the hook's values are `kbHV`'s, `hvRd_wf`), and of the `storageVersion` key any
bytes; `RUnlock` gives the token back. As mvcc's `rt_metaWf` and the bridge's `metaReadTx` clause
(`BackendBridge.lean`), over the hook's keys instead of the compaction keys.

What `EtcdServer.StorageVersion`'s `DetectSchemaVersion(s.lg, s.be.ReadTx())` needs, so that
`UnsafeReadConsistentIndex`'s `binary.BigEndian.Uint64` does not panic
(`nonissues/etcd-schema-cindex-short-value-panic.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClaimKeyTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage backend

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- A real backend's own keys of the hook: the consistent index's two. -/
theorem KBReal_hk_meta (d : mvcc.KBReal) {k : GoString} (hk : k = schema.ciKeyBytes ∨ k = schema.termKeyBytes) :
    d.P.hk schema.metaName k = true := by
  unfold BParams.hk
  simp only [mvcc.KBReal.P]
  rcases hk with rfl | rfl <;> decide

/-- **The held shared read transaction's read of a consistent-index key** (`consistent_index` or
`term`), with the readers' state's hook values well formed (`hvWfRv`, from the bit `hvV γ true`): no
value, or the one value `u64Be x` (`x ≠ 0`, `kbHV`), readable under the reader's token. -/
theorem rt_metaAny (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hhas : d.P.has mvcc.metaBI) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (hwf : hvWfRv d.P rv) {kn : GoString}
    (hk : kn = schema.ciKeyBytes ∨ kn = schema.termKeyBytes)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeAny ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩ kn
        (mvcc.rtTok d.γB d.P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeAny
  iintro %bk %key %Φ #HM #Hkey Ht HΦ
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (mvcc.rtUR_held hUR d.γB d.P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil kn []
      DFrac.discard DFrac.discard (W64 0) (by simp) (Or.inl (by simp [rangeLimit])) hhas Pr)
      $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf d.γB d.P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single d.P rv mvcc.metaBI kn (W64 0) hhas HrW]
  cases hvo : vOf d.P rv mvcc.metaBI.name kn with
  | none =>
    dsimp only
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hh Ho]
    · iexists (W64 0)
      unfold metaValsA
      rw [if_pos rfl]
      iexact Hv
    · iunfold mvcc.rtTok; iframe
  | some v =>
    have hkb : mvcc.kbHV kn v := hvWfRv_vOf hwf hhas (KBReal_hk_meta d hk) hvo
    obtain ⟨x, hx0, rfl⟩ := hkb.1 hk
    dsimp only
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs kn (u64Be x) $$ Hout with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hh Ho]
    · iexists x
      unfold metaValsA
      rw [if_neg hx0]
      iexists vsl
      iframe Hv
      iintro !> Ht
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read d.γB d.P b rtx rv qo vsl (u64Be x) $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
      iexists dq
      iframe Hs
      iintro Hs
      icases Hcl $$ Hs with ⟨Hh, Ho⟩
      iunfold mvcc.rtTok
      iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

/-- **The held shared read transaction's raw read of `storageVersion`** (limit 1): no value or one, any
bytes, readable under the reader's token (`svRangeSpec`). -/
theorem rt_svRangePH (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γB : BNames) (P : BParams) (hhas : P.has mvcc.metaBI) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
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
  wp_apply (mvcc.rtUR_held hUR γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil
      schema.svKeyBytes [] DFrac.discard DFrac.discard (W64 1) (by simp) (Or.inl (by simp [rangeLimit]))
      hhas Pr) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI schema.svKeyBytes (W64 1) hhas HrW]
  cases hvo : vOf P rv mvcc.metaBI.name schema.svKeyBytes with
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
    imod kvsOutRd_single _ nm rtx ks vs schema.svKeyBytes v $$ Hout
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

/-- `rt_svRangePH` at the consistent index's parameters. -/
theorem rt_svRangeP (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γB : BNames) (P : BParams) (hci : ciKeys P) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      svRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (mvcc.rtTok γB P b rtx nm rv qo) :=
  rt_svRangePH hUR hID hName hSafe γB P hci.1 W Pk b rt rtx rv qo Pr

/-- `rt_svRangeP` at a store's names and parameters (`mvcc.KBReal`), at the default `Pr`. -/
theorem rt_svRange (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hci : ciKeys d.P) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk b ∗ bF go!"readTx" b ↦□ rt ⊢
      svRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (mvcc.rtTok d.γB d.P b rtx nm rv qo) :=
  rt_svRangeP hUR hID hName hSafe d.γB d.P hci W Pk b rt rtx rv qo

/-- **The held shared read transaction's raw read of the lease-primary claim** (lease timing S5 stage B,
2026-12-07; limit 0): no value or one, any bytes, readable under the reader's token (`claimRangeSpec`). -/
theorem rt_claimRange (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hhas : d.P.has mvcc.metaBI) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      claimRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (mvcc.rtTok d.γB d.P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold claimRangeSpec
  iintro %bk %key %Φ #HM #Hkey Ht HΦ
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (mvcc.rtUR_held hUR d.γB d.P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil
      schema.leasePrimaryClaimKeyBytes [] DFrac.discard DFrac.discard (W64 0) (by simp) (Or.inl (by simp [rangeLimit]))
      hhas Pr) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf d.γB d.P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single d.P rv mvcc.metaBI schema.leasePrimaryClaimKeyBytes (W64 0) hhas HrW]
  cases hvo : vOf d.P rv mvcc.metaBI.name schema.leasePrimaryClaimKeyBytes with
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
    imod kvsOutRd_single _ nm rtx ks vs schema.leasePrimaryClaimKeyBytes v $$ Hout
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
      icases rtHeldN_read d.γB d.P b rtx rv qo vsl v $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
      iexists dq, v
      iframe Hs
      iintro Hs
      icases Hcl $$ Hs with ⟨Hh, Ho⟩
      iunfold mvcc.rtTok
      iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

/-- **The real backend's `readTx` is a meta reader with no view** (`metaReadTxAny`) for the reader's
token `bkRT … qo` (a reader slot and a share `qo` of the backend open; the contract's `bkRTx` at
`qo := rdOpen`, `bk_metaReadTxAnyX`), given the backend's bit of its hook values at `true`: `RLock` holds the shared read
transaction (`rtTok`), its reads of the consistent index's keys return no value or a nonzero
`u64Be x` (`rt_metaAny`), of `storageVersion` and (2026-12-07) of the lease-primary claim any bytes
(`rt_svRange`, `rt_claimRange`), and `RUnlock` gives the token
back. -/
theorem bk_metaReadTxAny (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hhas : d.P.has mvcc.metaBI) (W Pk : IProp GF) (b rt : Loc) (qo : Qp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ hvV d.γB true ⊢
      metaReadTxAny ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (mvcc.bkRT d.γB d.P b qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrtf, #Hhv⟩
  iunfold metaReadTxAny
  iintro !> %Φ' !> HL HΦ'
  iunfold mvcc.bkRT at HL
  icases HL with ⟨Hrd, Ho⟩
  wp_apply (hrRL d.γB d.P W Pk Pr b rt qo) $$ [$Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  icases rtHeldN_fkRd d.γB d.P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %Hwf := hvRd_wf d.γB d.P rv $$ [$Hhv $Hfk]
  iapply HΦ'
  iexists (mvcc.rtTok d.γB d.P b rtx nm rv qo)
  isplitl [Hh Ho]
  · iunfold mvcc.rtTok; iframe
  isplitr
  · iunfold metaReaderAny
    isplitr
    · iintro !>
      iapply rt_metaAny hUR hID hName hSafe d hhas W Pk b rt rtx rv qo Hwf (Or.inl rfl) Pr
        $$ [$Hpkg $Hsch $Hb $Hrtf]
    · iintro !>
      iapply rt_metaAny hUR hID hName hSafe d hhas W Pk b rt rtx rv qo Hwf (Or.inr rfl) Pr
        $$ [$Hpkg $Hsch $Hb $Hrtf]
  isplitr
  · iintro !>
    iapply rt_svRangePH hUR hID hName hSafe d.γB d.P hhas W Pk b rt rtx rv qo Pr $$ [$Hpkg $Hsch $Hb $Hrtf]
  isplitr
  · iintro !>
    iapply rt_claimRange hUR hID hName hSafe d hhas W Pk b rt rtx rv qo Pr $$ [$Hpkg $Hsch $Hb $Hrtf]
  iintro !> %Φ'' !> Ht HΦ''
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave Hh := rtHeld_intro d.γB d.P b rtx rv $$ Hh
  wp_apply (hrRU d.γB d.P W Pk Pr b rt rtx rv) $$ [$Hb $Hrtf $Hh] as Hrd
  iapply HΦ''
  iunfold mvcc.bkRT
  iframe Hrd Ho

/-- `bk_metaReadTxAny` at the contract's reader token `bkRTx` (the share `rdOpen`). -/
theorem bk_metaReadTxAnyX (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hci : ciKeys d.P) (W Pk : IProp GF) (b rt : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk b ∗ bF go!"readTx" b ↦□ rt ∗ hvV d.γB true ⊢
      metaReadTxAny ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (mvcc.bkRTx d.γB d.P b) :=
  bk_metaReadTxAny hrRL hrRU hUR hID hName hSafe d hci.1 W Pk b rt rdOpen


end proofs

section claimrd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- (claim tie step 4, G1(a) part 2) A readers' state holding `d` at the open-value keys reads `d` at one
(`vOf_fkVal`'s). -/
theorem vOf_okVal {P : BParams} {rv : RView} {d : OkVals} {bi : BucketInfo} {kb : GoString}
    (h : okValRv P d rv) (hbi : P.has bi) (hk : P.ok bi.name kb = true) :
    vOf P rv bi.name kb = d.lookup (bi.name, kb) := by
  unfold vOf ovB
  unfold BParams.has at hbi
  rw [hbi]
  simp only [Option.bind_some]
  have hl : lastVal (bkOf rv.2.bks bi.id) kb = none := by
    unfold lastVal
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro e he
    have := h.2 bi.name kb bi.id hk hbi e (List.mem_reverse.1 he)
    simpa using this
  rw [hl, Option.none_or]
  exact h.1 _ _ hk

/-- (claim tie step 4, G1(a) part 2) **The held shared read transaction's raw read of the lease-primary claim, at
its bytes** (`rt_claimRange` with the value, `claimRangeSpecV`): the readers' state `rv` holding `v` at the claim
key, the read returns `v`, under the reader's token with any frame `R`. -/
theorem rt_claimRangeV (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hci : ciKeys d.P) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (R : IProp GF) (v : Option GoString)
    (hv : vOf d.P rv mvcc.metaBI.name schema.leasePrimaryClaimKeyBytes = v)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      claimRangeSpecV (GF := GF) ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        iprop(mvcc.rtTok d.γB d.P b rtx nm rv qo ∗ R) v := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold claimRangeSpecV
  iintro %bk %key %Φ #HM #Hkey ⟨Ht, HR⟩ HΦ
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (mvcc.rtUR_held hUR d.γB d.P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil
      schema.leasePrimaryClaimKeyBytes [] DFrac.discard DFrac.discard (W64 0) (by simp) (Or.inl (by simp [rangeLimit]))
      hci.1 Pr) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf d.γB d.P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single d.P rv mvcc.metaBI schema.leasePrimaryClaimKeyBytes (W64 0) hci.1 HrW]
  cases hvo : vOf d.P rv mvcc.metaBI.name schema.leasePrimaryClaimKeyBytes with
  | none =>
    dsimp only
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hh Ho HR]
    · unfold svValsV
      iexists []
      iframe Hv
      ileft
      ipureintro; exact ⟨by rw [← hv, hvo], rfl⟩
    · iunfold mvcc.rtTok; iframe
  | some x =>
    dsimp only
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs schema.leasePrimaryClaimKeyBytes x $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hh Ho HR]
    · unfold svValsV
      iexists [vsl]
      iframe Hv
      iright
      iexists x, vsl, []
      isplitr
      · ipureintro; exact ⟨by rw [← hv, hvo], rfl⟩
      iintro !> ⟨Ht, HR⟩
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read d.γB d.P b rtx rv qo vsl x $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
      iexists dq
      iframe Hs
      iintro Hs
      icases Hcl $$ Hs with ⟨Hh, Ho⟩
      iunfold mvcc.rtTok
      iframe Hh Ho HR
    · iunfold mvcc.rtTok; iframe

/-- (claim tie step 4, A3; G1(a) part 2, ledger 2026-12-08 "G1(a) part 2, `bk_claimReadTxV`'s signature") **The real
backend's `readTx` reads the claim key at the opened data's bytes** (`claimReadTxV` at `dget D Meta claimKey`), for
the opened data `D` whose open's record is `okOpen d.γB 0 (okData d.P D)`, at the reader token `bkRTx` with the
client's half of the open-value keys' flag still at `0` (`okOwn d.γB 0`, lent with the token and given back at
`RUnlock`): every reader's state then holds `D`'s value there (`okRd_open`). -/
theorem bk_claimReadTxV (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (hci : ciKeys d.P) (W Pk : IProp GF) (b rt : Loc) (D : backend.Data)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ okOpen d.γB 0 (okData d.P D) ⊢
      claimReadTxV (GF := GF) ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        iprop(mvcc.bkRTx d.γB d.P b ∗ okOwn d.γB 0)
        (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrtf, #Hok⟩
  iunfold claimReadTxV
  iintro !> %Φ' !> ⟨HL, Hfl⟩ HΦ'
  iunfold mvcc.bkRTx at HL
  icases HL with ⟨Hrd, Ho⟩
  wp_apply (hrRL d.γB d.P W Pk Pr b rt rdOpen) $$ [$Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  icases rtHeldN_okRd d.γB d.P b rtx rv $$ Hh with ⟨Hh, #Hokr⟩
  icases okRd_open d.γB d.P rv 0 (okData d.P D) $$ [$Hfl $Hok $Hokr] with ⟨Hfl, %Hval⟩
  have hok : d.P.ok mvcc.metaBI.name schema.leasePrimaryClaimKeyBytes = true := by
    unfold BParams.ok BParams.hk okKey
    simp only [mvcc.KBReal.P]
    decide
  have hv : vOf d.P rv mvcc.metaBI.name schema.leasePrimaryClaimKeyBytes =
      backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes := by
    rw [vOf_okVal Hval hci.1 hok, okData_lookup, if_pos hok]; rfl
  iapply HΦ'
  iexists iprop(mvcc.rtTok d.γB d.P b rtx nm rv rdOpen ∗ okOwn d.γB 0)
  isplitl [Hh Ho Hfl]
  · iunfold mvcc.rtTok; iframe
  isplitr
  · iintro !>
    iapply rt_claimRangeV hUR hID hName hSafe d hci W Pk b rt rtx rv rdOpen (okOwn d.γB 0) _ hv Pr
      $$ [$Hpkg $Hsch $Hb $Hrtf]
  iintro !> %Φ'' !> ⟨Ht, Hfl⟩ HΦ''
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave Hh := rtHeld_intro d.γB d.P b rtx rv $$ Hh
  wp_apply (hrRU d.γB d.P W Pk Pr b rt rtx rv) $$ [$Hb $Hrtf $Hh] as Hrd
  iapply HΦ''
  iunfold mvcc.bkRTx
  iframe Hrd Ho Hfl

end claimrd

end EtcdGrove
end Perennial
