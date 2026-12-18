/- Lean-first (no Rocq counterpart).

**The backend side of the boot view's `hkc` loan** (I-L, I-B; D67 lead 6, ledger 2eac123972d; codex-1 #92 7674315798,
7674447593). `bootView γ m` (`InvApply.lean`) lends the protocol's half of the committed hook keys, holding `m`. Here the
real backend's reads of the consistent index's two keys (`schema.UnsafeReadConsistentIndex`'s `UnsafeRange`s) borrow it
at their linearization point and give it back:

- `rt_metaView`: under `RLock` (`rtHeld`, the reader's token `mvcc.rtTok`), as `ReadTx`'s reads in `metaReadTx`;
- `rtBL_metaView`: by the batch lock's holder without `RLock` (`rtHeldBL`, `readTx.UnsafeRange.specBL`), the post-lock
  hook's `UnsafeConsistentIndex` (D67 3c's read).

Each needs the tie `γ.ph.hkc = γB.hkc` (the law's premise, `rfl` at every open at `futPhys`). There, the view's half is
`hkcOwn γB d`, which agrees with the reader's quarter: `d = hkData P rv.1`. The readers' view of the hook's
non-open-value keys is the committed data's (`hkRdV`), so the read returns `encMeta (sel m)`. These are the backend's
part of a proof of `bootstrapBackend.metaSnap.law`. What a proof still needs is `ReadTx`/`RLock`/`RUnlock` around them
(as `bk_metaReadTxAny`) and the `storageVersion` clause.

Defs tier. Rule-1 test: `/shared/tmp/zeldovich-proving-3/d67/l6/HkcLoanExp.lean`. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.storage backend

/-! ## Pure: the read of a meta key from the committed hook keys -/

theorem vOf_meta_view {P : BParams} (hP : ciKeys P) {rv : RView} {m : MetaCI} (hR : hkRdV P rv)
    (hm : hkMetaIs (hkData P rv.1) m) :
    vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta m.1 ∧
      vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta m.2 := by
  have h1 := ciKeys_hk hP (Or.inl rfl)
  have h2 := ciKeys_hk hP (Or.inr rfl)
  have o1 : P.ok go_etcd_io.etcd.server.v3.storage.schema.metaName go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  have o2 : P.ok go_etcd_io.etcd.server.v3.storage.schema.metaName go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  unfold hkMetaIs at hm
  simp only [hkData_lookup, h1, h2, ↓reduceIte] at hm
  exact ⟨(hR _ _ h1 o1).trans hm.1, (hR _ _ h2 o2).trans hm.2⟩

/-- (I-L) The two keys a meta read selects, with the half of the pair each reads. -/
def keySel (kn : GoString) (sel : MetaCI → w64) : Prop :=
  (kn = go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes ∧ sel = Prod.fst) ∨ (kn = go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes ∧ sel = Prod.snd)

theorem vOf_meta_sel {P : BParams} (hP : ciKeys P) {rv : RView} {m : MetaCI} {kn : GoString}
    {sel : MetaCI → w64} (hks : keySel kn sel) (hR : hkRdV P rv) (hm : hkMetaIs (hkData P rv.1) m) :
    vOf P rv mvcc.metaBI.name kn = encMeta (sel m) := by
  have h := vOf_meta_view hP hR hm
  rcases hks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.1
  · exact h.2

section reads
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## (B) The backend side: the loan borrowed by the real reads and returned -/

/-- (I-L) **The loan, at a reader's committed hook keys**: through the tie `γ.ph.hkc = γB.hkc`, the view's half is the
client's half `hkcOwn γB`, which agrees with what the reader's quarter holds (`hR`: `rtHeld_hkc`, `rtHeldBL_hkc`); the
view, given back whole, holds the reader's data's hook keys at `m`. -/
theorem bootView_agree (γ : ApplyNames) (γB : BNames) (P : BParams) (hhkc : γ.ph.hkc = γB.hkc) (m : MetaCI)
    (R : IProp GF) (D : Data)
    (hR : ∀ d, R ∗ hkcOwn γB d ⊢ R ∗ hkcOwn γB d ∗ ⌜d = hkData P D⌝) :
    R ∗ bootView γ m ⊢ R ∗ bootView γ m ∗ ⌜hkMetaIs (hkData P D) m⌝ := by
  iintro ⟨HR, Hv⟩
  iunfold bootView at Hv
  icases Hv with ⟨Hv, %d, Hd, %Hm, #Hrr⟩
  ihave Hd : hkcOwn γB d $$ [Hd]
  · iunfold hkcOwn; rw [← hhkc]; iexact Hd
  icases (hR d) $$ [$HR $Hd] with ⟨HR, Hd, %Heq⟩
  iframe HR
  isplitl [Hv Hd]
  · iunfold bootView
    iframe Hv
    iexists d
    iunfold hkcOwn at Hd
    rw [hhkc]
    iframe Hd Hrr
    ipureintro; exact Hm
  ipureintro; exact Heq ▸ Hm

variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- (B, locked) `ReadTx`'s `UnsafeRange` of a consistent-index key under `RLock` (`rtTok`), at the loaned view. -/
theorem rt_metaView (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (γB : BNames) (P : BParams) (hci : ciKeys P) (hhkc : γ.ph.hkc = γB.hkc)
    (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (kn : GoString) (sel : MetaCI → w64) (hks : keySel kn sel) (E : CoPset) (Acc : MetaCI → IProp GF)
    (Fr : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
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
  wp_apply (mvcc.rtUR_held hUR γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil kn []
      DFrac.discard DFrac.discard (W64 0) (by simp) (Or.inl (by simp [rangeLimit])) hci.1 Pr)
      $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  icases rtHeldN_fkRd γB P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %HhR := fkRd_hkRdV γB P rv $$ Hfk
  -- the linearization point: the loan
  unfold readAU
  imod HAU with ⟨%m, Hv, Hcl⟩
  icases bootView_agree γ γB P hhkc m (rtHeldN γB P b rtx nm rv) rv.1 (fun d => rtHeldN_hkc γB P b rtx rv d)
    $$ [$Hh $Hv] with ⟨Hh, Hv, %Hm⟩
  have hv := vOf_meta_sel hci hks HhR Hm
  -- the return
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

/-- The batch lock holder's read: well formed. -/
theorem rtHeldBLN_wf (γB : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldBLN (GF := GF) γB P b rtx nm rv ⊢ rtHeldBLN γB P b rtx nm rv ∗ ⌜rv.2.Wf⌝ := by
  unfold rtHeldBLN rtPhB
  iintro ⟨%rt, %tm, #Hrt, ⟨%m, %Pb, %cm, Hrb, Hcm, Htx, Hl, #Hi, Hhkc, %Hf⟩, #Htm, Hmu, Hinm⟩
  isplitl
  · iexists rt, tm
    iframe Hrt Htm Hmu Hinm
    iexists m, Pb, cm
    iframe Hrb Hcm Htx Hl Hi Hhkc
    ipureintro; exact Hf
  ipureintro; exact Hf.2.1

/-- The batch lock holder's read: a slice its range returned, read with its share of bbolt's transaction. -/
theorem rtHeldBLN_read (γB : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (s : GoSlice) (v : GoString) :
    rtHeldBLN (GF := GF) γB P b rtx nm rv ∗ rdB nm rtx s v ⊢
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ rtHeldBLN γB P b rtx nm rv) := by
  unfold rtHeldBLN rtPhB
  iintro ⟨⟨%rt, %tm, #Hrt, ⟨%m, %Pb, %cm, Hrb, Hcm, Htx, Hl, #Hi, Hhkc, %Hf⟩, #Htm, Hmu, Hinm⟩, #Hs⟩
  icases rdB_acc nm rtx s v _ _ $$ [$Hs $Hl] with ⟨%dq, Hsl, Hback⟩
  iexists dq
  iframe Hsl
  iintro Hsl
  ihave Hl := Hback $$ Hsl
  iexists rt, tm
  iframe Hrt Htm Hmu Hinm
  iexists m, Pb, cm
  iframe Hrb Hcm Htx Hl Hi Hhkc
  ipureintro; exact Hf

/-- (B, unlocked: 3c's read from the post-lock hook) `UnsafeRange` of a consistent-index key by the batch lock's
holder, without `RLock` (`rtHeldBL`, `readTx.UnsafeRange.specBL`), at the loaned view. -/
theorem rtBL_metaView (hURB : backend.readTx.UnsafeRange.specBL (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (γB : BNames) (P : BParams) (hci : ciKeys P) (hhkc : γ.ph.hkc = γB.hkc)
    (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView)
    (kn : GoString) (sel : MetaCI → w64) (hks : keySel kn sel) (E : CoPset) (Acc : MetaCI → IProp GF)
    (Fr : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩ kn sel E
        (bootView γ) Acc iprop(rtHeldBLN γB P b rtx nm rv ∗ Fr) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeSpec
  iintro %bk %key %Φ #HM #Hkey ⟨Hh, HFr⟩ HAU
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (hURB γB P W Pk Pr b rt rtx rv bk mvcc.metaBI key slice.nil kn [] DFrac.discard DFrac.discard (W64 0)
      (by simp) (Or.inl (by simp [rangeLimit])) hci.1)
      $$ [$Hpkg $Hb $Hrt $Hh $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, -, -, Hout⟩
  icases rtHeldBLN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  unfold readAU
  imod HAU with ⟨%m, Hv, Hcl⟩
  -- the loan: `rtHeldBLN_hkc` gives the agreement and `hkRdV`
  iunfold bootView at Hv
  icases Hv with ⟨Hv, %d, Hd, %Hm, #Hrr⟩
  ihave Hd : hkcOwn γB d $$ [Hd]
  · iunfold hkcOwn; rw [← hhkc]; iexact Hd
  icases rtHeldBLN_hkc γB P b rtx rv d $$ [$Hh $Hd] with ⟨Hh, Hd, %Hag⟩
  obtain ⟨rfl, HhR⟩ := Hag
  have hv := vOf_meta_sel hci hks HhR Hm
  -- the return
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

end reads

end EtcdGrove
end Perennial
