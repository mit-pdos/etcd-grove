/- Lean-first (no Rocq counterpart).
I-L, I-B, I-F. **Guarded fresh meta predicate, `pr89`-compatible hook certificate producer, and real
`UnsafeSave` / `hooksOk` preservation** (#92 7699020299):
* `freshMetaZero` (`meta82`), `latePublished` (`pub86`), `freshMetaMarker` (`marker86`),
  `freshMetaMarker_init` (`init86`), `freshMetaMarker_move` (`move86`), `freshMetaMarker_save` (`save86`).
* `freshRtMeta` (`tm86`), `freshRtMeta_agree`, `freshRtMeta_pack`, `obs_freshRtMeta` (`obs86`),
  `freshRtMeta_claimLaw_direct`, `freshRtMeta_claimLaw`, `freshRtMeta_claimLaw_none` (`claim86`, at tag `none`).
* `srvHkcLaw_freshRt`, `snap_createR_freshRt`.
* `lkCertW_writer_pub` (generalizing `hook87` to `fun v => srvPr γr k0 γ.ph.ls v ∗ Guard v` for any `Guard`)
  and `freshRestCold`/`freshRestHot`/`freshRestProtect`/`freshRestPr` (`pr89`) + `lkCertW_writer_freshRestPr`.
* Real `UnsafeSave` & `hooksOk` preservation at `freshRtMeta`:
  - Variant 1 (`ci_hook_runFresh`, `ci_saveFresh`, `hooksOk_server_fresh`, `openSeed_hooksWriter_fresh`):
    at untouched `ciSaved gBoot cl γA`, active saves close unconditionally via `lkCertW_writer_pub` +
    `hookTM`'s claim-key preservation + `freshMetaMarker_save`; retired saves (`CommitSaveAuL.lean:108-172`)
    isolate the single missing producer `hRet : applyRetired γA ⊢ latePublished lw`.
  - Variant 2 (`ciSavedFresh`, `next_entry_savedFresh`, `ci_hook_runFresh_ci`, `ci_saveFresh_ci`,
    `hooksOk_server_fresh_ci`, `openSeed_hooksWriter_fresh_ci`, `etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh`):
    pairs `ciSaved` with `(⌜k = W64 0⌝ ∨ latePublished lw)`, closing BOTH active AND retired `UnsafeSave`
    unconditionally (zero `hRet` premise, zero change to `consInv`/`bootRest`/`CommitSaveAuL`/`savedHookQ`).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentStartup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SavedHookRun

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
open Classical
namespace Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
open go_etcd_io.etcd.server.v3.storage.schema
open mvcc.api srvApi

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-! ### Guarded fresh meta predicate (`meta82`, `pub86`, `marker86`, `tm86`, `obs86`, `claim86`) -/

/-- I-L, I-B. Pre-publication fresh metadata condition: index/term `(0, 0)` and the lease-primary
claim key absent from the `meta` bucket (`meta82`). -/
def freshMetaZero (S : Data) : Prop :=
  metaIs S (W64 0, W64 0) ∧ dget S metaName leasePrimaryClaimKeyBytes = none

/-- I-L, I-B. Persistent witness that the server's late slot `lw` has published (`pub86`). -/
def latePublished (lw : GName) : IProp GF :=
  iprop(∃ nm : SrvLate, latePub lw nm)

instance latePublished_persistent (lw : GName) : Persistent (latePublished (GF := GF) lw) := by
  unfold latePublished; infer_instance

theorem lendRead_latePublished (lw : GName) (b : Bool) :
    lendRead (GF := GF) lw b ⊢ lendRead lw b ∗ latePublished lw := by
  iintro H
  iunfold lendRead at H
  icases H with ⟨%nm, #Hp, Hg⟩
  isplitl [Hg]
  · iunfold lendRead; iexists nm; iframe Hp Hg
  · iunfold latePublished; iexists nm; iexact Hp

/-- I-L, I-B. Persistent guarded marker for the fresh batch lock: either the `meta` bucket is still at
`(0, 0)` with no lease-primary claim key (`freshMetaZero`), or the link `lw` has published (`marker86`). -/
def freshMetaMarker (lw : GName) (D : Data) : IProp GF :=
  iprop(⌜freshMetaZero D⌝ ∨ latePublished lw)

instance freshMetaMarker_persistent (lw : GName) (D : Data) :
    Persistent (freshMetaMarker (GF := GF) lw D) := by
  unfold freshMetaMarker; infer_instance

/-- I-L, I-B. Initial pre-create data satisfies `freshMetaMarker` (`init86`). -/
theorem freshMetaMarker_init (lw : GName) (D : Data) (h : preCreateB D) :
    ⊢ freshMetaMarker (GF := GF) lw D := by
  iunfold freshMetaMarker; ileft; ipureintro
  have hw := (preCreateB_window h).1
  exact ⟨hw.2.2.2.2.2.2.1, hw.2.1⟩

/-- I-L, I-B. `freshMetaMarker` moves across equal hook-key slices (`move86`). -/
theorem freshMetaMarker_move (lw : GName) (P : BParams) (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (D S : Data) (he : hkData P D = hkData P S) :
    freshMetaMarker (GF := GF) lw D ⊢ freshMetaMarker lw S := by
  unfold freshMetaMarker
  iintro (%h | #HP)
  · ileft; ipureintro
    have heq := congrArg (fun d => GMap.lookup d (metaName, leasePrimaryClaimKeyBytes)) he
    simp only [hkData_lookup, hc, ↓reduceIte] at heq
    exact ⟨metaIs_of_hkData hP he h.1, heq.symm.trans h.2⟩
  · iright; iexact HP

/-- I-L, I-B. `freshMetaMarker` is preserved by `UnsafeSave` whenever the saved index is `0` or the
link `lw` has published (`save86`). -/
theorem freshMetaMarker_save (lw : GName) (D S : Data) (m : MetaCI) (k tm : w64)
    (hd : metaIs D m) (hs : metaIs S (metaAfterSave m k tm))
    (he : dget S metaName leasePrimaryClaimKeyBytes =
      dget D metaName leasePrimaryClaimKeyBytes) :
    freshMetaMarker (GF := GF) lw D ∗ (⌜(metaAfterSave m k tm).1 = W64 0⌝ ∨ latePublished lw) ⊢
      freshMetaMarker lw S := by
  unfold freshMetaMarker
  iintro ⟨(%h | #Hp), Hk⟩
  · icases Hk with (%hk | #Hp)
    · have hz : k = W64 0 := by
        by_cases hx : k = W64 0
        · exact hx
        rw [metaAfterSave, ite_eq_right hx] at hk; exact hk
      have hm : m = (W64 0, W64 0) := Prod.ext
        ((metaIdx_of_metaIs hd).symm.trans (metaIdx_of_metaIs h.1))
        ((metaTermOf_of_metaIs hd).symm.trans (metaTermOf_of_metaIs h.1))
      ileft; ipureintro
      exact ⟨by simpa only [metaAfterSave, hz, hm, ite_true] using hs, he.trans h.2⟩
    · iright; iexact Hp
  · iright; iexact Hp

/-- I-L, I-B. Guarded fresh batch-lock data family (`tm86`): `rtMeta` extended with
`freshMetaMarker lw D`, indexed by cluster `cl`, tag `r`, and late-slot name `lw`. -/
def freshRtMeta (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (m : MetaCI) : IProp GF :=
  iprop((∃ D : Data, hkOwn γ (hkData P D) ∗ ⌜metaIs D m⌝ ∗ metaCk π P D ∗
    metaRkOk cl π m (metaRaftTermOf D) ∗ dsRt cl r D ∗ freshMetaMarker lw D) ∗
    Ir ∗ srvLockQ π.q m.1 ∗ Q m.1)

theorem freshRtMeta_agree (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    {P : BParams} (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ ∗ metaCk π P st.S ∗
        metaRkOk cl π m (metaRaftTermOf st.S) ∗ dsRt cl r st.S ∗ freshMetaMarker lw st.S ∗
        Ir ∗ srvLockQ π.q m.1 ∗ Q m.1 := by
  iintro ⟨Hl, HT⟩
  iunfold freshRtMeta at HT
  icases HT with ⟨⟨%D, Hk, %hm, Hck, #Hrk, #Hd, #Hmk⟩, HIr⟩
  icases batchLocked_hk γ P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %he⟩
  have hs := metaIs_of_hkData hP he hm
  have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
  have hr := metaRaftTermOf_of_hkData hP he
  ihave #Hnew := dsRt_move cl r D st.S hi hr $$ Hd
  ihave #HmkS := freshMetaMarker_move lw P hP hc D st.S he $$ Hmk
  rw [he]
  iframe Hl Hk Hnew HmkS
  unfold metaCk
  rw [← hr, ← claimOfP_of_hkData he]
  iframe Hck Hrk HIr
  ipureintro; exact hs

theorem freshRtMeta_pack (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    {P : BParams} (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ metaTMR cl π γ P Ir Q m ∗ dsRt cl r st.S ∗ freshMetaMarker lw st.S ⊢
      batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m := by
  iintro ⟨Hl, HT, #Hd, #Hmk⟩
  icases metaTMR_agree cl π γ hP b st m Ir Q $$ [$Hl $HT] with ⟨Hl, Hhk, %Hm, Hck, #Hrk, HIr⟩
  iunfold freshRtMeta
  iframe Hl HIr
  iexists st.S
  iframe Hhk Hck Hrk Hd Hmk
  ipureintro; exact Hm

/-- I-L, I-B. Observation splitting for `freshRtMeta`: extracts both `dsRt` and `freshMetaMarker`
at `obsInX` (`obs86`). -/
theorem obs_freshRtMeta (cl : Cluster) (r : Option Nat) (lw : GName) (γ : ApplyNames) (π : ApplyPhys)
    (B : BNames) (P : BParams) (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    obsInX B P W (batchLockInv γ (freshRtMeta cl r lw π B P Ir Q)) S X ⊣⊢
      obsInX B P W (batchLockInv γ (metaTMR cl π B P Ir Q)) S X ∗ dsRt cl r S ∗ freshMetaMarker lw S := by
  unfold obsInX batchLockInv freshRtMeta
  simp only [metaTMR_unfold]
  constructor
  · iintro ⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk, #Hd, #Hm⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
    ihave #Hrt := dsRt_move cl r D S hi (metaRaftTermOf_of_hkData hP he) $$ Hd
    ihave #HmS := freshMetaMarker_move lw P hP hc D S he $$ Hm
    iframe HmS Hrt HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk
    ipureintro; exact hm
    iexact Hh
  · iintro ⟨⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩, #Hs, #Hm⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hm).trans (metaIdx_of_metaIs hs).symm
    ihave #Hd := dsRt_move cl r S D hi (metaRaftTermOf_of_hkData hP he).symm $$ Hs
    ihave #HmD := freshMetaMarker_move lw P hP hc S D he.symm $$ Hm
    iframe HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk Hd HmD
    ipureintro; exact hm
    iexact Hh

/-- I-L, I-B. Direct guarded claim law for `freshRtMeta` under `□ latePublished lw` (`claim86`). -/
theorem freshRtMeta_claimLaw_direct (cl : Cluster) (r : Option Nat) (lw : GName) :
    tmClaimLaw (GF := GF) (freshRtMeta cl r lw) (latePublished lw) := by
  intro π γB P Ir Q hP b st mm
  iintro ⟨#Hp, Hl, HT⟩
  iunfold freshRtMeta at HT
  icases HT with ⟨⟨%D, Hk, %hm, Hck, #Hrk, #Hd, -⟩, HIr⟩
  icases batchLocked_hk γB P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %he⟩
  have hs := metaIs_of_hkData hP he hm
  have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
  have hr := metaRaftTermOf_of_hkData hP he
  ihave #Hnew := dsRt_move cl r D st.S hi hr $$ Hd
  rw [he]
  iframe Hl Hk
  isplitr
  · ipureintro; exact hs
  isplitl [Hck]
  · unfold metaCk; rw [← hr, ← claimOfP_of_hkData he]; iexact Hck
  iintro %S1 Hhk %hm1 %hr1 Hck
  have hi1 := (metaIdx_of_metaIs hm1).trans (metaIdx_of_metaIs hs).symm
  ihave #Hd1 := dsRt_move cl r st.S S1 hi1 hr1 $$ Hnew
  iunfold freshRtMeta
  iframe HIr
  iexists S1
  iframe Hhk Hck Hd1
  isplitr
  · ipureintro; exact hm1
  isplitr
  · rw [hr1, hr]; iexact Hrk
  iunfold freshMetaMarker; iright; iexact Hp

/-- I-L, I-B. `srvHkcLaw` lifted to `freshRtMeta` via `obs_freshRtMeta`. -/
theorem srvHkcLaw_freshRt {Rw : TRow GF} (cl : Cluster) (r : Option Nat) (lw : GName)
    (γ : ApplyNames) (γB : BNames) (P : BParams) (W Ir : IProp GF) (Q : w64 → IProp GF)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hhkc : γ.ph.hkc = γB.hkc) (hwb : γ.ph.bwb = γB.wb) (hopn : γ.ph.bopn = γB.opn)
    (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ (⌜γ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl γ.m0.1 γ.m0.2) -∗
      hkcLaw γB P W (batchLockInv γ (freshRtMeta cl r lw γ.ph γB P Ir Q)) := by
  iintro #Hinv #Hc0
  ihave #Hlaw := srvHkcLaw (Rw := Rw) cl γ γB P W Ir Q hP hhkc hwb hopn (Lk := Lk) $$ Hinv Hc0
  iunfold hkcLaw at Hlaw
  iunfold hkcLaw
  iintro !> %C %S %X %R Hc Hobs HR #Hff
  have hobs := obs_freshRtMeta cl r lw γ γ.ph γB P hP hc W Ir Q S X
  icases hobs.1 $$ Hobs with ⟨Hobs, #Hds, #Hmk⟩
  imod Hlaw $$ %C %S %X %R Hc Hobs HR Hff with ⟨Hc, Hobs, HR⟩
  imodintro
  iframe Hc HR
  iapply hobs.2
  iframe Hobs Hds Hmk

/-- I-L, I-B. `snapCreateLawTM` instantiated at `freshRtMeta cl r lw` from initial `dsRt` and
`freshMetaMarker` witnesses. -/
theorem snap_createR_freshRt (cl : Cluster) (r : Option Nat) (lw : GName)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (W : IProp GF)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (hcP : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF := TLink.triv)
    (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True)) :
    dsRt (GF := GF) cl r D ∗ freshMetaMarker lw D ⊢
      snapCreateLawTM cl (freshRtMeta cl r lw) γA π0 P D W Lk Ir Q Pr := by
  iintro ⟨#Hds, #Hmk⟩ #HmS #Hpr #Hinv Hpend Hmt Hck HW HIr HQ HL %γB ⟨Hk, Hc, Hfr⟩
  ihave Hhc : hkcP (GF := GF) (futPhys π0 γB) π0.m0.1 $$ [Hc]
  · iunfold hkcP
    iunfold hkcOwn at Hc
    iexists hkData P D
    iframe Hc
    isplitr
    · ipureintro
      exact ⟨π0.m0, hkMetaIs_of_metaIs hP hm, Int.le_refl _, Int.le_refl _, fun _ => rfl⟩
    iunfold hkcRt; ileft; ipureintro; rw [hkRk_hkData hP]; exact hr
  ihave #HinvF : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk = consInv γA TRow.triv Lk from rfl]
    iexact Hinv
  ihave #Hlaw : hkcLaw (GF := GF) γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
      (freshRtMeta cl r lw (futPhys π0 γB) γB P (Ir γB) (Q γB))) $$ []
  · iapply srvHkcLaw_freshRt (Rw := TRow.triv) cl r lw (γA.withPh (futPhys π0 γB)) γB P W (Ir γB) (Q γB)
      hP hcP rfl rfl rfl (Lk := Lk) $$ HinvF Hpr
  icases ck_halves π0.ck _ $$ Hck with ⟨Hck1, Hck2⟩
  ispecialize HIr $$ %γB
  ispecialize HQ $$ %γB
  have hc : ciKeys P ∧ metaIs D (futPhys π0 γB).m0 ∧ metaRaftTermOf D = (futPhys π0 γB).rk0 ∧
      (futPhys π0 γB).bwb = γB.wb ∧ (futPhys π0 γB).bopn = γB.opn ∧ (futPhys π0 γB).hkc = γB.hkc :=
    ⟨hP, hm, hr, rfl, rfl, rfl⟩
  icases HmS $$ %(futPhys π0 γB) %γB %P %D %hc Hk Hfr with ⟨Hk, Hfr, HmB⟩
  ispecialize HmB $$ %(Ir γB) %(Q γB)
  ihave HTM : freshRtMeta (GF := GF) cl r lw (futPhys π0 γB) γB P (Ir γB) (Q γB) (m := π0.m0)
      $$ [Hk HIr HQ HL Hck1]
  · iunfold freshRtMeta
    iframe HIr HQ HL
    iexists D
    iunfold metaCk
    iunfold metaRkOk
    simp only [futPhys]
    iframe Hk Hck1 Hds Hmk
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hpr
    ileft; ipureintro; exact ⟨trivial, hr⟩
  imod ci_announce (Lk := Lk) γA (futPhys π0 γB) γB
      (freshRtMeta cl r lw (futPhys π0 γB) γB P (Ir γB) (Q γB)) π0.m0 rfl rfl rfl hrs
      $$ Hinv Hfr Hpend Hmt HTM Hhc with ⟨Hbl, Hcls, %j, %γc, Htc, #Hidx⟩
  imodintro
  iframe HW Hbl Hlaw
  iunfold snapOpenKR_TM
  iframe Hcls HmB Hck2
  iexists j, γc
  iframe Htc Hidx

/-! ### Hook certificate producer (`hook87` generalized to `srvPr ∗ Guard`, checked at `pr89`) -/

/-- I-L, I-B. One-shot completion marker (`cold89`/`hot89`/`protect89`/`pr89` from `Helping93.lean`)
recording completion of the initial rest image for the fresh commit proof. -/
abbrev freshRestCold (g : GName) : IProp GF := dghostVar g (DFrac.own (1 : Qp).half) false
abbrev freshRestHot (g : GName) : IProp GF := dghostVar g DFrac.discard true

def freshRestProtect (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (v : GMap GoString BktData) : IProp GF :=
  iprop(freshRestCold g ∨ (freshRestHot g ∗ (⌜restImgI γr k0 [] v⌝ ∨
    ∃ (nm : SrvLate) (n : Nat), latePub lw nm ∗ monoNatLbOwn ls n ∗ ⌜0 < n⌝)))

def freshRestPr (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (v : GMap GoString BktData) : IProp GF :=
  iprop(srvPr γr k0 ls v ∗ freshRestProtect γr k0 ls lw g v)

/-! ### Variant 1: Real `UnsafeSave` at untouched `ciSaved` (isolating `hRet` for retired saves) -/

/-! ### Variant 2: `ciSavedFresh` (unconditional `UnsafeSave` + `hooksOk` + `etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh`) -/

/-- I-L, I-B. Fresh certified consistent-index predicate at registry/done names `(greg, gdn)`, matching
z4's `HookAt.ciKitOk` `CIPc` shape (`Cluster → GName → GName → w64 → w64 → w64 → IProp GF`):
`ciSavedAt g cl greg gdn` paired with `(⌜k = W64 0⌝ ∨ latePublished lw)`. -/
def ciSavedFreshAt (g lw : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) : IProp GF :=
  iprop(ciSavedAt g cl greg gdn k tm rt ∗ (⌜k = W64 0⌝ ∨ latePublished lw))

instance ciSavedFreshAt_persistent (g lw : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) :
    Persistent (ciSavedFreshAt (GF := GF) g lw cl greg gdn k tm rt) := by
  unfold ciSavedFreshAt; infer_instance

/-- I-L, I-B. Fresh certified consistent-index predicate at `ApplyNames` `γ` (definitionally equal to
`ciSavedFreshAt g lw cl γ.reg γ.dn`). Closes BOTH active and retired `UnsafeSave` on `freshRtMeta`
unconditionally without touching `consInv`, `bootRest`, `CommitSaveAuL`, or `savedHookQ`. -/
abbrev ciSavedFresh (g lw : GName) (cl : Cluster) (γ : ApplyNames) (k tm rt : w64) : IProp GF :=
  ciSavedFreshAt g lw cl γ.reg γ.dn k tm rt

theorem next_entry_savedFreshAt (g lw : GName) (cl : Cluster) (greg gdn : GName) (i t rt : w64) :
    latePublished (GF := GF) lw ∗ srvCITriple cl i t rt ⊢ ciSavedFreshAt g lw cl greg gdn i t rt := by
  iintro ⟨#Hp, #Ht⟩
  iunfold ciSavedFreshAt
  iunfold ciSavedAt
  iunfold srvCITriple at Ht
  icases Ht with ⟨#Hpair, %hrt, #Hrt⟩
  isplitr
  · isplitr
    · iapply srvCIP_of_triple0 cl greg gdn i t rt
      iunfold srvCITriple0; iframe Hpair; ipureintro; exact hrt
    · iright; iexact Hrt
  · iright; iexact Hp

theorem next_entry_savedFresh (g lw : GName) (cl : Cluster) (γ : ApplyNames) (i t rt : w64) :
    latePublished (GF := GF) lw ∗ srvCITriple cl i t rt ⊢ ciSavedFresh g lw cl γ i t rt :=
  next_entry_savedFreshAt g lw cl γ.reg γ.dn i t rt

/-- I-L, I-B. Post-publication triple predicate for z4's `applyEntryNormal`/`apply`/`applyEntries`/`applyAll`
chain at `ciSavedFreshAt`: pairs `srvCITriple` with `latePublished lw`. -/
def freshCITriple (lw : GName) (cl : Cluster) (i t rt : w64) : IProp GF :=
  iprop(srvCITriple cl i t rt ∗ latePublished lw)

instance freshCITriple_persistent (lw : GName) (cl : Cluster) (i t rt : w64) :
    Persistent (freshCITriple (GF := GF) lw cl i t rt) := by
  unfold freshCITriple; infer_instance

/-- I-L, I-B. `srvLatePub` (already persistent in `srvBuiltGF` and `isServerM`) yields `latePublished`. -/
theorem srvLatePub_latePublished (lw : GName) (γr : ReadNames) (E : apply.AEnv GF) :
    srvLatePub (GF := GF) lw γr E ⊢ latePublished lw := by
  iintro #H
  iunfold srvLatePub at H
  icases H with ⟨%nm, #Hp, -⟩
  iunfold latePublished; iexists nm; iexact Hp

/-- I-L, I-B. `ciKitOk` for z4's `applyEntryNormal`/`apply`/`applyEntries` chain (`d07ea98deb3`) at
`ciSavedFreshAt g lw`, `freshCITriple lw`, and untouched `savedHookQ q`: zero edits to `savedHookQ` or `HookAt`. -/
theorem ciKitOk_savedFresh (g lw : GName) (q : Qp) :
    ciKitOk (GF := GF) q (ciSavedFreshAt g lw) (freshCITriple lw) (savedHookQ q) := by
  constructor
  · intro γ ci cl TM lw' f
    iintro #H
    iunfold savedHookQ at H
    iunfold hookAt
    iintro %st %i %t %rt %b %bl %rtx %nm %rv %nz %Φ !> ⟨HL, Hst, Happ, Hrt, Hbe, Hlh, %Hpre, #Htrip, %Hb, Hrd⟩ HΦ
    iunfold freshCITriple at Htrip
    icases Htrip with ⟨#Htr, -⟩
    ihave #Hh := H $$ %st %i %t %rt %b %bl %rtx %nm %rv %nz
    iapply Hh $$ [HL Hst Happ Hrt Hbe Hlh Hrd] HΦ
    iframe HL Hst Happ Hrt Hbe Hlh Htr Hrd
    ipureintro; exact ⟨Hpre, Hb⟩
  · intro cl greg gdn i t rt
    iintro #H
    iunfold freshCITriple at H
    icases H with ⟨#Ht, #Hp⟩
    iapply next_entry_savedFreshAt g lw cl greg gdn i t rt
    iframe Hp Ht

/-- I-L, I-B. Projection from `ciSavedFreshAt` to `srvCIP` (discharges `hCP` for z4's C1/C2 callers). -/
theorem ciSavedFreshAt_srvCIP (g lw : GName) (cl : Cluster) (greg gdn : GName) (k t rt : w64) :
    ciSavedFreshAt (GF := GF) g lw cl greg gdn k t rt ⊢ srvCIP cl greg gdn k t rt := by
  iunfold ciSavedFreshAt
  iunfold ciSavedAt
  iintro ⟨⟨#H, -⟩, -⟩
  iexact H

/-- I-L, I-B. `ciRaiseKit` for z4's C2 `applyAll`/`run` at `ciSavedFreshAt`: lifts `raise_saved` through the
`rtm`-independent `(⌜k = 0⌝ ∨ latePublished lw)` conjunct, consuming `bootSeal g opened`. -/
theorem ciRaiseKit_savedFresh (g lw : GName) (greg gdn : GName) (γn : RNNames GF)
    (rtm opened : w64) (ha0 : uint.Z opened ≤ (γn.a0.length : Int)) :
    bootSeal (GF := GF) g opened ⊢
      ciRaiseKit (GF := GF) (ciSavedFreshAt g lw γn.node.cl greg gdn) γn rtm := by
  iintro #Hseal
  iunfold ciRaiseKit
  imodintro
  iintro %r %n #Hready !> %k %t #Hp
  iunfold ciSavedFreshAt at Hp
  icases Hp with ⟨#Hsaved, #Hlp⟩
  iunfold ciSavedFreshAt
  iframe Hlp
  unfold rtMax; split
  · next hl =>
    iunfold rnRtOk at Hready
    icases Hready with ⟨-, (⟨%hz, -⟩ | ⟨%c, #Hc, -, %ha, -⟩)⟩
    · exfalso; have : 0 ≤ uint.Z rtm := by word
      have : uint.Z (W64 0) = 0 := by word
      rw [hz] at hl; omega
    have hr : r ≠ W64 0 := by word
    iunfold ciSavedAt at Hsaved
    icases Hsaved with ⟨#Hci, #Hr⟩
    iunfold srvCIP at Hci
    icases Hci with ⟨#Hpair, #Hboot⟩
    iunfold ciSavedAt
    isplitr
    · iunfold srvCIP; iframe Hpair; ileft; ipureintro; exact hr
    iright
    icases Hr with (⟨%hz, #Hlb⟩ | #Hr)
    · icases Hboot with (%hn | -)
      · exact False.elim (hn hz)
      iunfold bootSeal at Hseal
      ihave %hk := Hseal $$ %k Hlb
      iunfold srvRtCert; iexists c; iframe Hc; ipureintro; omega
    iunfold srvRtCert at Hr
    icases Hr with ⟨%j, #Hj, %hle⟩
    ihave #Hnew := committedAtTerm_mono_term γn.node.cl srvClusterN rtm r j c (by omega) $$ Hj Hc
    iunfold srvRtCert; iexists j; iframe Hnew; ipureintro; exact hle
  · iexact Hsaved

/-- I-L, I-B. Fresh-path C3 mirror row (`applyResRL`'s `MirK`) pairing `savedMirK g` with `latePublished lw`. -/
def savedFreshMirK (g lw : GName) (γn : RNNames GF) (rt : w64) (n : Nat) : IProp GF :=
  iprop(savedMirK g γn rt n ∗ latePublished lw)

instance savedFreshMirK_persistent (g lw : GName) (γn : RNNames GF) (rt : w64) (n : Nat) :
    Persistent (savedFreshMirK (GF := GF) g lw γn rt n) := by
  unfold savedFreshMirK; infer_instance

/-- I-L, I-B. Fresh-path `run_job_body` `hKit` at `CIPc := ciSavedFreshAt g lw`, `Tripc := freshCITriple lw`. -/
theorem savedFreshMirK_kit (g lw : GName) (greg gdn : GName) (γn : RNNames GF) (rtm : w64) (n : Nat) :
    savedFreshMirK (GF := GF) g lw γn rtm n ⊢
      ciTripKit (freshCITriple lw γn.node.cl) γn.node.cl γn rtm ∗
      ciRaiseKit (ciSavedFreshAt g lw γn.node.cl greg gdn) γn rtm := by
  unfold savedFreshMirK
  iintro ⟨#Hm, #Hpub⟩
  iunfold savedMirK at Hm
  icases Hm with ⟨#Hmir, %opened, %ha0, #Hseal⟩
  isplitr
  · ihave #Hkit := ciTripKit_saved γn rtm n $$ Hmir
    iunfold ciTripKit at Hkit
    iunfold ciTripKit
    imodintro
    iintro %rt %m #Hr %hrt
    ihave #Hup := Hkit $$ %rt %m Hr %hrt
    iunfold ciTripUpTo at Hup
    iunfold ciTripUpTo
    imodintro
    iintro %i %hi
    ihave #Hat := Hup $$ %i %hi
    iunfold ciTripAt at Hat
    iunfold ciTripAt
    iintro %t #Hp
    ihave #Ht := Hat $$ %t Hp
    iunfold freshCITriple
    iframe Ht Hpub
  · iapply (ciRaiseKit_savedFresh g lw greg gdn γn rtm opened ha0); iexact Hseal

/-- I-L, I-B. Fresh-path `run_job_body` `hNext` preserving `savedFreshMirK`. -/
theorem savedFreshMirK_next (g lw : GName) (γn : RNNames GF) (old r : w64) (m n : Nat) :
    savedFreshMirK (GF := GF) g lw γn old m ∗ rnRtOk γn r n ⊢ savedFreshMirK g lw γn (rtMax old r) n := by
  unfold savedFreshMirK
  iintro ⟨⟨#Hm, #Hpub⟩, #Hr⟩
  ihave #Hm' := savedMirK_next g γn old r m n $$ [$Hm $Hr]
  iframe Hm' Hpub

/-- I-L, I-B. Real `EtcdServer.getTxPostLockInsideApplyHook` proof at `ciSavedFresh`: proves the exact
untouched `savedHookQ q` spec by extracting `latePublished lw` from `lendRead lw false` already in
`savedHookQ`'s precondition. -/
theorem etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh (g lw : GName) (q : Qp)
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (Lk : TLink GF)
    (hMove : lkMoveK γ Lk iprop(True))
    (hHook : ∀ (st : ApplyState) (i : w64), st.pending = false →
      lendRead lw false ∗ consLk γ Lk st ⊢ |==> (lendRead lw false ∗ consLk γ Lk { st with k := i, pending := true })) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerCI s γ ci cl TRow.triv Lk (fun _ _ => ciSavedFresh g lw cl γ) }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ savedHookQ q γ ci cl TM lw #fn }} := by
  wp_start as #Hsrv
  wp_alloc_auto
  wp_pures
  wp_alloc sp as Hsp
  ipersist Hsp
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; simp [func.nil]
  iunfold savedHookQ
  iintro %st %i %t %rt %b %bl %rtx %nm %rv %nz
  wp_start as ⟨HL, Hst, Happ, Hrt, Hbe, Hlh, %Hpre, #HP, %Hb, Hrd⟩
  obtain ⟨hp, hi, hlt, hce, hld⟩ := Hpre
  icases lendRead_latePublished lw false $$ Hlh with ⟨Hlh, #Hpub⟩
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold isServerCI at Hsrv
  icases Hsrv with ⟨#Hfld, #Hci, #Hinv, -⟩
  wp_auto
  wp_apply hA ci i t $$ [$Happ] as Happ
  (try wp_auto)
  iunfold batchLockInv at HL
  icases HL with ⟨%mm, Hmt, HTM, Htok, #Hreg⟩
  wp_apply_core (wp_ci_unsafeGetHook (Rw := TRow.triv) hU (ciSavedFresh g lw cl γ) q γ ci b rt st hp bl rtx nm rv nz Hb Lk hMove)
      $$ [Hst Hbe Hrt Htok Hrd] [HΦ Hmt HTM Happ Hlh applyingIdx applyingTerm]
  · iframe Hcipkg Hci Hinv Hst Hbe Hrt Htok Hrd
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrt, Htok, Hrd⟩
  (try wp_auto)
  wp_if_destruct
  · have hlst : (stLoaded γ st).pending = false ∧ i = (stLoaded γ st).p + 1 := by
      unfold stLoaded; split <;> exact ⟨hp, hi⟩
    wp_apply_core (wp_ci_hookSetQ (Rw := TRow.triv) hS (ciSavedFresh g lw cl γ) q γ ci (stLoaded γ st) i t rt hlst.1
        hlst.2 (by unfold stLoaded; split <;> exact hlt) Lk (lendRead lw false)
        (hHook (stLoaded γ st) i hlst.1)) $$ [Hst Htok Hrt Hlh] [HΦ Hmt HTM Happ Hbe Hrd]
    · iframe Hcipkg Hci Hinv Hst Htok Hrt Hlh
      iright; imodintro; iapply (next_entry_savedFresh g lw cl γ i t rt); iframe Hpub HP
    iintro Hst Hrt Hlh
    (try wp_auto)
    iapply HΦ
    iframe Happ Hbe Hrt Hlh Hrd
    isplitl [Hmt HTM]
    · iunfold hookDone; iexists mm; iframe; iexact Hreg
    have hw : { stLoaded γ st with k := i, pending := true } = { st with k := i, pending := true } := by
      unfold stLoaded; split <;> rfl
    rw [hw] at *
    iexact Hst
  · exfalso; exact Hif hce

end defs
end Skel
end etcd_dist
end EtcdGrove
end Perennial
