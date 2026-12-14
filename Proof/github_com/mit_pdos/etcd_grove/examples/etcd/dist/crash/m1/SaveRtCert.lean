/- Lean-first (no Rocq counterpart).
I-L, I-B, I-F. **`rtMeta`, real `UnsafeSave` (unchanged-index & raised-term), and hook observation**
(Slice B cut 1, #92 7693096177):
* `rtMeta`, `rtMeta_agree`, `rtMeta_pack`, `obs_rtMeta`, `commit_rtMeta`: wraps `metaTMR`'s batch-lock
  hook data with `dsRt cl r D` without modifying `metaTMR` (in the type reach of `bootstrap.wp_proof*`).
* `ci_hook_runRt`, `ci_saveRtG`, `ci_saveRt`, `hooksOk_server_rt`, `openSeed_hooksWriter_rt`: real
  `consistentIndex.UnsafeSave.spec` proofs at `ciSaved gBoot cl γA` and `rtMeta`, preserving `dsRt`
  on both unchanged-index (`k = 0 ∨ rt = 0`) and changed-index (`k ≠ 0 ∧ rt ≠ 0`) saves.
* `seedSaved`, `seedSaved_last`, `seedAtHook`, `seedPkRt`, `openTag`, `openTag_seed`, `commit35_step`,
  `savedLast`, `commit35_registered`, `commit35_open`, `saved_restart_term_commit`: hook-observation
  and `kbStageB` commit laws over `rtMeta`.
* `wp_save_unchanged_and_raised`: end-to-end test confirming unchanged-index `UnsafeSave` before
  `SetRaftTerm` (`rt = 0`), followed by `wp_boot_setRaftTerm` (`0 → rt`), followed by unchanged-index
  `UnsafeSave` after `SetRaftTerm`, all preserving `dsRt` and `rtMeta`.

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.BornHkReal
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCluster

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
open mvcc.api srvApi

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- I-L, I-B. Same hook data and same batch-lock witness as `metaTMR`, carrying its `dsRt` certificate.
Leaves `metaTMR` untouched. -/
def rtMeta (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (m : MetaCI) : IProp GF :=
  iprop((∃ D : Data, hkOwn γ (hkData P D) ∗ ⌜metaIs D m⌝ ∗ metaCk π P D ∗
    metaRkOk cl π m (metaRaftTermOf D) ∗ dsRt cl r D) ∗ Ir ∗ srvLockQ π.q m.1 ∗ Q m.1)

theorem rtMeta_agree (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) {P : BParams}
    (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ rtMeta cl r π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ ∗ metaCk π P st.S ∗
        metaRkOk cl π m (metaRaftTermOf st.S) ∗ dsRt cl r st.S ∗ Ir ∗ srvLockQ π.q m.1 ∗ Q m.1 := by
  iintro ⟨Hl, HT⟩
  iunfold rtMeta at HT
  icases HT with ⟨⟨%D, Hk, %hm, Hck, #Hrk, #Hd⟩, HIr⟩
  icases batchLocked_hk γ P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %he⟩
  have hs := metaIs_of_hkData hP he hm
  have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
  have hr := metaRaftTermOf_of_hkData hP he
  ihave #Hnew := dsRt_move cl r D st.S hi hr $$ Hd
  rw [he]
  iframe Hl Hk Hnew
  unfold metaCk
  rw [← hr, ← claimOfP_of_hkData he]
  iframe Hck Hrk HIr
  ipureintro; exact hs

theorem rtMeta_pack (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) {P : BParams}
    (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ metaTMR cl π γ P Ir Q m ∗ dsRt cl r st.S ⊢
      batchLocked γ P b st ∗ rtMeta cl r π γ P Ir Q m := by
  iintro ⟨Hl, HT, #Hd⟩
  icases metaTMR_agree cl π γ hP b st m Ir Q $$ [$Hl $HT] with ⟨Hl, Hhk, %Hm, Hck, #Hrk, HIr⟩
  iunfold rtMeta
  iframe Hl HIr
  iexists st.S
  iframe Hhk Hck Hrk Hd
  ipureintro; exact Hm

/-- Use the two halves of the same hook data to extract `dsRt` at `obsInX`. -/
theorem obs_rtMeta (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys)
    (B : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    obsInX B P W (batchLockInv γ (rtMeta cl r π B P Ir Q)) S X ⊣⊢
      obsInX B P W (batchLockInv γ (metaTMR cl π B P Ir Q)) S X ∗ dsRt cl r S := by
  unfold obsInX batchLockInv rtMeta
  simp only [metaTMR_unfold]
  constructor
  · iintro ⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk, #Hd⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
    ihave #Hrt := dsRt_move cl r D S hi (metaRaftTermOf_of_hkData hP he) $$ Hd
    iframe Hrt HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk
    ipureintro; exact hm
    iexact Hh
  · iintro ⟨⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩, #Hs⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hm).trans (metaIdx_of_metaIs hs).symm
    ihave #Hd := dsRt_move cl r S D hi (metaRaftTermOf_of_hkData hP he).symm $$ Hs
    iframe HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk Hd
    ipureintro; exact hm
    iexact Hh

theorem commit_rtMeta (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys)
    (B : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    cmtLastLawR B P W (batchLockInv γ (metaTMR cl π B P Ir Q)) Pr KB Hk Last ⊢
    cmtLastLawR B P W (batchLockInv γ (rtMeta cl r π B P Ir Q)) Pr KB Hk Last := by
  unfold cmtLastLawR
  iintro #H !> %Dl %Dn %S %X HK Hlast Ho Hpr #Hh
  have he := obs_rtMeta cl r γ π B P hP W Ir Q S X
  icases he.1 $$ Ho with ⟨Ho, #Hrt⟩
  imod H $$ %Dl %Dn %S %X HK Hlast Ho Hpr Hh with ⟨HK, Hlast, Ho, Hpr⟩
  imodintro
  iframe HK Hlast Hpr
  iapply he.2
  iframe Ho Hrt

/-- Preserve provenance even if a save does not write either key. -/
def seedSaved (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys)
    (P : BParams) (B : BNames) (r : Option Nat) (S : Data) : IProp GF :=
  iprop(openSeedHk γr k0 γ π P B S ∗ dsRt γr.raft.raft.cl r S ∗
    ⌜uint.Z π.m0.1 ≤ uint.Z (metaIdx S)⌝)

instance seedSaved_persistent (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys)
    (P : BParams) (B : BNames) (r : Option Nat) (S : Data) :
    Persistent (seedSaved (GF := GF) γr k0 γ π P B r S) := by
  unfold seedSaved; infer_instance

theorem seedSaved_last (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (hH : storage.hooksParams P) (B : BNames) (r : Option Nat) (st st' : BSess) (hs : hookLastStep st st') :
    (iprop(□ seedSaved γr k0 γ π P B r st.S) : IProp GF) ⊢ □ seedSaved γr k0 γ π P B r st'.S := by
  have hi : metaIdx st'.S = metaIdx st.S := by
    rcases hs with rfl | ⟨vb, rfl⟩
    · rfl
    unfold metaIdx
    simp only [BSess.put]
    rw [dget_put]
    have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
    simp [hk]
  have ht : metaRaftTermOf st'.S = metaRaftTermOf st.S := by
    rcases hs with rfl | ⟨vb, rfl⟩
    · rfl
    exact metaRaftTermOf_put_other (S := st.S) (k := Perennial.EtcdGrove.schema.confStateKeyBytes) (v := vb) (by decide)
  iintro #H !>
  iunfold seedSaved at H
  icases H with ⟨#Hs, #Hrt, %hle⟩
  ihave #Hnew := openSeed_hHk γr k0 γ π P hH B st st' hs $$ []
  · iintro !>; iexact Hs
  ihave #Hrn := dsRt_move γr.raft.raft.cl r st.S st'.S hi ht $$ Hrt
  iunfold seedSaved
  iframe Hnew Hrn
  ipureintro; rwa [hi]

theorem seedAtHook (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (B : BNames) (r : Option Nat) (S : Data) (m : MetaCI) (hm : metaIs S m)
    (hle : uint.Z π.m0.1 ≤ uint.Z m.1) :
    (iprop(dsRt γr.raft.raft.cl r S ∗ □ (ilCert γr k0 (uint.nat π.m0.1) (rbData P S) m.1 ∨
      applyRetired (γ.withPh (futPhys π B)))) : IProp GF) ⊢ □ seedSaved γr k0 γ π P B r S := by
  iintro ⟨#Hrt, #Hhook⟩ !>
  ihave #Hk := openSeed_hHs γr k0 γ π P B S m hm $$ Hhook
  iunfold seedSaved
  iframe Hk Hrt
  ipureintro; rw [metaIdx_of_metaIs hm]; exact hle

abbrev seedPkRt (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (B : BNames) : IProp GF :=
  batchLockInv (γ.withPh (futPhys π B)) (rtMeta cl r (futPhys π B) B P (Ir B) (Q B))

/-! ### Real `UnsafeSave` at `ciSaved` and `rtMeta` (unchanged-index & changed-index) -/

section save
variable {gBoot : GName} {Rw : TRow GF} (cl : Cluster) (r : Option Nat)

theorem ci_hook_runRt (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HPr, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  icases rtMeta_agree (Ir := Ir) (Q := Q) cl r γA.ph γ hP b st mm $$ [$Hl $HTM] with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod regd_mt_ge (Lk := Lk) γA mm.1 $$ Hinv Hreg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (ciSaved gBoot cl γA) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend HΦ HIr Hck HPr]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iunfold lkCertW at Hlc
  iapply (commit_save_auL (Rw := Rw) γA mm _ Lk (fun m => iprop(Pr (rbData P st.S) ∗ □ Hc (rbData P st.S) m))
    (Pr (rbData P st.S))) $$ Hinv Hmt Hpend Hreg HPr [Hlc]
  · iintro HX; iapply Hlc $$ %(rbData P st.S) HX
  iintro %k %s %Hmono %Hok Hmt Hpend - #Hkd HRc
  ihave ⟨HPr, #HHc⟩ : iprop(Pr (rbData P st.S) ∗
      □ (Hc (rbData P st.S) (if k = W64 0 then mm.1 else k) ∨ applyRetired γA)) $$ [HRc]
  · icases HRc with (⟨HPr, #HHc⟩ | ⟨HPr, #HHr⟩)
    · iframe HPr; imodintro; ileft; iexact HHc
    · iframe HPr; imodintro; iright; iexact HHr
  isplitr
  · ipureintro; exact Hmono
  isplitr
  · iintro !> %hne
    ihave #Hact := Hb $$ %(rbData P st.S) %k %hne []
    · isimp only [ite_eq_right hne] at HHc
      iexact HHc
    ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
      Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hact $Ht]
    ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
      [$Hpkg $Hsch $Hact $Ht]
    iframe Hw Hwr
  iintro %tm %rtm #HP #HrsP HTM
  ihave %hrs := applyRegdF_rs γA $$ HregF
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  have hrb : rbData P st'.S = rbData P st.S := Hm'.2.2.2.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  ihave #HP0 : iprop(⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact hz
    iunfold ciSaved at Hp
    icases Hp with ⟨#Hp, -⟩
    iright; iintro !>; iexact Hp
  imod (hook_pairP (Lk := Lk) cl γA mm k tm rtm Hge Hmono) $$ Hinv Hreg Hmt HP0 with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    iunfold ciSaved at Hp
    icases Hp with ⟨-, (⟨%hz, -⟩ | #Hc)⟩
    · ileft; ipureintro; exact Or.inr hz
    iright; iexact Hc
  have hlow : uint.Z γA.ph.m0.1 ≤ uint.Z (metaAfterSave mm k tm).1 := by
    rw [metaAfterSave_fst]; split
    · exact Hge
    · next h => exact Int.le_trans Hge (Hmono h)
  ihave #HHk : iprop(□ Hk st'.S) $$ []
  · iapply (hHk st'.S (metaAfterSave mm k tm) Hm'.1 hlow)
    iframe Hrt
    rw [metaAfterSave_fst, hrb]; iexact HHc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases rtMeta_pack cl r γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR $Hrt] with ⟨Hl, HTMR⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HPr HHk
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend HregF
    isplitl [HTMR]
    · iexact HTMR
    iapply termOk_after_save $$ Htm Hkd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

theorem ci_saveRtG (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  unfold storage.saveSpec
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, HPr, %Hpre, Hpay⟩ HΦ
  imod batchLockInv_resolve (Lk := Lk) γA (rtMeta cl r γA.ph γ P Ir Q) γ P b st stop m u $$ [$Hinv $Hrl] Hbl Hl Hpay
    with ⟨#Hreg, Hbl, Hl, Hpay⟩
  iapply (ci_hook_runRt (gBoot := gBoot) (Rw := Rw) cl r hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st Lk Ir Q hQ
      Pr Hc Hk hHk Pb) $$ []
    [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HPr HHk Hpay
  ipureintro; exact hookSaveStep_of_run hH Hr

theorem ci_saveRt (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗
      inv applyN (consInv γA Rw Lk) ∗ regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  iapply ci_saveRtG (gBoot := gBoot) (Rw := Rw) cl r hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP hH Lk Ir Q hQ
    Pr Hc Hk hHk Pb
  iframe Hpkg Hsch Hcpkg Ht Hci Htp Hinv Hrl Hlc
  iintro !> %_ %_ %_ _; iexact Hb

end save

section hooks
variable {gBoot : GName} {Rw : TRow GF}

theorem hooksOk_server_rt (prv : Option Nat)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams)
    (W : backend.BNames → IProp GF) (bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF)
    (Hc : backend.BNames → GMap GoString backend.BktData → w64 → IProp GF)
    (Hs Hk : backend.BNames → backend.Data → IProp GF)
    (hHs : ∀ (γB : backend.BNames) (S : backend.Data) (m : MetaCI), metaIs S m → uint.Z π0.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl prv S ∗ □ (Hc γB (backend.rbData P S) m.1 ∨ applyRetired (γA.withPh (futPhys π0 γB)))) : IProp GF) ⊢ □ Hs γB S)
    (hHk : ∀ (γB : backend.BNames) (st1 st' : backend.BSess), hookLastStep st1 st' →
      (iprop(□ Hs γB st1.S) : IProp GF) ⊢ □ Hk γB st'.S)
    (Lk : TLink GF := TLink.triv) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (hQ : ∀ γB : backend.BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) := by
      exact fun _ => metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      □ (∀ γB : backend.BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (Pr γB) (Hc γB)) ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (rtMeta cl prv (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh) Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #Htp, #Hinv, #Hlc⟩
  iapply hooksOk_backendHooksR hOn P W _ bh _ lgh hH Pr Hs Hk hHk
  iframe Hspkg Hbpkg Hsch Hh
  iintro !> %γ %b %t Hb #Ht
  inext
  ihave #Hrl : regdOrLink (γA.withPh (futPhys π0 γ)) γ $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
  iapply ci_saveRt (gBoot := gBoot) (Rw := Rw) cl prv hSave hPut hUR hID hName hSafe (γA.withPh (futPhys π0 γ)) ci γ P (W γ) _ b
    t hP hH Lk (Ir γ) (Q γ) (hQ γ) (Pr γ) (Hc γ) (Hs γ) (hHs γ) (Pr γ)
  ihave #Hinv' : inv applyN (consInv (γA.withPh (futPhys π0 γ)) Rw Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γ)) Rw Lk = consInv γA Rw Lk from rfl]; iexact Hinv
  ihave #Hlcγ := Hlc $$ %γ
  ihave #Hci' : isCI ci (γA.withPh (futPhys π0 γ)).ci (ciSaved gBoot cl (γA.withPh (futPhys π0 γ))) $$ []
  · rw [ciSaved_withPh gBoot cl γA (futPhys π0 γ), show (γA.withPh (futPhys π0 γ)).ci = γA.ci from rfl]; iexact Hci
  iframe Hbpkg Hsch Hcpkg Hb Ht Hci' Htp Hinv' Hrl Hlcγ

theorem openSeed_hooksWriter_rt (prv : Option Nat)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (ciSaved gBoot γr.raft.raft.cl γA) ∗ srvTermPos γr.raft.raft.cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) ∗ srvRaftLogInv γr.raft ⊢
      hooksOk P (fun _ => W) (seedPkRt γr.raft.raft.cl prv γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) (fun B => seedSaved γr k0 γA π0 P B prv) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hlog⟩
  ihave #Hcert := bootLinkCert_writer (srvLink γr.raft.raft lw) γr k0 γl $$ Hlog
  iunfold bootLinkCert at Hcert
  iapply (hooksOk_server_rt (gBoot := gBoot) (Rw := TRow.triv) prv hOn hSave hPut hUR hID hName hSafe γr.raft.raft.cl γA π0 ci P
    (fun _ => W) bh lgh hP hH (openSeedPr γr k0 π0) (fun _ => ilCert γr k0 (uint.nat π0.m0.1))
    (fun B => seedSaved γr k0 γA π0 P B prv) (fun B => seedSaved γr k0 γA π0 P B prv)
    (fun γB S m hm => seedAtHook γr k0 γA π0 P γB prv S m hm)
    (fun γB st1 st' hs => seedSaved_last γr k0 γA π0 P hH γB prv st1 st' hs) (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  iintro !> %γB
  iapply Hcert $$ %γA %π0 %γB

end hooks

/-! ### Hook observation at `rtMeta` (`openTag`, `commit35_*`, `saved_restart_term_commit`) -/

/-- Retain a rename exception only when the opened file actually names that positive index. -/
def openTag (r : Option Nat) (i : Nat) : Option Nat :=
  if r = some i ∧ 0 < i then some i else none

theorem openTag_seed (cl : Cluster) (r : Option Nat) (D : Data) :
    dsRt (GF := GF) cl r D ⊢ dsRt cl (openTag r (uint.nat (metaIdx D))) D := by
  unfold dsRt
  iintro (%hz | Ht | %he)
  · ileft; ipureintro; exact hz
  · iright; ileft; iexact Ht
  by_cases hp : 0 < uint.nat (metaIdx D)
  · iright; iright; ipureintro; exact ite_eq_left ⟨he, hp⟩
  ileft; ipureintro; word

theorem commit35_step (c : DataNU) (γc γb : GName) (r : Option Nat) (i : Nat) (Dl Dn S : Data)
    (hb : i ≤ uint.nat (metaIdx Dn)) (hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)) :
    bootClosed (GF := GF) γb -∗ kbStageB c γc γb r Dl Dn -∗
      dbCertS c.γ (openTag r i) S ==∗ kbStageB c γc γb r (if S = Dn then Dl else Dn) S := by
  iintro #Hcl HK #Hs
  by_cases he : S = Dn
  · subst S; simp only [ite_true]; imodintro; iexact HK
  rw [ite_eq_right he]
  iunfold dbCertS at Hs
  icases Hs with ⟨#Hi, #Hm, #Ht⟩
  by_cases ht : r = some i ∧ 0 < i
  · have hr := ht.1
    subst r
    iapply kbStageB_step_snapshot c γc γb i Dl Dn S ht.2 hb hle $$ HK Hi Hm []
    iintro %hlt
    iunfold dsRt at Ht
    iunfold dsRt
    icases Ht with (%hz | Ht | %heq)
    · ileft; ipureintro; exact hz
    · iright; ileft; iexact Ht
    rw [openTag, ite_eq_left ht] at heq
    exact absurd (Option.some.inj heq) (Nat.ne_of_lt hlt)
  isimp only [openTag, ite_eq_right ht] at Ht
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hcap⟩
  iunfold bootClosed at Hcl
  ihave %hn := monoNatLbOwn_valid γb _ n 3 $$ Ha Hcl
  iapply kbStageB_step_at c γc γb r Dl Dn S n hpre (by intro; omega) $$ Ha HK Hcap []
  iapply dbCertP_commitStep c.γ _ Dn S hle
  iunfold dbCertP
  iframe Hm Ht
  ileft; iexact Hi

def savedLast (γq : GName) (i : Nat) (D : Data) : IProp GF :=
  iprop(srvFloorLast γq D ∗ ⌜i ≤ uint.nat (metaIdx D)⌝)

instance savedLast_timeless (γq : GName) (i : Nat) (D : Data) :
    Timeless (savedLast (GF := GF) γq i D) := by unfold savedLast; infer_instance

theorem commit35_registered (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb ρ : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF)
    (Lk : TLink GF) (q : Qp) (i : Nat) (H : Data → IProp GF)
    (hz : ∀ S : Data, i ≤ uint.nat (metaIdx S) → H S ⊢
      srvHk γr k0 i bk.P S ∗ ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝) :
    let T := fun m => iprop(Q m ∗ heldWriter γr π bk m)
    let Pk := batchLockInv (γ.withPh π) (rtMeta γr.raft.raft.cl (openTag r i) π bk.γB bk.P Ir T)
    srvRaftLogInv γr.raft ∗ bootClosed γb ∗ inv applyN (consInv (γ.withPh π) TRow.triv Lk) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr (pendingKB c γc γb ρ r γ π q)
        (fun S => iprop(H S ∨ applyRetired (γ.withPh π))) (savedLast π.q i) := by
  intro T Pk
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hcm : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hcm p ⟨h, e⟩⟩
  have hcl : γr.raft.raft.cl = c.γ.cl := by rw [hc]
  unfold cmtLastLawR
  iintro ⟨#HL, #Hcl, #Hi⟩ !> %Dl %Dn %S %X HK Hlast Ho Hpr #Hhook
  iunfold savedLast at Hlast
  icases Hlast with ⟨Hlast, %hb⟩
  have ht := obs_rtMeta γr.raft.raft.cl (openTag r i) (γ.withPh π) π bk.γB bk.P hP (mvccW bk.gx) Ir T S X
  icases ht.1 $$ Ho with ⟨Ho, #Hrt⟩
  icases obsInX_floorLast γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir T Dn S X $$ [Ho Hlast]
    with ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  have hs := Nat.le_trans hb hle
  ihave Hnext : savedLast π.q i S $$ []
  · iunfold savedLast; iframe Hnew; ipureintro; exact hs
  iunfold pendingKB at HK
  icases HK with (#Hret | ⟨HG, HK⟩)
  · imodintro
    iframe Hnext Hpr
    isplitr [Ho]
    · iunfold pendingKB; ileft; iexact Hret
    iapply ht.2; iframe Ho Hrt
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  iunfold pendingGuard at HG
  imod writer_pending_hook (γ.withPh π) TRow.triv Lk (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir T)
    (H S) _ hF q $$ Hi HG Hb Hhook with ⟨HG, Hb, HH⟩
  icases hz S hs $$ HH with ⟨#Hk, %hzero⟩
  have he := obsInX_held γr.raft.raft.cl γ π bk hP Ir Q (heldWriter γr π bk) S X
  ihave Hobs : obsInX bk.γB bk.P (mvccW bk.gx)
      (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir T)) S X $$ [Hw Hb Hrest]
  · iunfold obsInX
    isplitl [Hw]; · iexact Hw
    isplitl [Hb]; · iexact Hb
    iexact Hrest
  icases he.1 $$ Hobs with ⟨Ho, Hreg⟩
  imod heldWriter_rows Hp Hr Hc γr k0 γ π bk Ir Q path hns hP S X hzero $$ Ho Hreg
    with ⟨Ho, Hreg, Hrows⟩
  ihave #Himg := hkSavedRows_image c.γ γr k0 i bk.P S hp hc hpin $$ [$HL $Hk $Hrows]
  imod srvHk_conf γr k0 i bk.P S hp hpin.1 bk.γB path hns $$ [$HL $Hk] with Hconf
  ihave #Hcert : dbCertS c.γ (openTag r i) S $$ [Hconf]
  · iunfold dbCertS
    iframe Himg
    rw [← hcl]
    iframe Hconf Hrt
  imod commit35_step c γc γb r i Dl Dn S hb hle $$ Hcl HK Hcert with HK
  imodintro
  iframe Hnext Hpr
  isplitl [HK HG]
  · iunfold pendingKB; iright; iunfold pendingGuard; iframe HG HK
  iapply ht.2
  iframe Hrt
  iapply he.2
  iframe Ho Hreg

theorem commit35_open (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π0 : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb ρ : GName) (r : Option Nat) (Lk : TLink GF) (q : Qp)
    (i0 : Fs.Ino) (gic gout γt : GName) (D : Data) (hm : metaIs D π0.m0) (hi : 0 < uint.nat (metaIdx D)) :
    let π := futPhys π0 bk.γB
    let T := fun m => iprop(Q m ∗ heldWriter γr π bk m)
    let Pk := batchLockInv (γ.withPh π)
      (rtMeta γr.raft.raft.cl (openTag r (uint.nat (metaIdx D))) π bk.γB bk.P Ir T)
    srvRaftLogInv γr.raft ∗ bootClosed γb ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      srvLockQ π0.q π0.m0.1 ⊢ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR bk.P (fun _ => mvccW bk.gx) (fun _ => Pk)
          ((pendingMd c γc γb ρ r γ π0 q gic gout γt).at i0) bk.γB D
          (openSeedPr γr k0 π0 bk.γB) (openSeedHk γr k0 γ π0 bk.P bk.γB) := by
  intro π T Pk
  iintro ⟨#HL, #Hb, #Hi, Hq⟩
  ihave ⟨Hq, #Hlast⟩ := srvFloor_open π0.q D π0.m0 hm $$ Hq
  iframe Hq
  isimp only [pendingMd, BModeF.at, kbIcMR]
  iexists savedLast π0.q (uint.nat (metaIdx D))
  isplitr; · ipureintro; intro; infer_instance
  isplitr; · iunfold savedLast; iframe Hlast; ipureintro; exact Nat.le_refl _
  iintro !> ⟨%path, %hns⟩
  have hz (S : Data) (hs : uint.nat (metaIdx D) ≤ uint.nat (metaIdx S)) :
      srvHk (GF := GF) γr k0 (uint.nat π0.m0.1) bk.P S ⊢
        srvHk γr k0 (uint.nat (metaIdx D)) bk.P S ∗ ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝ := by
    rw [metaIdx_of_metaIs hm]
    iintro H; iframe H; ipureintro; intro; omega
  have law := commit35_registered Hp Hr Hc γr k0 γ π bk Ir Q path hns hP hp c hc hpin γc γb ρ r
    (openSeedPr γr k0 π0 bk.γB) Lk q (uint.nat (metaIdx D)) (srvHk γr k0 (uint.nat π0.m0.1) bk.P) hz
  rw [show consInv (GF := GF) (γ.withPh π) TRow.triv Lk = consInv γ TRow.triv Lk from rfl] at law
  ihave #Hlaw := law $$ [$HL $Hb $Hi]
  iExactEq Hlaw; rfl

/-- End-to-end unchanged-index & raised-term confirmation:
1. Before `SetRaftTerm` (`rt = 0`), an unchanged-index `UnsafeSave` preserves `rtMeta` and `dsRt`.
2. `wp_boot_setRaftTerm` raises `ciRaftTerm` from `0` to `rt` using `walR.rows.law`'s `srvRtCert`
   and `bootSeal`.
3. After `SetRaftTerm` (with the stored CI index unchanged), a subsequent `UnsafeSave` still
   preserves `rtMeta` and `dsRt` (via `ciSaved`'s upgraded `srvRtCert`). -/
theorem wp_save_unchanged_and_raised (gBoot : GName)
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (r : Option Nat) (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams)
    (W Pk : IProp GF) (b t : Loc) (hP : ciKeys P) (st : BSess) (Lk : TLink GF)
    (Ir : IProp GF) (Q : w64 → IProp GF)
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b))
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF)
    (opened rt : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA TRow.triv Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ∗
      srvRtCert cl opened rt ∗ bootSeal gBoot opened ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st.S) ∗
          ciRaftTerm γA.ci (W64 0) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool),
          batchLocked γ P b st' ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗
          dsRt cl r st'.S ∗
          WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm")) (Val #rt))
          {{ v1, ciRaftTerm γA.ci rt ∗
            (batchLocked γ P b st' ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗
              Pr (rbData P st'.S) ∗ ⌜hookPre P st'⌝ -∗
              WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
                (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
              {{ v2, ∃ (st'' : BSess) (ui2 ut2 ur2 : Bool),
                  batchLocked γ P b st'' ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗
                  Pr (rbData P st''.S) ∗ dsRt cl r st''.S }}) }} }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc, #Hcert, #Hseal⟩
    %Φ ⟨Hl, Hbl, HPr, Hrt0, %Hpre⟩ HΦ
  have hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ dsRt cl r S := by
    intro S _ _ _; iintro ⟨#Hds, -⟩; iintro !>; iexact Hds
  iapply (ci_hook_runRt (gBoot := gBoot) (Rw := TRow.triv) cl r hSave hPut hUR hID hName hSafe
      γA ci γ P W Pk b t hP st Lk Ir Q hQ Pr Hc (dsRt cl r) hHk) $$ [] [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #Hds1, -⟩
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl Hbl HPr Hds1
  iapply (wp_boot_setRaftTerm gBoot hSRT cl γA ci opened rt) $$ [Hrt0]
  · iframe Hcpkg Hci Hrt0 Hcert Hseal
  iintro !> Hrt1
  iframe Hrt1
  iintro ⟨Hl, Hbl, HPr, %Hpre'⟩
  iapply (ci_hook_runRt (gBoot := gBoot) (Rw := TRow.triv) cl r hSave hPut hUR hID hName hSafe
      γA ci γ P W Pk b t hP st' Lk Ir Q hQ Pr Hc (dsRt cl r) hHk) $$ [] [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre'
  iintro !> ⟨%st'', %ui2, %ut2, %ur2, Hl, Hbl, HPr, #Hds2, -⟩
  iexists st'', ui2, ut2, ur2
  iframe Hl Hbl HPr Hds2

end defs
end Skel
end etcd_dist
end EtcdGrove
end Perennial
