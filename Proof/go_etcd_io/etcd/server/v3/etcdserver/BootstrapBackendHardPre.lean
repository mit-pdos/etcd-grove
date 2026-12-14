/- Lean-first (no Rocq counterpart).

**`bootstrapBackend(cfg, true)` for a torn/hard-stop first-start WAL over a pre-image backend, guarded** (I-B, I-F, I-W;
ledger "W02 hard-stop pre-image: a self-contained boot"; codex-1 #92 7700686168, 7700710647).

`walU_backendHard_FDB`'s case 1: the backend is a pre-image (`bkImage.bkPreImage`: `∅`, or the meta bucket created
empty), the WAL's newest snapshot pair `(0, 0)`. The code's commits keep a pre-image: `CreateMetaBucket` creates the
empty meta bucket, and the pre-commit hook's save is inert at a zero consistent index (`schema/cindex.go:70`) and writes
no configuration (`SetConfState` is not called). The backend is opened under the private gate
`G S := ⌜bkPreImage S⌝` (the guarded backend specs, `specInG` & co.), never released.

This file, step 1 (the hook): `preHooksOkG`, the guarded hook contract at the gate, from the guarded hook
`OnPreCommitUnsafe.specG` at `R := False` and the zero save `preSave_run`; its certificate `Hk S` is `⌜bkPreImage S⌝`,
so that every commit (the timer's included) receives the pre-image directly.

Proof tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendHard
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistSelDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std backend storage go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section hardPre
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [sch_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [st_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ci_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

/-- The hooks' resource at a pre-image boot: the hook keys of some data holding no consistent index, term, raft
term or claim key. -/
def prePk (γB : BNames) (P : BParams) : IProp GF :=
  iprop(∃ S : Data, hkOwn γB (hkData P S) ∗
    ⌜metaIs S (W64 0, W64 0) ∧ metaRaftTermOf S = none ∧
      dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = none⌝)

/-- The indexer save's certificate: the save left no consistent index. -/
def preSaveHk (S : Data) : IProp GF :=
  iprop(⌜dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = none⌝)

/-- **The indexer's save at a zero consistent index** (`hard_save_run` at `m0 = (0, 0)`, without the backend): the
save's writers are demanded only at a nonzero index, which the index invariant excludes. -/
theorem preSave_run
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (P : BParams) (hP : ciKeys P) (hH : storage.hooksParams P)
    (hCl : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (cil : Loc) (γci : CINames) (γB : BNames) (b t : Loc) (st0 : BSess) (stop0 : Bool) (m0u u0 : Nat) :
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI cil γci (fun k t rt => iprop(⌜k = W64 0 ∧ t = W64 0 ∧ rt = W64 0⌝)) ∗
      inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci (W64 0))) ⊢
      {{ batchLocked γB P b st0 ∗ prePk γB P ∗ iprop(True) ∗
          (fun _ => iprop(True)) (rbData P st0.S) ∗ ⌜hookPre P st0⌝ ∗ payIn γB st0 stop0 m0u u0 }}
        (App (Val #(methods (go.GoType.PointerType cindex.consistentIndex.ty) go!"UnsafeSave" #cil))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γB P b st' ∗ prePk γB P ∗ iprop(True) ∗
          (fun _ => iprop(True)) (rbData P st'.S) ∗ □ preSaveHk st'.S ∗
          payIn γB st0 stop0 m0u u0 ∗ ⌜hookSaveStep P st0 st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hcpkg, #Hci, #HciInv⟩ %Φs ⟨Hl0, HPk0, -, -, %Hpre0, Hpay0⟩ HΦs
  iunfold prePk at HPk0
  icases HPk0 with ⟨%S1, Hhk1, %hm1⟩
  icases batchLocked_hk γB P b st0 (hkData P S1) $$ [$Hl0 $Hhk1] with ⟨Hl0, Hhk1, %heq1⟩
  have hmS : metaIs st0.S (W64 0, W64 0) := metaIs_of_hkData hP heq1 hm1.1
  have hrtS : metaRaftTermOf st0.S = none := by
    rw [← hm1.2.1]; exact metaRaftTermOf_of_hkData hP heq1
  have hclS : dget st0.S go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = none := by
    have h1 : (hkData P st0.S).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) =
        (hkData P S1).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) := by rw [← heq1]
    simp only [hkData_lookup, hCl, ↓reduceIte] at h1
    exact h1.trans hm1.2.2
  ihave Hhk1' : hkOwn (GF := GF) γB (hkData P st0.S) $$ [Hhk1]
  · rw [← heq1]; iexact Hhk1
  iapply fupd_wp
  imod token_alloc (GF := GF) with ⟨%γi, Hti⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  imod token_alloc (GF := GF) with ⟨%γr, Htr⟩
  imodintro
  ihave HTM0 : hookTM γB P b st0 γi γt γr (W64 0, W64 0) none $$ [Hl0 Hhk1']
  · iunfold hookTM
    iexists st0, false, false, false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hl0 Hhk1'
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨hmS, hrtS, trivial, hookRun_refl P st0, fun _ _ _ => trivial⟩
  iapply (hSave cil γci (fun k t rt => iprop(⌜k = W64 0 ∧ t = W64 0 ∧ rt = W64 0⌝))
      (btIface t) (hookTM γB P b st0 γi γt γr) (token γi) (token γt) (token γr)
      (W64 0, W64 0) none)
      $$ [$Hcpkg $Hci $HTM0 $Hti $Htt $Htr]
  imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx, Hcl⟩
  ihave Hidx' : iprop(▷ ciIdx γci (W64 0)) $$ [Hidx]
  · inext; icases Hidx with (H | H) <;> iexact H
  imod Hidx' with Hidx
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
  imodintro
  iexists (W64 0)
  iframe Hidx
  iintro Hidx
  imod Hmc with -
  imod Hcl $$ [Hidx] with -
  · inext; ileft; iexact Hidx
  imodintro
  isplitr; · ipureintro; intro h; exact absurd rfl h
  isplitr; · iintro !> %h; exact absurd rfl h
  iintro %tv %rtv - - HTM
  iunfold hookTM at HTM
  icases HTM with ⟨%st1, %ui, %ut, %ur, Hl1, Hhk1, -, -, -, %Hmf⟩
  obtain ⟨hma, hrt1, hcl1, hrun1, hz1⟩ := Hmf
  have hma' : metaAfterSave (W64 0, W64 0) (W64 0) tv = (W64 0, W64 0) := by simp [metaAfterSave]
  have hrt' : rtAfterSave none (W64 0) rtv = none := by simp [rtAfterSave]
  rw [hma'] at hma hz1; rw [hrt'] at hrt1 hz1
  have heqS : st1.S = st0.S := hz1 rfl rfl rfl
  have hsz : storage.saveAtZero st0 st1 := fun _ _ _ => heqS
  iapply HΦs
  iexists st1
  iframe Hl1 Hpay0
  isplitl [Hhk1]
  · iunfold prePk
    iexists st1.S
    iframe Hhk1
    ipureintro; exact ⟨hma, hrt1, hcl1.trans hclS⟩
  isplitr
  · imodintro; iunfold preSaveHk; ipureintro; rw [hma.1]; rfl
  ipureintro; exact hookSaveStep_of_run hH ⟨hrun1, hsz⟩

/-- The gate and the commit certificate of the pre-image boot: the data is a pre-image. -/
abbrev preGate (S : Data) : IProp GF := iprop(⌜bkImage.bkPreImage S⌝)

/-- **The guarded hook contract at the pre-image gate** (codex-1 #92 7700710647): `OnPreCommitUnsafe.specG` at
`R := False` (the dirty-backend premise is vacuous, so the hook's data is the save's, `st' = st1`), with the zero save
`preSave_run` (its certificate: no consistent index on `st1`). The save is inert there (`saveAtZero` with the gate's
absent term keys), so the hook leaves the data as it found it: the gate holds after, and the commit certificate is the
pre-image. -/
theorem preHooksOkG
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specG (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (P : BParams) (hP : ciKeys P) (hH : storage.hooksParams P)
    (hCl : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (bh cil lgh : Loc) (γci : CINames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooksG iprop(False) bh ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩ lgh ∗
      isCI cil γci (fun k t rt => iprop(⌜k = W64 0 ∧ t = W64 0 ∧ rt = W64 0⌝)) ∗
      inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci (W64 0)) ⊢
      hooksOkG (fun _ => preGate) P (fun _ => iprop(True)) (fun γB => prePk γB P)
        (storage.hooksIface bh) (fun _ _ => iprop(True)) (fun _ => preGate) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #HciInv⟩
  iunfold hooksOkG
  iintro !> %γB %b %t #Hb #Ht
  unfold hooksSpecHG
  iright
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr; · ipureintro; rfl
  iintro !> %st %stop %m %u %Φ !> ⟨HG, Hl, HPk, -, %Hpre, Hpay⟩ HΦ
  icases HG with %HG
  iapply (hOn iprop(False) γB P iprop(True) (prePk γB P) (fun _ => iprop(True)) (fun _ => iprop(True))
      preSaveHk b t bh ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩ lgh st
      iprop(True) iprop(True) stop m u hH) $$ [Hl HPk Hpay]
  · iframe Hspkg Hbpkg Hsch Hh Ht Hl HPk Hpay
    isplitr
    · inext
      iunfold saveReq
      iintro !> %st0 %stop0 %m0u %u0
      iapply (preSave_run hSave P hP hH hCl cil γci γB b t st0 stop0 m0u u0) $$ [$Hcpkg $Hci $HciInv]
    isplitr
    · inext; iintro !> #HF; iexfalso; iexact HF
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, HPk, -, -, ⟨%st1, #HHs, %hz, Hd, %Hst1⟩, Hpay, %Hst⟩
  icases Hd with (%he | #HF)
  · subst he
    iunfold preSaveHk at HHs
    icases HHs with %hci
    have hS : st'.S = st.S :=
      hz hci (bkPreImage_dgetSel HG _ _) (bkPreImage_dgetSel HG _ _)
    iapply HΦ
    iexists st'
    iframe Hl HPk Hpay
    isplitr; · ipureintro; rw [hS]; exact HG
    isplitr; · imodintro; ipureintro; rw [hS]; exact HG
    ipureintro; exact Hst
  · iexfalso; iexact HF

open Classical in
/-- **The commit consumer at the pre-image gate**: the commit receives the pre-image from the hook's certificate
(`□ preGate S`, the timer's commit included), and the last image is a pre-image (seeded from `D0`), so the caller's
step on pre-images (`kbStageB_pre_step`) is the commit law, at every boot count. -/
theorem preCmtLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) :
    □ (∀ (Dl Dn S : Data), ⌜bkImage.bkPreImage S ∧ bkImage.bkPreImage Dn⌝ -∗
        KB Dl Dn -∗ |==> KB (if S = Dn then Dl else Dn) S) ⊢
      cmtLastLawR γ P W Pk Pr KB preGate preGate := by
  iintro #Hstep
  iunfold cmtLastLawR
  iintro !> %Dl %Dn %S %X HK %hDn Ho HPr %hS
  imod Hstep $$ %Dl %Dn %S [] HK with HK
  · ipureintro; exact ⟨hS, hDn⟩
  imodintro
  iframe HK Ho HPr
  ipureintro; exact hS

end hardPre

end EtcdGrove
end Perennial
