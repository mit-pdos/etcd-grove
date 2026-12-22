/- Lean-first (no Rocq counterpart).
**The boot's storage at the backend's mode tag** (d4-hSC, 2026-12-10): `BootStore.lean`'s `boot_storage`,
`boot_storageR` and `newPostK_bootNewPool` at a tag `t : Option Fs.Ino`, for the crash-aware `NewServer`, whose
first start's `bootstrap` opens the backend in crash mode (`bootOkK … (some i0)`'s `Hnew`: `newPostKM … (some i0)`).
The same proofs, over the tag-generic open laws (`mvcc.api.etcdStorage_openM.law`, `backendRestM_open.law`,
`EtcdBackendM.lean`; proved in `mvcc/Api/StorageOpenM.lean`, linked in `ApiResults.lean` as
`mvccApi_etcdStorage_openM_law_holds`, `mvccApi_backendRestM_open_law_holds`): the stop channels at `t` pass
through to the post. `boot_storageM_none`: the plain `boot_storage`'s statement is the tag `none`'s instance.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStore
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackendM

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`newPostK_bootNewPool` at the mode tag `t`**, carrying installed `(Pr, Hk)`. -/
theorem newPostKM_bootNewPoolM (hT : threadBound GF ≤ backend.rdPoolN) (E : CoPset)
    (γ : backend.BNames) (P : backend.BParams) (W Pk K : backend.BNames → IProp GF) (b : Loc)
    (D : backend.Data) (t : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    backend.newPostKM (GF := GF) γ P W Pk K b D t Pr Hk ⊢ |={E}=> bootNewPoolM γ P W Pk K b D t (Pr γ) (Hk γ) := by
  iunfold backend.newPostKM
  iintro ⟨#HnB, #HnSC, HK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  imod bootRdToks_split hT E γ P b $$ HnRd with ⟨HnPool, HrtM, HnRA, HnRT⟩
  -- (mrm-noax, 2026-12-05) the members buckets' claim tokens made permanent (`rbNoClaim`)
  ihave HnTok := (backend.rbClaimToks_set γ P (fun _ => True)
    (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HnTok
  icases (backend.rbClaimToks_split γ P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ HnTok with ⟨HnTokM, HnTok⟩
  imod backend.rbClaimToks_noClaim γ P membership.memberBkts E $$ HnTokM with #HnNC
  imodintro
  iunfold bootNewPoolM
  iframe HnB HnSC HK HnV HnH HnRB HnPool HrtM HnRA HnRT HnDl HnFk HnSr HnTok HnNC HnOk

/-- **`boot_storage` at the mode tag `t`**: the constructor's post at `t` (`newPostKM`), the stop channels at
`t` in the post (`isStopChansM`); over the tag-generic open laws. -/
theorem boot_storageM
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hopen : mvcc.api.etcdStorage_openM.law (GF := GF))
    (hrest : mvcc.api.backendRestM_open.law (GF := GF))
    (hT : threadBound GF ≤ backend.rdPoolN) (N : Nat) (hrb : receiptBound GF ≤ N + 1)
    (bk : mvcc.KBReal) (Pk : backend.BNames → IProp GF) (D : backend.Data)
    (E₁ : apply.AEnv GF) (γbe : GName)
    (hbp : mvcc.bridgeParams bk.P) (hlp : mvcc.leaseParams bk.P) (hcm : bk.cm = true)
    (hk : ∀ k, backend.dget D mvcc.keyName k = none) (hnc : mvcc.noCmpData D) (t : Option Fs.Ino)
    -- (I-B, I-L; D67 lead 14, G1) the installed batch-lock resource and hook certificate, kept
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    backend.newPostKM bk.γB bk.P (fun _ => mvcc.api.mvccW bk.gx) Pk (bootLeft N) bk.be D t Pr Hk ∗
      mvcc.api.mvccWReg bk.gx ∗ mvcc.rbUpdAll (Pr bk.γB) ∗ □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized γ' bk.P b') ∗
      dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey bk) ⊢ |={⊤}=>
    ∃ γp : WTNames,
      □ (∀ E : apply.AEnv GF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) ∗ srvWTAt γp.cnt (W64 0) ∗
      srvWTReg γp ∗ srvWTStockInv γp.cnt bk ∗
      mvcc.api.mvccStorageFor (mvcc.api.etcdStorage bk) (Pk bk.γB) mvcc.api.mvccStart.log
        mvcc.api.mvccStart.crev false ∗
      backend.isBackendS bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pk bk.γB) iprop(True) bk.be (Pr bk.γB)
        (Hk bk.γB) ∗
      backend.isStopChansM bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) bk.be t (Pr bk.γB) ∗
      backend.plHook bk.γB func.nil ∗ backend.rbOwn bk.γB (backend.rbData bk.P D) ∗
      backend.bkRPool bk.γB bk.P bk.be ∗ backend.bOpen bk.γB backend.rdOpen ∗
      (backend.rdAuth bk.γB bk.P bk.be ∗ backend.rbClaimToks bk.γB bk.P (fun _ => True)) ∗
      backend.bOpen bk.γB (1 : Qp).half ∗ apply.bkRT bk ∗ ownToks bk.γB.wb 5 ∗ apply.bkRT bk ∗
      -- (claim tie step 4, G1(a) part 2) the client's half of the open-value keys' flag, with the open's record
      backend.okCl bk.γB bk.P D := by
  iintro ⟨Hnew, Hreg, #HU, #Hsz, Hq⟩
  iunfold backend.newPostKM at Hnew
  icases Hnew with ⟨#HnB, #HnSC, HK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  iunfold bootLeft at HK
  icases HK with ⟨HnWb, Ho⟩
  -- the open token's shares: the constructors' half, the pool's, the stock's
  icases (backend.bOpen_one_pool bk.γB).1 $$ Ho with ⟨Ho, Hop, Hos⟩
  have hS := backend.rdStockN_val
  rw [show backend.rdStockN = ((backend.rdStockN - 2) + 1) + 1 by omega]
  icases (backend.bigSepL_replicate_add _ ((backend.rdStockN - 2) + 1) 1).1 $$ Hos with ⟨Hos, HoA⟩
  icases (backend.bigSepL_replicate_add _ (backend.rdStockN - 2) 1).1 $$ Hos with ⟨Hos, HoM⟩
  rw [List.replicate_one]
  icases BigSepL.bigSepL_cons.1 $$ HoA with ⟨HoA, -⟩
  icases BigSepL.bigSepL_cons.1 $$ HoM with ⟨HoM, -⟩
  -- the reader slots: the pool (one fewer), the spare (the monitor's), the auth share, the stock
  imod bootRdToks_split hT ⊤ bk.γB bk.P bk.be $$ HnRd with ⟨HnPool, HrtM, HnRA, HnRT⟩
  -- the write-back tokens: the budget's `N`, the store's two, the construction's five
  rw [show N + 7 = N + (2 + 5) by omega]
  icases (ownToks_add (2 + 5) N bk.γB.wb).1 $$ HnWb with ⟨HwN, Hw7⟩
  icases (ownToks_add 5 2 bk.γB.wb).1 $$ Hw7 with ⟨Hw2, Hw5⟩
  icases (ownToks_add 1 1 bk.γB.wb).1 $$ Hw2 with ⟨Hwa, Hwb⟩
  -- the write budget, with the monitor's read token
  let E₂ : apply.AEnv GF := { E₁ with γbe := γbe, BkTie := srvBkTie bk }
  imod srvWTPool_alloc E₂ N ⊤ hrb $$ [Hq HwN HrtM HoM] with
    ⟨%γp, #Hpool, #Hat0, ⟨%d0, %Hd0, #Hstock⟩, Hrg⟩
  · iunfold srvWTStock
    iexists bk
    iframe Hq HwN
    isplitr
    · ipureintro; rfl
    isplitl [HrtM HoM]
    · iunfold apply.bkRT; iframe HrtM HoM
    iunfold srvWTBk
    isplitr
    · iexists _, _, _; iapply backend.isBackendS_isBackend _ _ _ _ _ _ _ _ $$ HnB
    ipureintro; exact hbp.2.1
  have hd0 : d0 = bk := (srvBkTie_inj d0 bk Hd0.symm)
  subst hd0
  ihave #Hsup := wbSupply_of_stock E₂ γp d0 $$ [$Hpool $Hstock]
  -- the storage, over the fresh data
  imod (hfresh D hk hnc.1 hnc.2) with #Him
  ihave HPKP : backend.newPostKPM d0.γB d0.P (fun _ => mvcc.api.mvccW d0.gx) Pk
      (fun _ => iprop(True)) d0.be D t Pr Hk $$ [HnV HnH HnRB HnPool HnRA HnRT HnDl HnFk HnSr]
  · unfold backend.newPostKPM
    iframe HnB HnSC HnV HnH HnRB HnPool HnRA HnRT HnDl HnFk HnSr
  imod (hopen d0 Pk (fun _ => iprop(True)) D mvcc.api.mvccStart.log mvcc.api.mvccStart.crev false t Pr Hk
      hbp hlp hcm) $$ [Hsz Him HPKP Hreg Hwa Hwb Hsup Hos]
    with ⟨Hsto, Hrest, HrtA, HrtX⟩
  · rw [mvcc.api.etcdStorage_rest]
    iframe Hsz Him HPKP Hreg HU Hsup Hos
    unfold backend.wbTok
    iframe Hwa Hwb
  ihave ⟨-, -, HnH, HnRB, #HnPool, HnRA⟩ := hrest d0.γB d0.P _ d0.be D t $$ Hrest
  ihave ⟨HbkP, HoX, HoB⟩ := backend.bkRPool_intro d0.γB d0.P d0.be $$ [$HnPool $Hop]
  imodintro
  iexists γp
  iframe Hat0 Hrg Hstock Hsto HnB HnSC HnH HnRB HbkP HoB HnRA HnTok Ho Hw5
  isplitr
  · iintro !> %E %hE
    rw [srvWTPool_congr E E₂ γp hE]
    iexact Hpool
  iunfold apply.bkRT; iframe HrtA HoA HrtX HoX HnOk

/-- **The plain `boot_storage` is the tag `none`'s instance** (its statement, over the tag-generic laws). -/
theorem boot_storageM_none
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hopen : mvcc.api.etcdStorage_openM.law (GF := GF))
    (hrest : mvcc.api.backendRestM_open.law (GF := GF))
    (hT : threadBound GF ≤ backend.rdPoolN) (N : Nat) (hrb : receiptBound GF ≤ N + 1)
    (bk : mvcc.KBReal) (Pk : backend.BNames → IProp GF) (D : backend.Data)
    (E₁ : apply.AEnv GF) (γbe : GName)
    (hbp : mvcc.bridgeParams bk.P) (hlp : mvcc.leaseParams bk.P) (hcm : bk.cm = true)
    (hk : ∀ k, backend.dget D mvcc.keyName k = none) (hnc : mvcc.noCmpData D) :
    backend.newPostK bk.γB bk.P (fun _ => mvcc.api.mvccW bk.gx) Pk (bootLeft N) bk.be D ∗
      mvcc.api.mvccWReg bk.gx ∗ □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized γ' bk.P b') ∗
      dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey bk) ⊢ |={⊤}=>
    ∃ γp : WTNames,
      □ (∀ E : apply.AEnv GF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) ∗ srvWTAt γp.cnt (W64 0) ∗
      srvWTReg γp ∗ srvWTStockInv γp.cnt bk ∗
      mvcc.api.mvccStorageFor (mvcc.api.etcdStorage bk) (Pk bk.γB) mvcc.api.mvccStart.log
        mvcc.api.mvccStart.crev false ∗
      backend.isBackendS bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pk bk.γB) iprop(True) bk.be ∗
      backend.isStopChans bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) bk.be ∗
      backend.plHook bk.γB func.nil ∗ backend.rbOwn bk.γB (backend.rbData bk.P D) ∗
      backend.bkRPool bk.γB bk.P bk.be ∗ backend.bOpen bk.γB backend.rdOpen ∗
      (backend.rdAuth bk.γB bk.P bk.be ∗ backend.rbClaimToks bk.γB bk.P (fun _ => True)) ∗
      backend.bOpen bk.γB (1 : Qp).half ∗ apply.bkRT bk ∗ ownToks bk.γB.wb 5 ∗ apply.bkRT bk ∗
      -- (claim tie step 4, G1(a) part 2) the client's half of the open-value keys' flag, with the open's record
      backend.okCl bk.γB bk.P D :=
  by
    iintro ⟨Hnew, Hreg, #Hsz, Hq⟩
    ihave #HU := mvcc.rbUpdAll_true (GF := GF)
    iapply (boot_storageM hfresh hopen hrest hT N hrb bk Pk D E₁ γbe hbp hlp hcm hk hnc none)
    isplitl [Hnew]
    · iExactEq Hnew; rfl
    iframe Hreg HU Hsz Hq

/-- **`boot_storageR` at the mode tag `t`**: `bootNewPoolM … t` in, the stop channels at `t` out. -/
theorem boot_storageRM
    (hopen : mvcc.api.etcdStorage_openM.law (GF := GF))
    (hrest : mvcc.api.backendRestM_open.law (GF := GF))
    (hT : threadBound GF ≤ backend.rdPoolN) (N : Nat) (hrb : receiptBound GF ≤ N + 1)
    (bk : mvcc.KBReal) (Pk : backend.BNames → IProp GF) (D : backend.Data)
    (E₁ : apply.AEnv GF) (γbe : GName)
    (hbp : mvcc.bridgeParams bk.P) (hlp : mvcc.leaseParams bk.P) (hcm : bk.cm = true)
    (L : mvcc.Log) (c : Int) (u : Bool) (t : Option Fs.Ino) :
    mvcc.api.mvccImage D L c u ∗
    bootNewPoolM bk.γB bk.P (fun _ => mvcc.api.mvccW bk.gx) Pk (bootLeft N) bk.be D t ∗
      mvcc.api.mvccWReg bk.gx ∗ □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized γ' bk.P b') ∗
      dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey bk) ⊢ |={⊤}=>
    ∃ γp : WTNames,
      □ (∀ E : apply.AEnv GF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) ∗ srvWTAt γp.cnt (W64 0) ∗
      srvWTReg γp ∗ srvWTStockInv γp.cnt bk ∗
      mvcc.api.mvccStorageFor (mvcc.api.etcdStorage bk) (Pk bk.γB) L c u ∗
      backend.isBackendS bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pk bk.γB) iprop(True) bk.be ∗
      backend.isStopChansM bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) bk.be t ∗
      backend.plHook bk.γB func.nil ∗ backend.rbOwn bk.γB (backend.rbData bk.P D) ∗
      backend.bkRPool bk.γB bk.P bk.be ∗ backend.bOpen bk.γB backend.rdOpen ∗
      -- (mrm-noax, 2026-12-05) the claim tokens but the members buckets', whose are permanent (`rbNoClaim`)
      (backend.rdAuth bk.γB bk.P bk.be ∗ backend.rbClaimToks bk.γB bk.P (fun n => ¬ membership.memberBkts n) ∗
        backend.rbNoClaim bk.γB bk.P membership.memberBkts) ∗
      backend.bOpen bk.γB (1 : Qp).half ∗ apply.bkRT bk ∗ ownToks bk.γB.wb 5 ∗ apply.bkRT bk ∗
      -- (claim tie step 4, G1(a) part 2) the client's half of the open-value keys' flag, with the open's record
      backend.okCl bk.γB bk.P D := by
  iintro ⟨Him, Hnew, Hreg, #Hsz, Hq⟩
  iunfold bootNewPoolM at Hnew
  icases Hnew with ⟨#HnB, #HnSC, HK, HnV, HnH, HnRB, HnPool, HrtM, HnRA, HnRT, HnDl, HnFk, HnSr, HnTok, #HnNC, HnOk⟩
  iunfold bootLeft at HK
  icases HK with ⟨HnWb, Ho⟩
  -- the open token's shares: the constructors' half, the pool's, the stock's
  icases (backend.bOpen_one_pool bk.γB).1 $$ Ho with ⟨Ho, Hop, Hos⟩
  have hS := backend.rdStockN_val
  rw [show backend.rdStockN = ((backend.rdStockN - 2) + 1) + 1 by omega]
  icases (backend.bigSepL_replicate_add _ ((backend.rdStockN - 2) + 1) 1).1 $$ Hos with ⟨Hos, HoA⟩
  icases (backend.bigSepL_replicate_add _ (backend.rdStockN - 2) 1).1 $$ Hos with ⟨Hos, HoM⟩
  rw [List.replicate_one]
  icases BigSepL.bigSepL_cons.1 $$ HoA with ⟨HoA, -⟩
  icases BigSepL.bigSepL_cons.1 $$ HoM with ⟨HoM, -⟩
  -- the reader slots: split by `bootstrap` (B2: the pool, the spare, the auth share, the stock)
  -- the write-back tokens: the budget's `N`, the store's two, the construction's five
  rw [show N + 7 = N + (2 + 5) by omega]
  icases (ownToks_add (2 + 5) N bk.γB.wb).1 $$ HnWb with ⟨HwN, Hw7⟩
  icases (ownToks_add 5 2 bk.γB.wb).1 $$ Hw7 with ⟨Hw2, Hw5⟩
  icases (ownToks_add 1 1 bk.γB.wb).1 $$ Hw2 with ⟨Hwa, Hwb⟩
  -- the write budget, with the monitor's read token
  let E₂ : apply.AEnv GF := { E₁ with γbe := γbe, BkTie := srvBkTie bk }
  imod srvWTPool_alloc E₂ N ⊤ hrb $$ [Hq HwN HrtM HoM] with
    ⟨%γp, #Hpool, #Hat0, ⟨%d0, %Hd0, #Hstock⟩, Hrg⟩
  · iunfold srvWTStock
    iexists bk
    iframe Hq HwN
    isplitr
    · ipureintro; rfl
    isplitl [HrtM HoM]
    · iunfold apply.bkRT; iframe HrtM HoM
    iunfold srvWTBk
    isplitr
    · iexists _, _, _; iapply backend.isBackendS_isBackend _ _ _ _ _ _ _ _ $$ HnB
    ipureintro; exact hbp.2.1
  have hd0 : d0 = bk := (srvBkTie_inj d0 bk Hd0.symm)
  subst hd0
  ihave #Hsup := wbSupply_of_stock E₂ γp d0 $$ [$Hpool $Hstock]
  -- the storage, over the image (in place of the fresh data's)
  ihave HPKP : backend.newPostKPM d0.γB d0.P (fun _ => mvcc.api.mvccW d0.gx) Pk
      (fun _ => iprop(True)) d0.be D t $$ [HnV HnH HnRB HnPool HnRA HnRT HnDl HnFk HnSr]
  · unfold backend.newPostKPM
    iframe HnB HnSC HnV HnH HnRB HnPool HnRA HnRT HnDl HnFk HnSr
  imod (hopen d0 Pk (fun _ => iprop(True)) D L c u t (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
      hbp hlp hcm) $$ [Hsz Him HPKP Hreg Hwa Hwb Hsup Hos]
    with ⟨Hsto, Hrest, HrtA, HrtX⟩
  · rw [mvcc.api.etcdStorage_rest]
    ihave #HU := mvcc.rbUpdAll_true (GF := GF)
    iframe Hsz Him HPKP Hreg HU Hsup Hos
    unfold backend.wbTok
    iframe Hwa Hwb
  ihave ⟨-, -, HnH, HnRB, #HnPool, HnRA⟩ := hrest d0.γB d0.P _ d0.be D t $$ Hrest
  ihave ⟨HbkP, HoX, HoB⟩ := backend.bkRPool_intro d0.γB d0.P d0.be $$ [$HnPool $Hop]
  imodintro
  iexists γp
  iframe Hat0 Hrg Hstock Hsto HnB HnSC HnH HnRB HbkP HoB HnRA HnTok HnNC Ho Hw5
  isplitr
  · iintro !> %E %hE
    rw [srvWTPool_congr E E₂ γp hE]
    iexact Hpool
  iunfold apply.bkRT; iframe HrtA HoA HrtX HoX HnOk

/-- **`boot_storageRM` at installed `(Pr, Hk)`** (taking `mvcc.rbUpdAll (Pr bk.γB)`, restart twin of `boot_storageM`). -/
theorem boot_storageRMP
    (hopen : mvcc.api.etcdStorage_openM.law (GF := GF))
    (hrest : mvcc.api.backendRestM_open.law (GF := GF))
    (hT : threadBound GF ≤ backend.rdPoolN) (N : Nat) (hrb : receiptBound GF ≤ N + 1)
    (bk : mvcc.KBReal) (Pk : backend.BNames → IProp GF) (D : backend.Data)
    (E₁ : apply.AEnv GF) (γbe : GName)
    (hbp : mvcc.bridgeParams bk.P) (hlp : mvcc.leaseParams bk.P) (hcm : bk.cm = true)
    (L : mvcc.Log) (c : Int) (u : Bool) (t : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    mvcc.api.mvccImage D L c u ∗
    bootNewPoolM bk.γB bk.P (fun _ => mvcc.api.mvccW bk.gx) Pk (bootLeft N) bk.be D t (Pr bk.γB) (Hk bk.γB) ∗
      mvcc.api.mvccWReg bk.gx ∗ mvcc.rbUpdAll (Pr bk.γB) ∗
      □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized γ' bk.P b') ∗
      dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey bk) ⊢ |={⊤}=>
    ∃ γp : WTNames,
      □ (∀ E : apply.AEnv GF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) ∗ srvWTAt γp.cnt (W64 0) ∗
      srvWTReg γp ∗ srvWTStockInv γp.cnt bk ∗
      mvcc.api.mvccStorageFor (mvcc.api.etcdStorage bk) (Pk bk.γB) L c u ∗
      backend.isBackendS bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pk bk.γB) iprop(True) bk.be (Pr bk.γB) (Hk bk.γB) ∗
      backend.isStopChansM bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) bk.be t (Pr bk.γB) ∗
      backend.plHook bk.γB func.nil ∗ backend.rbOwn bk.γB (backend.rbData bk.P D) ∗
      backend.bkRPool bk.γB bk.P bk.be ∗ backend.bOpen bk.γB backend.rdOpen ∗
      (backend.rdAuth bk.γB bk.P bk.be ∗ backend.rbClaimToks bk.γB bk.P (fun n => ¬ membership.memberBkts n) ∗
        backend.rbNoClaim bk.γB bk.P membership.memberBkts) ∗
      backend.bOpen bk.γB (1 : Qp).half ∗ apply.bkRT bk ∗ ownToks bk.γB.wb 5 ∗ apply.bkRT bk ∗
      backend.okCl bk.γB bk.P D := by
  iintro ⟨Him, Hnew, Hreg, #HU, #Hsz, Hq⟩
  iunfold bootNewPoolM at Hnew
  icases Hnew with ⟨#HnB, #HnSC, HK, HnV, HnH, HnRB, HnPool, HrtM, HnRA, HnRT, HnDl, HnFk, HnSr, HnTok, #HnNC, HnOk⟩
  iunfold bootLeft at HK
  icases HK with ⟨HnWb, Ho⟩
  icases (backend.bOpen_one_pool bk.γB).1 $$ Ho with ⟨Ho, Hop, Hos⟩
  have hS := backend.rdStockN_val
  rw [show backend.rdStockN = ((backend.rdStockN - 2) + 1) + 1 by omega]
  icases (backend.bigSepL_replicate_add _ ((backend.rdStockN - 2) + 1) 1).1 $$ Hos with ⟨Hos, HoA⟩
  icases (backend.bigSepL_replicate_add _ (backend.rdStockN - 2) 1).1 $$ Hos with ⟨Hos, HoM⟩
  rw [List.replicate_one]
  icases BigSepL.bigSepL_cons.1 $$ HoA with ⟨HoA, -⟩
  icases BigSepL.bigSepL_cons.1 $$ HoM with ⟨HoM, -⟩
  rw [show N + 7 = N + (2 + 5) by omega]
  icases (ownToks_add (2 + 5) N bk.γB.wb).1 $$ HnWb with ⟨HwN, Hw7⟩
  icases (ownToks_add 5 2 bk.γB.wb).1 $$ Hw7 with ⟨Hw2, Hw5⟩
  icases (ownToks_add 1 1 bk.γB.wb).1 $$ Hw2 with ⟨Hwa, Hwb⟩
  let E₂ : apply.AEnv GF := { E₁ with γbe := γbe, BkTie := srvBkTie bk }
  imod srvWTPool_alloc E₂ N ⊤ hrb $$ [Hq HwN HrtM HoM] with
    ⟨%γp, #Hpool, #Hat0, ⟨%d0, %Hd0, #Hstock⟩, Hrg⟩
  · iunfold srvWTStock
    iexists bk
    iframe Hq HwN
    isplitr
    · ipureintro; rfl
    isplitl [HrtM HoM]
    · iunfold apply.bkRT; iframe HrtM HoM
    iunfold srvWTBk
    isplitr
    · iexists _, _, _; iapply backend.isBackendS_isBackend _ _ _ _ _ _ _ _ $$ HnB
    ipureintro; exact hbp.2.1
  have hd0 : d0 = bk := (srvBkTie_inj d0 bk Hd0.symm)
  subst hd0
  ihave #Hsup := wbSupply_of_stock E₂ γp d0 $$ [$Hpool $Hstock]
  ihave HPKP : backend.newPostKPM d0.γB d0.P (fun _ => mvcc.api.mvccW d0.gx) Pk
      (fun _ => iprop(True)) d0.be D t Pr Hk $$ [HnV HnH HnRB HnPool HnRA HnRT HnDl HnFk HnSr]
  · unfold backend.newPostKPM
    iframe HnB HnSC HnV HnH HnRB HnPool HnRA HnRT HnDl HnFk HnSr
  imod (hopen d0 Pk (fun _ => iprop(True)) D L c u t Pr Hk hbp hlp hcm) $$ [Hsz Him HPKP Hreg Hwa Hwb Hsup Hos]
    with ⟨Hsto, Hrest, HrtA, HrtX⟩
  · rw [mvcc.api.etcdStorage_rest]
    iframe Hsz Him HPKP Hreg HU Hsup Hos
    unfold backend.wbTok
    iframe Hwa Hwb
  ihave ⟨-, -, HnH, HnRB, #HnPool, HnRA⟩ := hrest d0.γB d0.P _ d0.be D t $$ Hrest
  ihave ⟨HbkP, HoX, HoB⟩ := backend.bkRPool_intro d0.γB d0.P d0.be $$ [$HnPool $Hop]
  imodintro
  iexists γp
  iframe Hat0 Hrg Hstock Hsto HnB HnSC HnH HnRB HbkP HoB HnRA HnTok HnNC Ho Hw5
  isplitr
  · iintro !> %E %hE
    rw [srvWTPool_congr E E₂ γp hE]
    iexact Hpool
  iunfold apply.bkRT; iframe HrtA HoA HrtX HoX HnOk

end boot

end EtcdGrove
end Perennial
