/-
**`KV.Commit` and `KV.HashStorage` at both store types** (2026-11-06). Lean-first (no Rocq
counterpart). Over the sealed definitions of `Api.lean` (imported with `import all`).

* `Commit`: the store's `Commit` (`store.Commit.spec`: under `s.mu`, the backend's `ForceCommit`
  with a reader token of the backend from the readers' pool) over the backend share's current names
  (`mvccBackend`'s `curAt`), a reader from the handle (the plain handle's supply, `rdSupply_lendL`;
  the watchable handle's pool, `watchReader_borrow`), the write token from the share's supply, the
  commit request: the contract's `storageReq` is the backend's `commitReq`, one of `storeReq`'s
  disjuncts with the share's `isBackend`. The watchable store's `Commit` is its inner store's
  (promoted).
* `HashStorage`: the store's `hashes` field (`isStore`'s), whose `Store` meets its spec
  (`hashStorage.Store.spec` at `hashStorageOk`), and whose `HashByRev` meets its spec given
  `store.hashByRev`'s (#85 hashkv3, 2026-12-05: `hashStoreOk`'s `HashByRev` clause, under its premise
  `hashByRev.law`; the hypothesis `hHBR` is `hashStorage.HashByRev.wp_proof`, so no result here rests
  on the unproved `store.hashByRev`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.WatchTxnApi
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__Commit
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.hashStorage__Store
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.hashStorage__HashByRev

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The contract's commit request is the store's at the share's names (d6 (3b) step 3: relational, `bkReq`'s right
disjunct, `bkReq_of_commitReqD`). -/
private theorem storeReq_of_storage (γ : StoreNames) (p : PhysNames) (d : KBReal) (hpk : p.kb = some d)
    (Pk X : IProp GF) (Y : backend.Data → IProp GF) :
    □ (∃ Pr : GMap GoString backend.BktData → IProp GF, backend.isBackend d.γB d.P (lateW d.gx) Pk d.be Pr) ∗
      storageReqD (d : MvccStorage) Pk X Y ⊢
      storeReq (γ.withPhys p) X Y := by
  iintro ⟨#Hbk, Hrq⟩
  unfold storeReq kbReq
  rw [StoreNames.withPhys_kb, hpk]
  -- (D11 (b) layer 2) the storage's request is the real backend's (`bkReq_of_reqD`)
  iunfold storageReqD at Hrq
  iapply bkReq_of_reqD $$ Hrq

/-- (d6 (3b) step 3) The store's synced data at the share's names is the storage's. -/
private theorem storageSynced_of_store (γ : StoreNames) (p : PhysNames) (d : KBReal) (hpk : p.kb = some d)
    (D : backend.Data) :
    storeSyn (GF := GF) (γ.withPhys p) D ⊢ storageSynced (d : MvccStorage) D := by
  unfold storeSyn kbSyn storageSynced
  rw [StoreNames.withPhys_kb, hpk]

/-- **`KV.Commit.contract` at `*store`.** -/
theorem store.Commit.wp_api (hC : mvcc.store.Commit.spec (GF := GF) (hG := hG)) :
    store.Commit.spec (GF := GF) := by
  intro s (γ : mvcc.StoreNames) q B Pk X Y
  iintro %Φ ⟨#Hpkg, Hmv, Hrt, HB, HX, Hrq⟩ HΦ
  iunfold mvccReaders at Hrt
  iunfold isMvcc at Hmv
  icases Hmv with #(⟨Hmv, %Hwq⟩ | Hmv)
  rotate_left 1
  · iunfold isMvccWatchable at Hmv
    icases Hmv with ⟨%s', %st, %γw, %Hk, -⟩
    exfalso
    obtain ⟨Hk, -⟩ := Hk
    rw [interface_mkOk_inj] at Hk
    exact absurd Hk.1 (by simp [watchableStore.ty, store.ty])
  iunfold isMvccPlain at Hmv
  icases Hmv with ⟨%s', %Hk, #Hs, #Hloc, -, #Hsup, -⟩
  have hs : s = s' := mkOk_loc_inj _ Hk
  subst hs
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p, %o, %d, Hcur, %Hd, #Hbk, #Hrg, #Hhp, #Hwts, %Hlp⟩
  obtain ⟨hpk, hcm, hdB⟩ := Hd
  subst hdB
  iapply wp_fupd
  imod mvcc.rdSupply_lendL s γ $$ [$Hsup $Hrt] with ⟨Hrd, Hback⟩
  ihave Hrd : ▷ storeReaderC (GF := GF) s (γ.withPhys p) $$ [Hrd]
  · rw [storeReaderC_withPhys]; iexact Hrd
  ihave #Hreq := storeReq_of_storage γ p d hpk Pk X Y $$ [$Hbk $Hrq]
  iapply (hC s (γ.withPhys p) _ o X Y) $$ [Hcur Hrd HX] [HΦ Hback HF]
  · rw [isStore_withPhys]
    iframe Hpkg Hs Hcur Hrd HX Hreq
    iright; iexact Hwts
  inext
  iintro ⟨Hcur, Hrd, %D, HY, #HD⟩
  ihave #HD := storageSynced_of_store γ p d hpk D $$ HD
  ihave Hrd : storeReaderC (GF := GF) s γ $$ [Hrd]
  · rw [← storeReaderC_withPhys s γ p]; iexact Hrd
  iunfold tokBack at Hback
  imod Hback $$ Hrd with Hrt
  imodintro
  iapply HΦ
  iunfold mvccReaders
  iframe Hrt
  isplitr [HY]
  rotate_left 1
  · iexists D; iframe HY HD
  iunfold mvccBackend
  iframe HF
  iexists p, o, d
  iframe Hcur Hbk Hrg Hhp Hwts
  ipureintro; exact ⟨⟨hpk, hcm, rfl⟩, Hlp⟩

/-- **`KV.Commit.contract` at `*watchableStore`**: its inner store's (promoted). -/
theorem watchableStore.Commit.wp_api (hC : mvcc.store.Commit.spec (GF := GF) (hG := hG)) :
    watchableStore.Commit.spec (GF := GF) := by
  intro s (γ : mvcc.StoreNames) q B Pk X Y
  wp_start as ⟨Hmv, Hrt, HB, HX, Hrq⟩
  iunfold mvccReaders at Hrt
  iunfold isMvcc at Hmv
  icases Hmv with #(⟨Hmv, %Hwq⟩ | Hmv)
  · iunfold isMvccPlain at Hmv
    icases Hmv with ⟨%s', %Hk, -⟩
    exfalso
    rw [interface_mkOk_inj] at Hk
    exact absurd Hk.1 (by simp [watchableStore.ty, store.ty])
  iunfold isMvccWatchable at Hmv
  icases Hmv with ⟨%s', %st, %γw, %Hk, #Hws, -, #Hrp, #Hloc, -⟩
  obtain ⟨Hk, hγ⟩ := Hk
  rw [interface_mkOk_inj] at Hk
  have hs : s = s' := go.intoVal_inj Hk.2
  subst hs hγ
  ihave #Hws' := Hws
  iunfold isWatchableStore at Hws'
  icases Hws' with ⟨%vc, %stc, %rv, %γv, Hws'⟩
  iNamed Hws'
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p, %o, %d, Hcur, %Hd, #Hbk, #Hrg, #Hhp, #Hwts, %Hlp⟩
  obtain ⟨hpk, hcm, hdB⟩ := Hd
  subst hdB
  wp_auto_lc 1
  iapply fupd_wp
  imod watchReader_borrow s st γw $$ [$Hlc1 $Hrp $Hrt] with ⟨Hrd, Hback⟩
  imodintro
  iapply wp_fupd
  ihave Hrd : ▷ storeReaderC (GF := GF) st (γw.st.withPhys p) $$ [Hrd]
  · rw [storeReaderC_withPhys]; inext; iexact Hrd
  ihave #Hreq := storeReq_of_storage γw.st p d hpk Pk X Y $$ [$Hbk $Hrq]
  wp_apply (hC st (γw.st.withPhys p) _ o X Y) $$ [Hcur Hrd HX] as ⟨Hcur, Hrd, %D, HY, #HD⟩
  · rw [isStore_withPhys]
    iframe Hs Hcur Hrd HX Hreq
    iright; iexact Hwts
  ihave #HD := storageSynced_of_store γw.st p d hpk D $$ HD
  ihave Hrd : storeReaderC (GF := GF) st γw.st $$ [Hrd]
  · rw [← storeReaderC_withPhys st γw.st p]; iexact Hrd
  iunfold tokBack at Hback
  imod Hback $$ Hrd with Hrt
  imodintro
  iapply HΦ
  iunfold mvccReaders
  iframe Hrt
  isplitr [HY]
  rotate_left 1
  · iexists D; iframe HY HD
  iunfold mvccBackend
  iframe HF
  iexists p, o, d
  iframe Hcur Hbk Hrg Hhp Hwts
  ipureintro; exact ⟨⟨hpk, hcm, rfl⟩, Hlp⟩

/-- **A readers' supply lends a reader for a reader token** (`readerLoan`, what
`hashStorage.HashByRev` takes): `rdSupply_lend`. -/
theorem rdSupply_readerLoan (s : Loc) (γ : StoreNames) :
    rdSupply (GF := GF) s γ ⊢ mvcc.readerLoan s γ (ownToks γ.api.rdk 1) := by
  iintro #Hsup
  iunfold mvcc.readerLoan
  iintro !> ⟨Hlc, Hrk⟩
  imod mvcc.rdSupply_lend s γ $$ [$Hsup $Hlc $Hrk] with ⟨Hrd, Hback⟩
  imodintro
  iframe Hrd
  iunfold api.tokBack at Hback
  iexact Hback

/-- The store's `hashes` meets `hashStoreOk`: `Store` by its spec; `HashByRev` by its spec, given
`store.hashByRev`'s (the clause's premise `hashByRev.law`), with the reader token on loan from the
handle's readers' supply (`rdSupply_readerLoan`). -/
private theorem hashStoreOk_of (hHS : mvcc.hashStorage.Store.spec (GF := GF) (hG := hG))
    (hHBR : mvcc.store.hashByRev.spec (GF := GF) (hG := hG) →
      mvcc.hashStorage.HashByRev.spec (GF := GF) (hG := hG))
    (s hs : Loc) (γ : StoreNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ isStore s γ ∗
      rdSupply s γ ∗
      s.[store, go!"hashes"] ↦□ (interface.mkOk (go.GoType.PointerType hashStorage.ty) #hs : GoInterface) ⊢
      hashStoreOk (γ : MvccName)
        (interface.mkOk (go.GoType.PointerType hashStorage.ty) #hs : GoInterface) := by
  iintro ⟨#Hpkg, #Hs, #Hsup, #Hh⟩
  ihave #Hs' := Hs
  iunfold isStore at Hs'
  iNamed Hs'
  icombine Hhashes Hh gives %Heq
  have hsh : shs = hs := mkOk_loc_inj _ Heq
  subst hsh
  ihave #Hloan := rdSupply_readerLoan s γ $$ Hsup
  iunfold hashStoreOk
  iexists (go.GoType.PointerType hashStorage.ty), #shs
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %kh %Φ !> Hcert HΦ
    iunfold hashOk at Hcert
    wp_apply (hHS shs kh γ.api) $$ [$Hpkg $HhsOk $Hcert]
    iapply HΦ; itrivial
  · iintro !> %rev %Hlaw %Htb %Φ !> ⟨Htk0, Hrt⟩ HΦ
    haveI := Htb
    iunfold mvccReaders at Hrt
    wp_apply (hHBR Hlaw shs s γ rev (ownToks γ.api.rdk 1)) $$ [$Hpkg $HhsOk $HhsSt $Hs $Htk0 $Hrt $Hloan]
      as %kh %cur %err ⟨Htk0, Hrt, #Herr⟩
    iapply HΦ
    iframe Htk0 Herr
    iunfold mvccReaders
    iexact Hrt

/-- **`KV.HashStorage.contract` at `*store`.** -/
theorem store.HashStorage.wp_proofApi (hHS : mvcc.hashStorage.Store.spec (GF := GF) (hG := hG))
    (hHBR : mvcc.store.hashByRev.spec (GF := GF) (hG := hG) →
      mvcc.hashStorage.HashByRev.spec (GF := GF) (hG := hG)) :
    store.HashStorage.spec (GF := GF) := by
  intro s (γ : mvcc.StoreNames)
  wp_start as Hmv
  iunfold isMvcc at Hmv
  icases Hmv with #(⟨Hmv, %Hwq⟩ | Hmv)
  rotate_left 1
  · iunfold isMvccWatchable at Hmv
    icases Hmv with ⟨%s', %st, %γw, %Hk, -⟩
    exfalso
    obtain ⟨Hk, -⟩ := Hk
    rw [interface_mkOk_inj] at Hk
    exact absurd Hk.1 (by simp [watchableStore.ty, store.ty])
  iunfold isMvccPlain at Hmv
  icases Hmv with ⟨%s', %Hk, #Hs, -, -, #Hsup, -⟩
  have hs : s = s' := mkOk_loc_inj _ Hk
  subst hs
  ihave #Hs0 := Hs
  iunfold isStore at Hs
  iNamed Hs
  wp_auto
  iapply HΦ
  iapply hashStoreOk_of hHS hHBR s shs γ $$ [$Hs0 $Hsup $Hhashes]
  iPkgInit

/-- **`KV.HashStorage.contract` at `*watchableStore`**: its inner store's (promoted), the reader
tokens on loan from the watchable handle's pool (`rdSupply_watch`). -/
theorem watchableStore.HashStorage.wp_proofApi (hHS : mvcc.hashStorage.Store.spec (GF := GF) (hG := hG))
    (hHBR : mvcc.store.hashByRev.spec (GF := GF) (hG := hG) →
      mvcc.hashStorage.HashByRev.spec (GF := GF) (hG := hG)) :
    watchableStore.HashStorage.spec (GF := GF) := by
  intro s (γ : mvcc.StoreNames)
  wp_start as Hmv
  iunfold isMvcc at Hmv
  icases Hmv with #(⟨Hmv, %Hwq⟩ | Hmv)
  · iunfold isMvccPlain at Hmv
    icases Hmv with ⟨%s', %Hk, -⟩
    exfalso
    rw [interface_mkOk_inj] at Hk
    exact absurd Hk.1 (by simp [watchableStore.ty, store.ty])
  iunfold isMvccWatchable at Hmv
  icases Hmv with ⟨%s', %st, %γw, %Hk, #Hws, -, #Hrp, -⟩
  obtain ⟨Hk, hγ⟩ := Hk
  rw [interface_mkOk_inj] at Hk
  have hs : s = s' := go.intoVal_inj Hk.2
  subst hs
  ihave #Hsup := mvcc.rdSupply_watch s st γw $$ Hrp
  iunfold isWatchableStore at Hws
  icases Hws with ⟨%vc, %stc, %rv, %γv, Hws⟩
  iNamed Hws
  ihave #Hs0 := Hs
  iunfold isStore at Hs
  iNamed Hs
  wp_auto
  wp_method_call; wp_call
  (try wp_auto)
  iapply HΦ
  rw [← hγ]
  iapply hashStoreOk_of hHS hHBR st shs γw.st $$ [$Hs0 $Hsup $Hhashes]
  iPkgInit

/-- **`hashByRev.law`, from `mvcc.store.hashByRev.spec`** (peer-exclusion, 2026-12-12): exposes
the sealed `hashByRev.law` for `ApiResults.lean` to discharge with `mvcc.store.wp_hashByRev`. -/
theorem hashByRev.law_of (h : mvcc.store.hashByRev.spec (GF := GF) (hG := hG)) :
    hashByRev.law (GF := GF) := h

end proof

end api
end mvcc
end EtcdGrove
end Perennial
