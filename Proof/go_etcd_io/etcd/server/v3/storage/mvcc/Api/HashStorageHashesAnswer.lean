/- `HashStorage()`'s two method contracts on the value it returns (`KV.HashStorage.answerH`), over the
specs of `HashByRev` (`hashByRevAnswer`) and `Hashes` (#99, 2026-12-19). -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorageHashes
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorage
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.hashStorage__Hashes
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorage
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

private theorem hashStoreHashes_of [ThreadBoundLe GF (2 ^ 30)]
    (hh : mvcc.hashStorage.Hashes.spec (GF := GF) (hG := hG)) (s hs : Loc) (γ : StoreNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ isStore s γ ∗
      s.[store, go!"hashes"] ↦□ (interface.mkOk (go.GoType.PointerType hashStorage.ty) #hs : GoInterface) ⊢
      hashStoreHashes (γ : MvccName)
        (interface.mkOk (go.GoType.PointerType hashStorage.ty) #hs : GoInterface) := by
  iintro ⟨#Hpkg, #Hs, #Hh⟩
  ihave #Hs' := Hs
  iunfold isStore at Hs'
  iNamed Hs'
  icombine Hhashes Hh gives %Heq
  have hsh : shs = hs := mkOk_loc_inj _ Heq
  subst hsh
  iunfold hashStoreHashes
  iexists (go.GoType.PointerType hashStorage.ty), #shs
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> Htk HΦ
  wp_apply (hh shs γ.api) $$ [$Hpkg $HhsOk $Htk] as %sl ⟨Htk, %xs, Hsl, #Hc⟩
  iapply HΦ
  iframe Htk
  iexists xs
  iframe Hsl
  iunfold hashesOk
  iunfold hashCache at Hc
  unfold hashOk
  iexact Hc

theorem store.HashStorage.wp_answerH [ThreadBoundLe GF (2 ^ 30)] (h : hashByRevAnswer (GF := GF))
    (hh : mvcc.hashStorage.Hashes.spec (GF := GF) (hG := hG)) :
    store.HashStorage.answerH (GF := GF) := by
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
  isplitl
  · iapply hashStoreAnswer_of h s shs γ $$ [$Hs0 $Hsup $Hhashes]
    iPkgInit
  · iapply hashStoreHashes_of hh s shs γ $$ [$Hs0 $Hhashes]
    iPkgInit

theorem watchableStore.HashStorage.wp_proofAnswerH [ThreadBoundLe GF (2 ^ 30)]
    (h : hashByRevAnswer (GF := GF)) (hh : mvcc.hashStorage.Hashes.spec (GF := GF) (hG := hG)) :
    watchableStore.HashStorage.answerH (GF := GF) := by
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
  isplitl
  · iapply hashStoreAnswer_of h st shs γw.st $$ [$Hs0 $Hsup $Hhashes]
    iPkgInit
  · iapply hashStoreHashes_of hh st shs γw.st $$ [$Hs0 $Hhashes]
    iPkgInit

end Perennial.EtcdGrove.mvcc.api

end
