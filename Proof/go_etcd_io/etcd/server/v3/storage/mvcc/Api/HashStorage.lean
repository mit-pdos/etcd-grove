/- Both concrete HashStorage receivers return the same hash storage.
Its reader loan uses the supply from the caller's MVCC handle. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.CommitApi
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashEvidence
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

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

/-- The concrete HashByRev contract needed for the interface method. -/
abbrev hashByRevAnswer : Prop :=
  ∀ (hp s : Loc) (γ : StoreNames) (rev : w64) (T : IProp GF) (Q : MvccState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      hashStorageOk hp γ.api ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ isStore s γ ∗
      levelTok 0 ∗ T ∗ readerLoan s γ T ∗ hashSampleAU γ Q }}
    (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"HashByRev")) (Val #rev))
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      levelTok 0 ∗ T ∗ mvcc.hashErrOk err ∗ hashSamplePost Q rev h cur err }}

private theorem hashStoreAnswer_of (h : hashByRevAnswer (GF := GF))
    (s hs : Loc) (γ : StoreNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ isStore s γ ∗
      rdSupply s γ ∗
      s.[store, go!"hashes"] ↦□ (interface.mkOk (go.GoType.PointerType hashStorage.ty) #hs : GoInterface) ⊢
      hashStoreAnswer (γ : MvccName)
        (interface.mkOk (go.GoType.PointerType hashStorage.ty) #hs : GoInterface) := by
  iintro ⟨#Hpkg, #Hs, #Hsup, #Hh⟩
  ihave #Hs' := Hs
  iunfold isStore at Hs'
  iNamed Hs'
  icombine Hhashes Hh gives %Heq
  have hsh : shs = hs := mkOk_loc_inj _ Heq
  subst hsh
  ihave #Hloan := rdSupply_readerLoan s γ $$ Hsup
  iunfold hashStoreAnswer
  iexists (go.GoType.PointerType hashStorage.ty), #shs
  isplitr
  · ipureintro; rfl
  iintro !> %rev %Q %Φ !> ⟨Htk, Hrt, Hau⟩ HΦ
  iunfold mvccReaders at Hrt
  iunfold mvccState at Hau
  ihave Hau : hashSampleAU γ Q $$ [Hau]
  · iunfold hashSampleAU; iexact Hau
  wp_apply (h shs s γ rev (ownToks γ.api.rdk 1) Q) $$ [$Hpkg $HhsOk $HhsSt $Hs $Htk $Hrt $Hloan $Hau]
    as %kh %cur %err ⟨Htk, Hrt, #Herr, Hpost⟩
  iapply HΦ
  iframe Htk Herr Hpost
  iunfold mvccReaders
  iexact Hrt

theorem store.HashStorage.wp_proofAnswer (h : hashByRevAnswer (GF := GF)) :
    store.HashStorage.answer (GF := GF) := by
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
  iapply hashStoreAnswer_of h s shs γ $$ [$Hs0 $Hsup $Hhashes]
  iPkgInit

theorem watchableStore.HashStorage.wp_proofAnswer (h : hashByRevAnswer (GF := GF)) :
    watchableStore.HashStorage.answer (GF := GF) := by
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
  iapply hashStoreAnswer_of h st shs γw.st $$ [$Hs0 $Hsup $Hhashes]
  iPkgInit

end Perennial.EtcdGrove.mvcc.api

end
