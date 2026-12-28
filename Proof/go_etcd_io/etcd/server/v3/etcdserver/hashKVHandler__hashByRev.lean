/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/hashKVHandler__hashByRev.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.hashKVHandler__hashByRev
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__attach
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorageAny
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem hashKVHandler.hashByRev.wp_proof
    (hA : EtcdServer.attach.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := GF))
    (hHSs : mvcc.api.store.HashStorage.answer (GF := GF) (hG := hG))
    (hHSw : mvcc.api.watchableStore.HashStorage.answer (GF := GF) (hG := hG)) :
    hashKVHandler.hashByRev.spec (GF := GF) (hG := hG) := by
  intro _ h s γg γ γlv nv rev A
  wp_start as ⟨#Hh, Hau, HA, Htok0⟩
  iunfold srvAttachRes at HA
  icases HA with ⟨Hwr, Htk, Htok⟩
  iunfold hkvHandlerOk at Hh
  icases Hh with ⟨%hv, #Hhv, %Hhs, -, #Hsrv⟩
  iunfold hkvSrvOk at Hsrv
  icases Hsrv with ⟨%cl, %cid, %kv, -, -, #Hkvf, #Hkv⟩
  haveI := Hp.1 kv γ
  iStructNamed Hhv
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pmv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave ⟨%eS, #HeS⟩ := auth.errStopped_get $$ Herrs
  ihave %Hans := mvcc.api.KV.HashStorage.answer_of_isMvcc hHSs hHSw kv γ $$ Hkv
  obtain ⟨kty, kvv, Hkveq, hAns⟩ := Hans
  subst Hkveq
  ihave #Hwg : (sync.isWaitGroup (srvWgAddr s) γg.wg goAttachWGN ∗ inv goAttachN (goAttachInv γg) : IProp GF) $$ [Hwr]
  · iunfold srvWgReaderAt at Hwr
    icases Hwr with ⟨#Hok, -⟩
    iunfold srvGoAttachOk at Hok
    icases Hok with ⟨%ch, %c, -, -, #Hwg, #Hinv, -⟩
    iframe Hwg Hinv
  icases Hwg with ⟨#Hwg, #Hinv⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  try rw [Hhs]
  have hA' := hA s γg true
  simp only [goEntryLevel, goEntry, ↓reduceIte] at hA'
  wp_apply hA' $$ [$Hwr $Htok] as %b ⟨Hwr, Hb⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hb with ⟨-, Htok⟩
    wp_auto
    iapply HΦ
    isplitl [Hwr Htk Htok]
    · iunfold srvAttachRes; iframe Hwr Htk Htok
    iright
    iframe Htok0
    iunfold txn.errVarIs
    iexists eS
    iframe HeS
    ipureintro; rfl
  · simp only [↓reduceIte]
    wp_auto_lc 1
    iapply fupd_wp
    imod srvStoreRight_take γg γ γlv nv $$ [$Htk $Hb] with ⟨HR, Hback⟩
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HR with HR
    imodintro
    iunfold srvReqRd at HR
    icases HR with ⟨Hrd, Hlv⟩
    try rw [Hhs]
    wp_apply (hKV s _) $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (hAns γ) $$ [] as %hs #Hhsa
    · iframe #
    iunfold mvcc.api.hashStoreAnswer at Hhsa
    icases Hhsa with ⟨%hty, %hvv, %Hhseq, #HHBR⟩
    subst Hhseq
    (try wp_auto)
    iunfold srvApi.auRead at Hau
    wp_apply +noauto HHBR $$ %rev %A [$Htok0 $Hrd $Hau] as %kh %cur %err ⟨Htok0, Hrd, #Herr, Hpost⟩
    iapply fupd_wp
    imod Hback $$ [Hrd Hlv] with ⟨Htk, Hb⟩
    · inext; iunfold srvReqRd; iframe Hrd Hlv
    imodintro
    wp_auto
    wp_apply wp_goAttached_Done s γg $$ [$Hsync $Hwg $Hinv $Hb] as Htok
    (try wp_auto)
    iapply HΦ
    isplitl [Hwr Htk Htok]
    · iunfold srvAttachRes; iframe Hwr Htk Htok
    ileft
    iframe Htok0 Herr Hpost

end proof

end EtcdGrove
end Perennial
