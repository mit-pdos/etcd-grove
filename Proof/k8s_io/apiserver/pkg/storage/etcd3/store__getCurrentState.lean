/-
Lean-first (no Rocq counterpart).

The proof of `(*store).getCurrentState`: the closure's captured variables are never written, so
they are persisted, and each call reads through the client (`kubernetes.Client.Get`) and answers
by `stateFromEtcdResponse`, whose key-value decodes since the read state is the store's.
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__getCurrentState
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__stateFromEtcdResponse
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdRequest
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__Get
public import Perennial.Proof.time.Link
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.GetLatest
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 16384

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.Assumptions]

theorem store.getCurrentState.wp_proof
    (wp_stateFrom : store.stateFromEtcdResponse.spec (GF := GF) (hG := hG))
    (wp_RecordEtcdRequest : metrics.RecordEtcdRequest.spec (GF := GF) (hG := hG)) :
    store.getCurrentState.spec (GF := GF) (hG := hG) := by
  intro _ Obj _ sp c ci cd verb key v p ign R hk hkl hR hverb
  wp_start as ⟨#Hst, #Hctx, #Hce, %Hv⟩
  imod machineClockLb_min with #Hmclk
  iapply wp_fupd
  (try wp_auto)
  ipersist s
  ipersist expectTransformOrDecodeError
  ipersist ignoreNotFound
  ipersist v
  ipersist key
  ipersist verb
  ipersist ctx
  imodintro
  iapply HΦ
  iunfold getStateOk
  imodintro
  iintro %Ψ Hlt Hmk HΨ
  ihave Hst' := Hst
  iunfold isStore at Hst'
  icases Hst' with ⟨%Hsp, #Fcl, #Fcodec, #Fvi, #Fti, #Fdi, #Fpp, #Frp, #Fgr, #Fmt, #Flt, %Hlt, #Hkc, #Hkcl, #Hcon, #Hlst⟩
  iunfold k8sClient at Hkcl
  icases Hkcl with ⟨%hK, #Hkh⟩
  iunfold storeListOk at Hlst
  icases Hlst with ⟨%lf, %lγ, -, -, -, %Hutf, -⟩
  ihave #Pme : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics $$ []
  · iPkgInit
  ihave #Pti : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pku : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes $$ []
  · iPkgInit
  ihave #Pcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave Hkc' := Hkc
  iStructNamed Hkc'
  wp_pure
  (try wp_auto)
  wp_apply (_root_.Perennial.time.wp_Now _) $$ [$Hmclk] as %t0 -
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty)
    (m := go!"Get")]
  wp_call
  (try wp_auto)
  wp_apply (hK.getLatest (go_etcd_io.etcd.client.v3.kubernetes.Client.mk c.cl
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) #c.kc))
      ci cd key (zero_val _) R rfl) $$ [Hlt Hmk]
    as %resp %gerr ⟨Hlt, Hget⟩
  · iframe #
    iframe Hlt
    iexact Hmk
  (try wp_auto)
  icases (k8s_io.apiserver.pkg.storage.etcd3.statusErrOk_split gerr _ _ _) $$ Hget with ⟨#Hse, Hget⟩
  wp_apply (wp_RecordEtcdRequest verb c.gr _ _ hverb Hutf.1 Hutf.2)
  · iexact Hse
  icases Hget with (⟨%Hgerr, %σ, #HR, %Hσ, #Hkv⟩ | ⟨%Hgerr, %Hgce, #Hgse, #Hgcl⟩)
  · subst Hgerr
    obtain ⟨hrevσ, hb, hvals⟩ := Hσ
    ihave %Hwf := (hR _ _ σ) $$ HR
    have hdk : ∀ kv, mvcc.findKey key σ.kvs = some kv → ∃ o b, c.S.dec kv.value = some (o, b) :=
      fun kv hkv => c.dec_of_wf σ Hwf key hk kv hkv
    (try wp_auto)
    wp_apply (wp_stateFrom Obj sp c (GoInterface.ok ci) resp.KV' (mvcc.findKey key σ.kvs)
        resp.Revision' key v p ign hdk) $$ [] as %st %err Hres
    · iframe #
      ipureintro; exact Hv
    (try wp_auto)
    iapply HΨ $$ Hlt
    iright
    iexists σ
    iframe HR
    isplitl []
    · ipureintro; exact hvals
    unfold stAt
    rw [← hrevσ]
    iexact Hres
  · cases gerr with
    | nil => exact absurd rfl Hgerr
    | ok ei =>
      (try wp_auto)
      iapply HΨ $$ Hlt
      ileft
      iapply (unkErr_client c _ (by nofun) Hgce) $$ Hgcl
      iexact Hgse

end proof

end k8s
end EtcdGrove
end Perennial
