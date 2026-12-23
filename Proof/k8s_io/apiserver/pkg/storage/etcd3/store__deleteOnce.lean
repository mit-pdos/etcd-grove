/-
Lean-first (no Rocq counterpart).

The proof of `(*store).deleteOnce`: the caller's updates and token give the client's for the
conditional delete (`k8sAusRW_kvAu1`, by `delStepOk_item`: by `stFrom`, every state in the store's
history with the key at `origState`'s mod revision has `origState`'s object there, `itemAt`); then
the client's outcome: an error, success (the object decoded into `out` at the new revision, the
model's answer by `delete_item`), or a conflict
(nothing changed: the store's reading of the key at that state, `stateFromEtcdResponse`).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__deleteOnce
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__stateFromEtcdResponse
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.txnError
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdRequest
public import Spec.k8s_io.klog.v2.V
public import Spec.k8s_io.klog.v2.Verbose__Infof
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDelete
public import Perennial.Proof.time.Link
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

theorem store.deleteOnce.wp_proof
    (wp_stateFrom : store.stateFromEtcdResponse.spec (GF := GF) (hG := hG))
    (wp_txnError : txnError.spec (GF := GF) (hG := hG))
    (wp_RecordEtcdRequest : metrics.RecordEtcdRequest.spec (GF := GF) (hG := hG))
    (wp_V : klog.V.spec (GF := GF) (hG := hG))
    (wp_Infof : klog.Verbose.Infof.spec (GF := GF) (hG := hG)) :
    store.deleteOnce.spec (GF := GF) (hG := hG) := by
  intro _ Obj _ E _ sp c ci cd key out o0 rv0 st s v p pre validate W Φu U _ hk hkl hU hr hpre hval
  wp_start as ⟨Hlt, #Hst, #Hctx, #Hce, Hos, #Hfrom, Hout, %Hv, HW, #Hau⟩
  imod machineClockLb_min with #Hmclk
  ihave Hst' := Hst
  iunfold isStore at Hst'
  icases Hst' with ⟨%Hsp, #Fcl, #Fcodec, #Fvi, #Fti, #Fdi, #Fpp, #Frp, #Fgr, #Fmt, #Flt, %Hlt, #Hkc, #Hkcl, #Hcon, #Hlst⟩
  iunfold k8sClient at Hkcl
  icases Hkcl with ⟨%hK, #Hkh⟩
  iunfold storeListOk at Hlst
  icases Hlst with ⟨%lf, %lγ, -, -, -, %Hutf, -⟩
  iunfold contractOk at Hcon
  icases Hcon with ⟨-, #Henc, #Hver, #Htr, #Hdec, #Hzero, -⟩
  ihave #Pme : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics $$ []
  · iPkgInit
  ihave #Pti : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pku : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes $$ []
  · iPkgInit
  ihave #Pcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pkl : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 $$ []
  · iPkgInit
  ihave Hkc' := Hkc
  iStructNamed Hkc'
  ihave #HA : □ (∀ σ, kvSeen (GF := GF) c.γh σ -∗ ⌜itemAt c key s σ⌝) $$ [Hfrom]
  · iapply (stFrom_itemAt c key hk s hr)
    iexact Hfrom
  iunfold ownState at Hos
  icases Hos with ⟨%x, %m, %dsl, %Hstn, Hstp, Hobj, #Hdsl, Hm⟩
  (try wp_auto)
  wp_apply (_root_.Perennial.time.wp_Now _) $$ [$Hmclk] as %t0 -
  (try wp_auto)
  ihave Hau' := (rwLaws_kvAus c key (delStep key pre validate) W Φu U hU
    (.txn (kubernetes.optDelTxn key s.rev true)) (Or.inl ⟨_, rfl⟩)
    (fun σ => (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
      (kubernetes.optDelTxn key s.rev true)).1)
    (stepHand c (delStep key pre validate))
    (itemAt c key s)
    ⟨(fun σ hw hb hA => ⟨(delStepOk_item c key s hr pre validate hpre hval σ hw hb hA).1,
      fun hf => ⟨(delStepOk_item c key s hr pre validate hpre hval σ hw hb hA).2 hf,
        fun hh => by simpa [stepHand] using hh⟩⟩),
    (fun σ hw => keysIn_optDel _ _ _ _ hk σ hw.1),
    (fun σ _ => kvOne_optDel _ _ _ σ)⟩) $$ [HW Hau]
  · iframe HW HA Hau
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty)
    (m := go!"OptimisticDelete")]
  wp_call
  (try wp_auto)
  wp_apply (hK.optimisticDelete (go_etcd_io.etcd.client.v3.kubernetes.Client.mk c.cl
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty)
        #c.kc)) ci cd key s.rev ⟨true⟩ _) $$ [Hlt Hau']
    as %resp %derr ⟨Hlt, Hdel⟩
  · iframe #
    iframe Hlt
    iexact Hau'
  (try wp_auto)
  icases (k8s_io.apiserver.pkg.storage.etcd3.statusErrOk_split derr _ _ _) $$ Hdel with ⟨#Hse0, Hdel⟩
  wp_apply wp_txnError as %te Hte
  ihave #Hse := Hte $$ Hse0
  (try wp_auto)
  wp_apply (wp_RecordEtcdRequest go!"delete" c.gr _ _ (by decide) Hutf.1 Hutf.2)
  · iexact Hse
  (try wp_auto)
  icases Hdel with (⟨%Hde, %σ, ⟨Hres, #Hfs, %HAσ⟩, %Hσ, Hkvo⟩ | ⟨%Hde, %Hdce, #Hdse, #Hdcl⟩)
  · subst Hde
    ihave Hfs' := Hfs
    iunfold rdFacts at Hfs'
    icases Hfs' with ⟨%Hw, #Hseen⟩
    have Hσf : kvWf c σ ∧ σ.rev + 2 < 2 ^ 63 ∧ itemAt c key s σ := ⟨Hw.1, Hw.2, HAσ⟩
    obtain ⟨hsucc, hrevσ, hb⟩ := Hσ
    have hc := del_cases c σ Hσf.1 Hσf.2.1 key s.rev hr
    (try wp_auto)
    cases hsc : resp.Succeeded'
    · -- a conflict: nothing changed
      have hf : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
          (kubernetes.optDelTxn key s.rev true)).1 = false := hsucc.symm.trans hsc
      have hid := hc.1 hf
      isimp only [hf, Bool.false_or] at Hres
      isimp only [hsc, Bool.not_false, Bool.and_self, ↓reduceIte] at Hkvo
      isimp only [single_filter key σ.kvs Hσf.1.1] at Hkvo
      icases Hkvo with #Hkvo
      rw [hid] at hrevσ
      have hdk : ∀ kv, mvcc.findKey key σ.kvs = some kv → ∃ o b, c.S.dec kv.value = some (o, b) :=
        fun kv hkv => c.dec_of_wf σ Hσf.1 key hk kv hkv
      simp only [Bool.not_false]
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      (try wp_auto)
      wp_apply wp_V as %vb -
      (try wp_auto)
      -- the key: a `string`
      wp_apply wp_Infof _ _ _ _ _ $$ [$Hasl] as -
      · iframe #
        klog_args_intro
        isplitl []
        · iapply klog.argOkAt_string
        itrivial
      (try wp_auto)
      wp_apply (wp_stateFrom Obj sp c (GoInterface.ok ci) resp.KV' (mvcc.findKey key σ.kvs)
          resp.Revision' key v p false hdk) $$ [] as %st' %err' Hsr
      · iframe #
        ipureintro; exact Hv
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      iright
      isplitr
      · ipureintro; rfl
      iframe Hout
      iexists σ
      iframe Hfs Hres
      unfold stAt
      rw [← hrevσ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hsr
    · -- deleted
      have ht : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
          (kubernetes.optDelTxn key s.rev true)).1 = true := hsucc.symm.trans hsc
      obtain ⟨w, hw, hwm, -, -, hrev1⟩ := hc.2 ht
      have hmod : kubernetes.modAt key σ = s.rev := by simp [kubernetes.modAt, hw, hwm]
      obtain ⟨b, hb'⟩ := Hσf.2.2 Hσf.1 hmod
      have hdel := delete_item c σ key s b hb' pre validate hpre hval
      ihave %Hi := stFrom_item c key hk s σ Hσf.1 $$ [Hfrom Hseen]
      · iframe Hfrom Hseen
      have hdec : c.S.decode s.data = some s.o := by
        rcases Hi hmod with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact absurd h hr
        · exact h
      isimp only [ht, Bool.true_or, ↓reduceIte] at Hres
      simp only [Bool.not_true]
      (try wp_auto)
      iunfold decoderOk at Hdec
      wp_apply Hdec $$ [$Hdsl] [$Hout] as %derr Hdres
      rw [hdec]
      icases Hdres with ⟨%Hderr, Hout⟩
      subst Hderr
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iexists σ
      iframe Hres
      rw [hdel]
      simp only [respIs]
      rw [hrevσ, hrev1]
      iframe Hout
  · cases derr with
    | nil => exact absurd rfl Hde
    | ok ei =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      ileft
      isplitr
      · iapply (unkErr_client c _ (by nofun) Hdce) $$ Hdcl
        iexact Hdse
      iexists o0, rv0
      iexact Hout

end proof

end k8s
end EtcdGrove
end Perennial
