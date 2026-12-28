/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Attach.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Attach
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__attach
public import Spec.context.AfterFunc
public import Perennial.Proof.context.Results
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

theorem EtcdServer.Attach.wp_proof
    (hA : EtcdServer.attach.spec (GF := GF) (hG := hG))
    (hAF : context.AfterFunc.spec (GF := GF) (hG := hG)) :
    EtcdServer.Attach.spec (GF := GF) (hG := hG) := by
  intro s γ ctx cd
  wp_start as ⟨Hwr, #Hsc, Htok, #Hctx⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave ⟨%eS, #HeS⟩ := auth.errStopped_get $$ Herrs
  ihave #Hwg : (sync.isWaitGroup (srvWgAddr s) γ.wg goAttachWGN ∗ inv goAttachN (goAttachInv γ) : IProp GF) $$ [Hwr]
  · iunfold srvWgReaderAt at Hwr
    icases Hwr with ⟨#Hok, -⟩
    iunfold srvGoAttachOk at Hok
    icases Hok with ⟨%ch, %c, -, -, #Hwg, #Hinv, -⟩
    iframe Hwg Hinv
  icases Hwg with ⟨#Hwg, #Hinv⟩
  iunfold srvCtxBuilt at Hsc
  icases Hsc with ⟨%sc, %scd, #Hsca, #Hscx⟩
  wp_auto
  have hA' := hA s γ true
  simp only [goEntryLevel, goEntry, ↓reduceIte] at hA'
  wp_apply hA' $$ [$Hwr $Htok] as %b ⟨Hwr, Hb⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hb with ⟨#Hst, Htok⟩
    wp_auto
    iapply HΦ
    iframe Hwr
    iright
    iframe Hst Htok
    iunfold txn.errVarIs
    iexists eS
    iframe HeS
    ipureintro; rfl
  · simp only [↓reduceIte]
    (try wp_auto)
    wp_apply _root_.Perennial.context.wp_WithCancel_any ctx cd $$ [$Hctx] as %c %γ' %cancel ⟨#Hcancel, #Hc, #Hvf⟩
    iunfold _root_.Perennial.context.cancelSpec at Hcancel
    (try wp_auto)
    ipersist s
    ipersist cancel
    wp_apply +noauto hAF sc scd cancel $$ [] as %unl #Hunl
    · iframe Hscx
      iunfold context.afterRun
      iintro Htt
      iapply Hcancel $$ []
      · imodintro; itrivial
      inext
      iintro -
      iframe Htt
      ipureintro; exact isPanic_intoVal ()
    wp_pures
    wp_alloc unlink_ptr as unlink
    wp_pures
    wp_store
    ipersist unlink
    wp_auto
    iapply HΦ
    iframe Hwr
    ileft
    isplitl []
    · ipureintro; rfl
    iframe Hb
    isplitl []
    · iexists c, γ'
      iframe Hc Hvf
      ipureintro; rfl
    imodintro
    iintro %Φ' Hatt HΦ'
    (try wp_auto)
    wp_bind (App (Val #unl) (Val #()))
    iapply Hunl
    inext
    iintro %b
    (try wp_auto)
    wp_bind (App (Val #cancel) (Val #()))
    iapply Hcancel $$ []
    · imodintro; itrivial
    inext
    iintro -
    (try wp_auto)
    wp_apply wp_goAttached_Done s γ $$ [$Hsync $Hwg $Hinv $Hatt] as Htok
    (try wp_auto)
    iapply HΦ' $$ Htok

end proof

end EtcdGrove
end Perennial
