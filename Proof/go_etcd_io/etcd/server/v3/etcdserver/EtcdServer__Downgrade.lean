/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Downgrade.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Downgrade
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__downgradeValidate
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__downgradeEnable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__downgradeCancel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.Downgrade.wp_proof
    (hV : EtcdServer.downgradeValidate.spec (GF := GF) (hG := hG))
    (hE : EtcdServer.downgradeEnable.spec (GF := GF) (hG := hG))
    (hC : EtcdServer.downgradeCancel.spec (GF := GF) (hG := hG)) :
    EtcdServer.Downgrade.spec (GF := GF) (hG := hG) := by
  intro s γr ctx cd r c
  wp_start as ⟨#Hview, #Hctx, Htok, #Hr, %hc⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #HEv, -⟩
  ihave #NUM := EtcdGrove.errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrUnknownMethod)
    (m := go!"etcdserver: unknown method")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HEv
  ihave #LUM := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NUM
  ihave ⟨%eUM, #HeUM, #HaUM⟩ := errVarLeaf_get _ $$ LUM
  ihave #Hr' := Hr
  iunfold downgradeReqRoC at Hr'
  icases Hr' with ⟨-, #Hrc', -, -⟩
  iunfold downgradeReqCells, downgradeReqFields at Hrc'
  icases Hrc' with ⟨#Hra, #Hrv⟩
  wp_auto
  by_cases h0 : c.action = W32 0
  · rw [decide_eq_true h0]
    (try wp_auto)
    wp_apply hV s γr ctx cd c.version $$ [Htok] as %resp %err ⟨Htok, H⟩
    · iframe #; iframe Htok
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iunfold srvDgOut at H
    iunfold srvDgOut
    icases H with (⟨%h, H⟩ | H)
    · ileft; iframe H; ipureintro; exact ⟨h.1, Or.inl ⟨h0, h.2⟩⟩
    · iright; iexact H
  rw [decide_eq_false h0]
  (try wp_auto)
  by_cases h1 : c.action = W32 1
  · rw [decide_eq_true h1]
    (try wp_auto)
    wp_apply hE s γr ctx cd r c $$ [Htok] as %resp %err ⟨Htok, %h, #Hae⟩
    · iframe #; iframe Htok
      ipureintro; exact hc h1
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iunfold srvDgOut
    iright
    iframe Hae
    ipureintro; exact h
  rw [decide_eq_false h1]
  (try wp_auto)
  by_cases h2 : c.action = W32 2
  · rw [decide_eq_true h2]
    (try wp_auto)
    wp_apply hC s γr ctx cd $$ [Htok] as %resp %err ⟨Htok, H⟩
    · iframe #; iframe Htok
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iunfold srvDgOut at H
    iunfold srvDgOut
    icases H with (⟨%h, H⟩ | H)
    · ileft; iframe H; ipureintro; exact ⟨h.1, Or.inr h2⟩
    · iright; iexact H
  rw [decide_eq_false h2]
  (try wp_auto)
  iapply HΦ
  iframe Htok
  iunfold srvDgOut
  iright
  iframe #
  ipureintro
  exact ⟨rfl, nofun⟩

end proof

end EtcdGrove
end Perennial
