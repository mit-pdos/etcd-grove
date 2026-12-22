/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/Manager__DowngradeCancel.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Manager__DowngradeCancel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

theorem version.Manager.DowngradeCancel.wp_proof :
    version.Manager.DowngradeCancel.spec (GF := GF) (hG := hG) := by
  intro Tok ctx CV DG En Cn m sv
  wp_start as ⟨#Hm, #Hsv, Htok, HCnp⟩
  ihave #Pv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #HVer : (EtcdGrove.errorsNewVars go_etcd_io.etcd.server.v3.etcdserver.version.versionErrMsgs : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pv
  ihave #NNo := EtcdGrove.errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.version.ErrNoInflightDowngrade)
    (m := go!"etcdserver: no inflight downgrade job")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.version.versionErrMsgs]) $$ HVer
  ihave #LNo := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NNo
  ihave ⟨%eNo, #HeNo, #HaNo⟩ := errVarLeaf_get _ $$ LNo
  ihave #Hm' := Hm
  iunfold version.isManager at Hm'
  icases Hm' with ⟨%lg, #Hmf⟩
  iStructNamed Hmf
  ihave #Hsv' := Hsv
  iunfold version.managerServerOk at Hsv'
  icases Hsv' with ⟨%ty, %v, %hsv, #HLR, #HCV, #HDI, #HEn, #HCn⟩
  subst hsv
  wp_auto
  wp_apply HLR $$ Htok as %err0 ⟨Htok, #Hae0⟩
  (try wp_auto)
  cases err0 with
  | ok e0 =>
    (try wp_auto)
    iapply HΦ
    iframe Htok Hae0
    ipureintro
    nofun
  | nil =>
    (try wp_auto)
    wp_apply HDI $$ Htok as %d ⟨Htok, %tv, %en, #Hd, %hDG⟩
    (try wp_auto)
    iStructNamed Hd
    (try wp_auto)
    cases en with
    | false =>
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iframe #
      ipureintro
      nofun
    | true =>
      (try wp_auto)
      ihave HC := HCnp $$ %hDG
      wp_apply HCn $$ [$Htok $HC] as %err' ⟨Htok, #Hae'⟩
      (try wp_auto)
      iapply HΦ
      iframe Htok Hae'
      ipureintro
      exact fun _ => hDG

end proof

end EtcdGrove
end Perennial
