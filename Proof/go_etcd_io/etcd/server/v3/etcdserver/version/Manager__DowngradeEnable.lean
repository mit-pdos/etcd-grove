/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/Manager__DowngradeEnable.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Manager__DowngradeEnable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Manager__DowngradeValidate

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

theorem version.Manager.DowngradeEnable.wp_proof
    (hV : version.Manager.DowngradeValidate.spec (GF := GF) (hG := hG)) :
    version.Manager.DowngradeEnable.spec (GF := GF) (hG := hG) := by
  intro Tok ctx CV DG En Cn m sv t x
  wp_start as ⟨#Hm, #Hsv, Htok, #Ht, HEnp⟩
  ihave #Pv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #Hm' := Hm
  iunfold version.isManager at Hm'
  icases Hm' with ⟨%lg, #Hmf⟩
  iStructNamed Hmf
  ihave #Hsv' := Hsv
  iunfold version.managerServerOk at Hsv'
  icases Hsv' with ⟨%ty, %v, %hsv, #HLR, #HCV, #HDI, #HEn, #HCn⟩
  subst hsv
  wp_auto
  wp_apply (hV Tok ctx CV DG En Cn m _ t x) $$ [$Pv $Hm $Hsv $Htok $Ht] as %err ⟨Htok, #Hae, %hok⟩
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iframe #
    ipureintro
    nofun
  | nil =>
    (try wp_auto)
    have hacc := hok rfl
    ihave HE := HEnp $$ %hacc
    ihave #HEn' := HEn $$ %t %x
    wp_apply HEn' $$ [$Htok $Ht $HE] as %err' ⟨Htok, #Hae'⟩
    (try wp_auto)
    iapply HΦ
    iframe Htok Hae'
    ipureintro
    exact fun _ => hacc

end proof

end EtcdGrove
end Perennial
