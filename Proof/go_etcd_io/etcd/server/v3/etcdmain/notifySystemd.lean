/-
The proof of `etcdmain.notifySystemd` (`Spec/go_etcd_io/etcd/server/v3/etcdmain/notifySystemd.lean`): two `Info`s around `SdNotify`, which returns
no error. (p2-serveclients, 2026-12-28)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.notifySystemd
public import Spec.github_com.coreos.go_systemd.v22.daemon.SdNotify
public import Spec.go_uber_org.zap.Logger__Info

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

theorem etcdmain.notifySystemd.wp_proof
    (wp_SdNotify : daemon.SdNotify.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    etcdmain.notifySystemd.spec (GF := GF) (hG := hG) := by
  intro lg henv
  wp_start as #Hlg
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hd : isPkgInit (PROP := IProp GF) pkg_id.github_com.coreos.go_systemd.v22.daemon $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_Info $$ [$Hzap $Hlg]
  try wp_auto
  wp_apply (wp_SdNotify false _ henv) $$ [$Hd]
  try wp_auto
  wp_apply wp_Info $$ [$Hzap $Hlg]
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
