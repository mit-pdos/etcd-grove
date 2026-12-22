/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Alarms.lean`, over the alarm store's `Get`.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Alarms
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get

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

theorem EtcdServer.Alarms.wp_proof
    (hGet : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) :
    EtcdServer.Alarms.spec (GF := GF) (hG := hG) := by
  intro s a PA ob
  wp_start as ⟨#Ha, #Hst, Hob⟩
  ihave #Hapkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  wp_auto
  wp_apply hGet a PA (W32 0) ob $$ [$Hob] as %sl Hpost
  · iframe #
  (try wp_auto)
  iapply HΦ
  iexact Hpost

end proof

end EtcdGrove
end Perennial
