/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/logRaftCommunication.lean`
(etcd#21401, pr-nocrash follow-up): `lg.Core()` is the `nopCore` (`zap.Logger.Core`), whose `Enabled`
is `false`, so the function returns before reading the message. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.logRaftCommunication
public import Spec.go_uber_org.zap.Logger__Core

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.logRaftCommunication.wp_proof
    (hCore : zap.Logger.Core.spec (GF := GF) (hG := hG)) :
    rafthttp.logRaftCommunication.spec (GF := GF) (hG := hG) := by
  intro lg lid m rid dir
  wp_start as #Hlg
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_apply hCore lg $$ []
  · iframe #
  (try wp_auto)
  wp_method_call
  wp_call
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
