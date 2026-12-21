/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/hasherAdapter__ReqTimeout.lean` (#99, 2026-12-19). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.hasherAdapter__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem hasherAdapter.ReqTimeout.wp_proof
    (hRT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG)) :
    hasherAdapter.ReqTimeout.spec (GF := GF) (hG := hG) := by
  intro h et tm
  wp_start
  icases Hpre with ⟨#Het, #Htm⟩
  wp_auto
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply hRT _ et tm $$ [] as %d -
  · iframe #
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
