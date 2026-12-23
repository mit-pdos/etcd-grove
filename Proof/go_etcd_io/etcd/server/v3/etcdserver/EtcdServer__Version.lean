/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Version.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Version
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.NewManager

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

theorem EtcdServer.Version.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hNM : version.NewManager.spec (GF := GF) (hG := hG)) :
    EtcdServer.Version.spec (GF := GF) (hG := hG) := by
  intro s l
  wp_start as ⟨#Hlgf, #Hlgok, Hlr⟩
  ihave #Pv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  wp_auto
  wp_apply hLg s l $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  -- `NewServerVersionAdapter(s)`: an allocation
  wp_func_call
  wp_call
  (try wp_auto)
  wp_alloc va as Hva
  wp_auto
  ipersist Hva
  ihave #HvaS : structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s $$ []
  · iStructNamed Hva; iexact EtcdServer
  wp_apply hNM l _ $$ [$Pv] as %m #Hm
  (try wp_auto)
  iapply HΦ
  iframe Hlr
  iexists _
  iframe Hm
  iunfold srvVersionAdapter
  iexists va
  iframe HvaS
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
