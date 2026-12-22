/-
`(*serverVersionAdapter).UpdateClusterVersion` (`server/etcdserver/adapters.go`): the version monitor's proposal, in a goroutine (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MonitorsOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`va.UpdateClusterVersion(ver)`** on a `*serverVersionAdapter` `va` whose embedded server is `s` (read-only), of a version
the monitors may propose: `s.GoAttach` of `s.updateClusterVersionV3(ver)`. With what that goroutine takes (the monitors'
permission, the read view, the pools `NewServer` built, the ids' credits: all persistent), and `GoAttach`'s reader slot and
level, given back. -/
abbrev serverVersionAdapter.UpdateClusterVersion.spec : Prop :=
  ∀ (on : Bool) (va s : Loc) (ver : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γg : GoNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜ρ.kv.au = on⌝ ∗
      ⌜apply.semverValid ver ∧ apply.semverAtMostServer ver⌝ ∗ structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗
      srvMonitorPermitM on s E ρ ∗ isServerReadM on s E γr ∗ srvRevokeBuilt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      srvWgReaderAt s γg ∗ levelTok 1 }}
    (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"UpdateClusterVersion")) (Val #ver))
  {{ RET #(); srvWgReaderAt s γg ∗ levelTok 1 }}

end spec

end EtcdGrove
end Perennial
