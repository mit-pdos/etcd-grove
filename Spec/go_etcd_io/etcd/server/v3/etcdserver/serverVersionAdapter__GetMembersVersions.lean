/-
`(*serverVersionAdapter).GetMembersVersions` (`server/etcdserver/adapters.go`): the members' versions for the version monitor (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.VersionPeers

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

/-- **`va.GetMembersVersions()`** on a `*serverVersionAdapter` `va` whose embedded server is `s` (read-only): of a server whose
fields it reads are read-only, its cluster's members' peer URLs answering `/version` (`verPeersOk`) through its peer round
tripper (`srvPeerRt`), the members' versions (`verMembers`). -/
abbrev serverVersionAdapter.GetMembersVersions.spec : Prop :=
  ∀ (va s cl lg : Loc) (U : w64 → Option (List GoString)) (lid et tm : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗ srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftClusterU cl U ∗ verPeersOk U ∗ srvMemberIDAddr s ↦□ lid ∗
      srvPeerRt s ∗ srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm }}
    (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"GetMembersVersions")) (Val #()))
  {{ (m : Loc), RET #m; verMembers m }}

end spec

end EtcdGrove
end Perennial
