/-
`(*EtcdServer).hasPublishedAttributes()` (`server.go`, added by etcd-io/etcd#22525; pr-nocrash/etcd-22525):
whether the applied membership holds this member's current attributes, `m := s.cluster.Member(s.MemberID());
return m != nil && m.Name == s.attributes.Name && slices.Equal(m.ClientURLs, s.attributes.ClientURLs)`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors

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

/-- `s.hasPublishedAttributes()`, on the server's member id, its cluster and its attributes (all
read-only), returns a Boolean and does not panic. (Its value is what `publishV3`'s snapshot watcher
branches on; neither branch's safety depends on it, so the spec does not say which.) -/
abbrev EtcdServer.hasPublishedAttributes.spec : Prop :=
  ∀ (s : Loc) (lid : w64) (cl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvMemberIDAddr s ↦□ lid ∗ srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl ∗
      srvAttrsRO s }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"hasPublishedAttributes")) (Val #()))
  {{ (b : Bool), RET #b; True }}

end spec

end EtcdGrove
end Perennial
