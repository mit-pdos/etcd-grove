/-
`cls.getInitClusterStr(size)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Defs
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`cls.getInitClusterStr(size)`** of registrations `types.NewURLsMap` parses (each the text of one or more
`name=url`, `vals`): the values of the first `size` of them, joined by `,`, and no error. -/
abbrev clusterInfo.getInitClusterStr.spec : Prop :=
  ∀ (l : Loc) (tok : GoString) (ms : List memberInfo) (size : w64) (ess : List (List (GoString × GoString))),
  0 ≤ sint.Z size → ms.map (·.peerURLsMap') = ess.map types.clusterStr → (∀ es ∈ ess, es ≠ []) →
  (∀ es ∈ ess, ∀ e ∈ es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) →
  ((go!"," : GoString).intercalate ((ms.take (sint.nat size)).map (·.peerURLsMap'))).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ ownCls l tok ms }}
    (App (Val (l @!! go.GoType.PointerType clusterInfo.ty @!! go!"getInitClusterStr")) (Val #size))
  {{ RET (PairV #((go!"," : GoString).intercalate ((ms.take (sint.nat size)).map (·.peerURLsMap'))) #GoInterface.nil);
      ownCls l tok ms }}
end spec

end v3discovery
end EtcdGrove
end Perennial
