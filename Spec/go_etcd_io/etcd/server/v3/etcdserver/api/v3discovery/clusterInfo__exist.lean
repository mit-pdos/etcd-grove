/-
`cls.exist(key)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Defs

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

/-- `cls.exist(key)`: whether a registration has the key `key`. -/
abbrev clusterInfo.exist.spec : Prop :=
  ∀ (l : Loc) (tok : GoString) (ms : List memberInfo) (key : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ ownCls l tok ms }}
    (App (Val (l @!! go.GoType.PointerType clusterInfo.ty @!! go!"exist")) (Val #key))
  {{ RET #(decide (key ∈ ms.map (·.peerRegKey'))); ownCls l tok ms }}
end spec

end v3discovery
end EtcdGrove
end Perennial
