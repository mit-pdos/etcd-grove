/-
`getClusterSizeKey` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- `getClusterSizeKey(tok)`: the key of the cluster's size. -/
abbrev getClusterSizeKey.spec : Prop :=
  ∀ (tok : GoString), tok.length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery }} (App (Val (@! getClusterSizeKey)) (Val #tok)) {{ RET #(sizeKey tok); True }}
end spec

end v3discovery
end EtcdGrove
end Perennial
