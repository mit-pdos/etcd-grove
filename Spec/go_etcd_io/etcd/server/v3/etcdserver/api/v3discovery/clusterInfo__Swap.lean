/-
`cls.Swap(i, j)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- `cls.Swap(i, j)` exchanges the registrations `i` and `j`. -/
abbrev clusterInfo.Swap.spec : Prop :=
  ∀ (l : Loc) (tok : GoString) (ms : List memberInfo) (i j : w64) (a b : memberInfo),
  0 ≤ sint.Z i → 0 ≤ sint.Z j → ms[sint.nat i]? = some a → ms[sint.nat j]? = some b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ ownCls l tok ms }}
    (App (App (Val (l @!! go.GoType.PointerType clusterInfo.ty @!! go!"Swap")) (Val #i)) (Val #j))
  {{ RET #(); ownCls l tok ((ms.set (sint.nat i) b).set (sint.nat j) a) }}
end spec

end v3discovery
end EtcdGrove
end Perennial
