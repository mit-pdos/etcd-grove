/-
`cls.add(key, value, rev)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- **`cls.add(key, value, rev)`** adds the registration, and keeps the registrations in creation order, if its key is a
member's, its value has a `=` and no registration has its key; else it changes nothing and returns an error. -/
abbrev clusterInfo.add.spec : Prop :=
  ∀ (l : Loc) (tok : GoString) (ms : List memberInfo) (m : memberInfo),
  tok.length < 2 ^ 61 → m.peerURLsMap'.length < 2 ^ 63 → (addable tok ms m → ms.length < 2 ^ 62) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ ownCls l tok ms }}
    (App (App (App (Val (l @!! go.GoType.PointerType clusterInfo.ty @!! go!"add")) (Val #(m.peerRegKey'))) (Val #(m.peerURLsMap'))) (Val #(m.createRev')))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil ∧ addable tok ms m⌝ ∗ ∃ ms', ownCls l tok ms' ∗ ⌜(ms ++ [m]).Perm ms' ∧ ByRev ms'⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ ¬ addable tok ms m⌝ ∗ errSays err ∗ ownCls l tok ms) }}
end spec

end v3discovery
end EtcdGrove
end Perennial
