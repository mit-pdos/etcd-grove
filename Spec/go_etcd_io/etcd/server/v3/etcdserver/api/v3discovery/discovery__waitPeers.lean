/-
`d.waitPeers(cls, clusterSize, rev)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`d.waitPeers(cls, clusterSize, rev)`**, `cls` holding the registrations at a revision `c`, `rev` or later: it watches
them from `rev + 1` and leaves in `cls` those at some later revision. It returns when there are `clusterSize`, or when the
watch's channel closes. It ignores an error response, so after a compaction past `rev` it returns with nothing added, and
`joinCluster` calls it again with the same `rev`, for ever (`issues/etcd-discovery-wait-stuck-after-compaction.md`):
nothing here says that it finds the peers. -/
abbrev discovery.waitPeers.spec : Prop :=
  ∀ (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) (size : w64) (cls : Loc) (n rev : w64) (c : Nat)
    (ms : List memberInfo),
  tok.length ≤ 2 ^ 27 → 0 ≤ sint.Z rev → sint.Z rev ≤ c →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ ownDisc d dc dq t tok id γ dup ∗ discLaw γ tok size ∗ discReads γ ∗
      ownCls cls tok ms ∗ regsAt γ tok size c ms }}
    (App (App (App (Val (d @!! go.GoType.PointerType discovery.ty @!! go!"waitPeers")) (Val #cls)) (Val #n)) (Val #rev))
  {{ RET #(); ownDisc d dc dq t tok id γ dup ∗ ∃ (c' : Nat) (ms' : List memberInfo), ownCls cls tok ms' ∗
      regsAt γ tok size c' ms' ∗ ⌜c ≤ c'⌝ }}
end spec

end v3discovery
end EtcdGrove
end Perennial
