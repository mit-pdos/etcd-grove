/-
`schema.ReadConsistentIndexRaftTerm(tx)` (`schema/cindex.go:73-77` at the etcd fork `94728676f`; M5 bootfix,
2026-12-10, coordinator-E #84 7590592943). Lean-first (no Rocq counterpart); see `InvCindex.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadConsistentIndexRaftTerm

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `ReadConsistentIndexRaftTerm(tx)`: `UnsafeReadConsistentIndexRaftTerm` between `tx.RLock()` and
`tx.RUnlock()`, which take the reader's token `RT` and give it back: one read of the raft-term key
(`metaReadTxR`'s `metaRangeSpecR`), returning what it read, `raftTermRet x` for a value `x` of the callee's choice of
which `ViewR x` holds. (Corrected #84 7592192215/7592216389: until then `ReadConsistentIndex.spec`'s caller-supplied
read AU, which with a view that pins no value let the caller choose what is read.) -/
abbrev schema.ReadConsistentIndexRaftTerm.spec : Prop :=
  ∀ (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF),
  ⊢ ∀ Φ : val → IProp GF,
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      metaReadTxR rt E View RT ViewR ∗ RT) -∗
    (∀ x : Option (w64 × w64), ViewR x -∗ RT -∗ Φ (raftTermRet x)) -∗
    WP (App (Val (@! schema.ReadConsistentIndexRaftTerm)) (Val #(GoInterface.ok rt))) {{ Φ }}

end spec

end EtcdGrove
end Perennial
