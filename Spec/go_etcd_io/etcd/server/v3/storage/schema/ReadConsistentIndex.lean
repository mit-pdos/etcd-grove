/-
`schema.ReadConsistentIndex(tx)`. Lean-first (no Rocq counterpart); see `InvCindex.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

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

/-- `ReadConsistentIndex(tx)`: `UnsafeReadConsistentIndex` between `tx.RLock()` and
`tx.RUnlock()`, which take the reader's token `RT` and give it back (2026-11-29, the meta-read
fix: until then none). -/
abbrev schema.ReadConsistentIndex.spec : Prop :=
  ∀ (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF),
  ⊢ ∀ Φ : val → IProp GF,
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      metaReadTx rt E View RT ∗ RT) -∗
    readCIAU E View (fun m => iprop(RT -∗ Φ (PairV #m.1 #m.2))) -∗
    WP (App (Val (@! schema.ReadConsistentIndex)) (Val #(GoInterface.ok rt))) {{ Φ }}

end spec

end EtcdGrove
end Perennial
