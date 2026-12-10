/-
`schema.UnsafeReadConsistentIndexRaftTerm(tx)` (`schema/cindex.go:64-70` at the etcd fork `94728676f`; M5 bootfix,
2026-12-10, coordinator-E #84 7590592943). Lean-first (no Rocq counterpart); see `InvCindex.lean`'s `metaRangeSpecR`.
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

/-- What `UnsafeReadConsistentIndexRaftTerm` returns for the raft-term key's value `x` (`metaRaftTermOf`'s):
`(index, raftTerm, true)` for `some (index, raftTerm)`, `(0, 0, false)` for `none`. -/
def raftTermRet (x : Option (w64 × w64)) : val :=
  match x with
  | some (i, t) => PairV (PairV #i #t) #true
  | none => PairV (PairV #(W64 0) #(W64 0)) #false

/-- `UnsafeReadConsistentIndexRaftTerm(tx)` reads the raft-term key from `tx`'s view `ViewR` (one linearizable
read, `metaRangeSpecR`, holding the reader's token `Tok`, given back) and returns what it read (`raftTermRet`). -/
abbrev schema.UnsafeReadConsistentIndexRaftTerm.spec : Prop :=
  ∀ (r : GoInterfaceOk) (E : CoPset) (ViewR : Option (w64 × w64) → IProp GF) (Tok : IProp GF),
  ⊢ ∀ Φ : val → IProp GF,
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      □ metaRangeSpecR r E ViewR Tok ∗ Tok) -∗
    (|={⊤,E}=> ∃ x : Option (w64 × w64), ViewR x ∗ (ViewR x ={E,⊤}=∗ Tok -∗ Φ (raftTermRet x))) -∗
    WP (App (Val (@! schema.UnsafeReadConsistentIndexRaftTerm)) (Val #(GoInterface.ok r))) {{ Φ }}

end spec

end EtcdGrove
end Perennial
