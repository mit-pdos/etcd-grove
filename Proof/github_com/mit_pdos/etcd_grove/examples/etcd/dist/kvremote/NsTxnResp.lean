/- Lean-first (no Rocq counterpart).

# A reply to a prefixed transaction has `txnRes`'s kinds, keys stripped (etcd-grove#100, 2026-12-19)

`txn.Commit`'s reply through the namespace wrapper answers the prefixed request (`opRespsRel false` of the
prefixed branch), whatever the store; `txnRes` reads its responses with their keys stripped
(`OpRespM.unpfxL`). Each is of its operation's kind, nested ones too (`RespsOk`, what `txnRes.spec` takes):
the relation's shape (`opRespsShape`: the constructors and a nested transaction's branch) is all
`respsOk_of_rel` (`TxnRespOk.lean`) reads, and neither the prefix nor stripping the keys changes it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnRespOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-- **A reply to the prefixed branch, keys stripped, has `txnRes`'s kinds** (see the file header). -/
theorem respsOk_pfx (p : GoString) (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) (ops : List TOp)
    (hops : ∀ op ∈ ops, op ∈ allOpsL x) (rs : List TxnOpResult) (ms : List OpRespM)
    (h : opRespsRel false (TxnOp.pfxL p ((txnOpsL x fr ops).map opWire)) rs ms) :
    RespsOk x fr ops 0 (OpRespM.unpfxL p.length ms) := by
  sorry

end pure

end etcd_dist
end EtcdGrove
end Perennial
