/- Lean-first (no Rocq counterpart).

# The handler's check of a prefixed transaction (etcd-grove#100, 2026-12-19)

etcd's handler check of a transaction (`txnRefusal`: `checkTxnRequest`, then `checkIntervals` of both
branches) refuses the transaction the namespace wrapper sends (`TxnModel.pfx p`) exactly as it refuses the
caller's, with the same error, when every key of the caller's is not empty (`TxnModel.keysNe`, which the
wrapper's own `ErrEmptyKey` check and the workload's keys give): the single-request checks read the
options, not the key's bytes; `checkIntervals`' items are the caller's under the prefix (`inRange_pfx`), and
its pairwise rule (`IvSeq.lean`'s `ivFinish_iff`) holds of the prefixed items exactly when of the caller's.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IvRefine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client v3rpc

section pure
variable [GooseExts]

/-- **The handler refuses a prefixed transaction as it refuses the transaction** (keys not empty). -/
theorem txnRefusal_pfx (p : GoString) (hp : PfxGood p) (t : TxnModel) (hk : t.keysNe) :
    txnRefusal (t.pfx p) = txnRefusal t := by
  sorry

end pure

end etcd_dist
end EtcdGrove
end Perennial
