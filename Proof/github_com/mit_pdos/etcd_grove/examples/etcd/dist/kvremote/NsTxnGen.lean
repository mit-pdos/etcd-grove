/- Lean-first (no Rocq counterpart).

# A generated transaction through the namespace wrapper meets what its call needs (etcd-grove#100, 2026-12-19)

`genIn_txn`'s facts (`GenWire.lean`) of the prefixed wire transaction `(txW m).pfx nsPfx` the wrapper sends:
its keys not empty (before prefixing), its nesting depth, its size (keys and ends at most `5 + 3` bytes), its
nested shape and model facts; and the wrapper builder's size premises (`If`'s `cmpSizeOk`, `Then`'s and
`Else`'s `OpT.pfxSizeOkL`) of the comparisons and operation trees `callTxn` builds.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-- **What a generated transaction's call through the wrapper needs** (see the file header). -/
theorem genIn_txn_ns (m : InM) (h : GenIn m) (hk : m.kind = W64 3) :
    (txW m).keysNe ∧ txnDepthOk ((txW m).pfx nsPfx) ∧ txnSizeOk ((txW m).pfx nsPfx) ∧
    (txnRefusal (txW m) = none →
      txnNestOk ((txW m).pfx nsPfx) ∧
        (txn.txnReadonly ((txW m).pfx nsPfx) = true → txnModelIn ((txW m).pfx nsPfx))) ∧
    (∀ c ∈ m.cmps.map cmpM, cmpSizeOk (c.pfx nsPfx)) ∧
    OpT.pfxSizeOkL nsPfx (m.thn.map (opTL m (-1))) ∧ OpT.pfxSizeOkL nsPfx (m.els.map (opTL m (-1))) := by
  sorry

end pure

end etcd_dist
end EtcdGrove
end Perennial
