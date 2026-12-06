/- Lean-first (no Rocq counterpart).

`ignOk(in, pre, t)` (txnwork.go): every flagged put the transaction runs is of a key in `pre` (`ignOkL`), `pre` sorted. New.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev ignOk.spec : Prop :=
  ∀ (x : Input) (m : InM) (sl : GoSlice) (es : List entry) (t : tx) (tm : TxM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ sl ↦*□ es ∗ ⌜KeysSorted es⌝ ∗ txOwn t tm }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ignOk)) (Val #x)) (Val #sl)) (Val #t))
  {{ RET #(ignOkL m es tm); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
