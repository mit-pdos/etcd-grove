/- Lean-first (no Rocq counterpart).

`runTx(in, pre, kvs, r, t)` (txnwork.go): `runTxL`: the store after the chosen branch, its results and their operations, whether it changed, the verdict; `pre` and `kvs` sorted, the input of the workload's size, the results fitting. Replaces `runOps`.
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
abbrev runTx.spec : Prop :=
  ∀ (x : Input) (m : InM) (psl ksl : GoSlice) (ps ks : List entry) (r : w64) (t : tx) (tm : TxM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ ⌜WorkIn m⌝ ∗ psl ↦*□ ps ∗ ksl ↦*□ ks ∗ ⌜KeysSorted ps ∧ KeysSorted ks ∧ ks.length + (runTxL m ps ks r tm).2.1.length < 2 ^ 63⌝ ∗ txOwn t tm }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.runTx)) (Val #x)) (Val #psl)) (Val #ksl)) (Val #r)) (Val #t))
  {{ (kvs res ops : GoSlice) (ch ok : Bool), RET (PairV (PairV (PairV (PairV #kvs #res) #ops) #ch) #ok); kvs ↦*□ (runTxL m ps ks r tm).1 ∗ (∃ rs : List TRes, res ↦*□ rs ∗ [∗list] y;ym ∈ rs;(runTxL m ps ks r tm).2.1, tresOwn y ym) ∗ ops ↦*□ (runTxL m ps ks r tm).2.2.1 ∗ ⌜ch = (runTxL m ps ks r tm).2.2.2.1 ∧ ok = (runTxL m ps ks r tm).2.2.2.2⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
