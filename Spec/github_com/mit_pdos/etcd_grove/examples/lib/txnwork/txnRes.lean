/- Lean-first (no Rocq counterpart).

`txnRes(in, t, ok, resps)` (txnwork.go): a new slice of a transaction's results, from the input `in`
(holding `m`), the transaction `t` (holding `tm`) that gave the responses, its verdict `ok`, and the
responses `resps` (`opRespsMsg ps ms`), each of its operation's kind (`RespsOk`, nested ones too):
`txnResL m tm ok ms` (one per response, a nested transaction's followed by its own), read-only.
Restated 2026-12-06 (kvscw, #84) over the extended model (nested transactions; until then
`linkv.resOf` of a flat transaction's results).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnResDefs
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev txnRes.spec : Prop :=
  ∀ (x : Input) (m : InM) (t : tx) (tm : TxM) (ok : Bool) (sl : GoSlice) (ps : List Loc)
    (ms : List OpRespM),
  RespsOk m tm.idx (branchL tm ok) 0 ms →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      inOwn x m ∗ txOwn t tm ∗ sl ↦*□ ps ∗ opRespsMsg ps ms }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txnRes))
      (Val #x)) (Val #t)) (Val #ok)) (Val #sl))
  {{ (out : GoSlice), RET #out; ∃ rs : List TRes, out ↦*□ rs ∗
      [∗list] r;rm ∈ rs;(txnResL m tm ok ms), tresOwn r rm }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
