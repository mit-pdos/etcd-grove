/- Lean-first (no Rocq counterpart).

`oneShot(d, h, txn)`: runs `txn` in one round trip, records it and returns its outcome. Over a
client's right to record in round `ρ`'s history (`histView`, and `histCommit` for a writable
transaction that commits, given back), the server's address, and the transaction `x`, read-only for
good, holding `t` (a one-shot transaction, or a view or shared view of a read-only one, `oneShotHow`;
every operation one the server may be sent, `opOk`): the outcome `y`, read-only, holding `out`; if
`out` is known, its event (`knownEv`: durable, its results `t`'s run on the state it read, or committed
from), in a durable prefix that extends `es0`, any prefix durable at the call.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev oneShot.spec : Prop :=
  ∀ (d : EDeployment) (h : Loc) (ρ : Nat) (q : Qp) (es0 : List Ev) (x : ETxn) (t : TxnA),
  oneShotHow x.How' t → (∀ o ∈ t.ops, opOk t.writable o) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ etcdapiAddr d.Server' ∗ histView h ρ q ∗ (⌜t.writable = true ∧ t.commit = true⌝ → histCommit h ρ q) ∗ evDur es0 ∗ txnOwn DFrac.discard x t }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.oneShot)) (Val #d)) (Val #h)) (Val #x))
  {{ (y : EOutcome), RET #y; histView h ρ q ∗ (⌜t.writable = true ∧ t.commit = true⌝ → histCommit h ρ q) ∗ ∃ out : OutA, outOwn DFrac.discard y out ∗
      (⌜out.known = true⌝ → ∃ (tok : Tok) (es : List Ev) (τ : Clk), evDur es ∗ clkLb τ ∗
        ⌜knownEvP tok t out.results es τ ∧ es0 <+: es⌝) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
