/- Lean-first (no Rocq counterpart).

`Check(cli, clients, ops, timeout)` (`examples/lib/txnwork/etcd_txnlin.go`; linkv-txn stage G, as
`examples/linkv`'s): `lintest.Run` with the
model `Model()`, the closure `func(input any) any { return Apply(cli, input) }`, the generator
`Gen` and the clock `lintest.CounterClock()`. Over a KV client `cli` of the KV names `γk` sending a
write at most once (`kvCli`, txnwork's `Apply.spec`'s premise; `Main` gives it of `New`'s client,
`kvCli_of_newClient`) and the instance's invariant at `γk` with the library state at the model's start
(`linkvInv γ γk`, `linkvState γ (linkv.pInit TS)`, what `linkvInv_alloc` gives), under `Run`'s bounds
on `clients` and `ops` and `CounterClock`'s on the time receipts (`receiptBound GF ≤ 2^63`): the
result is never `Illegal`, and it is `Ok` if `timeout ≤ 0`. (Restated 2026-12-06, kvscw-tw20, #84,
with txnwork's `Apply.spec`: until then over `New`'s client of one endpoint `ep` (`isNewClient`,
`clientWriteOnce`, etcd's `Put`, `Range`, `DeleteRange`, `Txn` and `Compact` registered there with
the member's apply environment `E`, read names `γr` and ids) and the invariant at `γr.kv`.)

Stated under the cache package's assumptions and `errors.As`'s target, as `Apply.spec`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Inv
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.anishathalye.porcupine

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Assumptions]

/-- See the file header. -/
abbrev Check.spec : Prop :=
  ∀ (γ : LinkvNames) (cl api : Loc) (γk : KVNames) (clients ops dur : w64),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  receiptBound GF ≤ 2 ^ 63 →
  0 ≤ sint.Z clients → sint.Z clients < 2 ^ 31 → 0 ≤ sint.Z ops →
  sint.Z clients * sint.Z ops < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin ∗
      context.isClosedchanInit ∗ kvCli cl api γk ∗ linkvInv γ γk ∗ linkvState γ (linkv.pInit TS) }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Check))
      (Val #cl)) (Val #clients)) (Val #ops)) (Val #dur))
  {{ (r : GoString), RET #r; ⌜r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok")⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
