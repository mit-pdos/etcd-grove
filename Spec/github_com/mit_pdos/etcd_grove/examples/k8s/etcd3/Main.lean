/- Lean-first (no Rocq counterpart).

`Main(clients, ops, watchers, wops)` (`examples/k8s/etcd3/k8s_etcd3.go`; stage 6g of `notes/k8s-etcd3-plan.md`):
one etcd member started in process (as `examples/lib/txnwork`'s `Main`, on `k8setcd3`'s ports), a
kubernetes client configured for one attempt per call (`MaxUnaryRetries: 1`), the seed keys
written in the older encoding (`seed`), the Kubernetes etcd3 store over the client (`etcd3.New`,
the driver's codec, versioner, transformer and decoder), and `Check(s, st0, h0, clients, ops, watchers, wops, 0)`,
with a panic if porcupine reports the history `Illegal`.

**The triple:** from the package's `isPkgInit`, the right to listen on the client address
`127.0.0.1:23896`, the main thread's token and `Main`'s named premises (`k8s_etcd3.premises`,
putget's at `k8setcd3`'s configuration, `Proof/.../k8setcd3/MainDefs.lean`), `Main(clients, ops, watchers, wops)` does
not panic and returns `Ok` (the check ran: the history is linearizable) or `Unknown` (a step
before the check failed). The pure premises are putget's (`etcd_putget.Main.spec`: the member id and
bootstrap log, the thread and time-receipt bounds, the server's workload and effect premises,
gRPC's method sets, `errors.As`'s target, the method-set classes of `*errorString`), the method-set
fact the store asks of the driver's objects (`objTyOk`: `*Obj` is a `runtime.Object` and not a
`runtime.Unstructured`; `methodSet` is uninterpreted), the one its `errOut` asks of
`*storage.StorageError` (`storageErrTyOk`: it has `Unwrap`, so no client error is one) and `Run`'s bounds on `clients` and `ops`. Stated under the cache package's assumptions, as putget's.

**The member's peer address** (lease 7(b) Phase B (A), 2026-12-11): the member's start bundle holds its peer
address free, beside its other addresses (`memberStartRes`'s `some peer`), though the program never listens
there: a single member can forward a lease renewal to itself (`EtcdServer.LeaseRenew` posts to the leader's peer
URL, its own), so its network's facts (`peerAddrsOk`) must cover its own peer URL, and the start reserves the
address for the cluster's raft protocol. No other address or condition is added.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MainDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev Main.spec : Prop :=
  ∀ [k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
    [k8s_io.apimachinery.pkg.runtime.Assumptions] [k8s_io.apimachinery.pkg.runtime.schema.Assumptions]
    [k8s_io.apiserver.pkg.storage.Assumptions] [k8s_io.apiserver.pkg.storage.value.Assumptions]
    (N : Nat) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (clients ops watchers wops : w64),
  etcd_putget.BootFacts id ctxs boot →
  threadBound GF ≤ 2 ^ 28 →
  -- (per-type stage B3) the levels of a thread token the server's gRPC runs use
  srvLevels (GF := GF) → receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  -- (2026-11-03, the whole-`bootOk` review, A) the write budget `bootstrap`'s own write-backs leave
  N + 7 + bootWB ≤ backend.wbInit →
  apply.backendUnderQuota → grpcRepliesFit →
  storage.diskOk → v3rpc.ServerMethodSets →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → storageErrTyOk →
  objTyOk →
  0 ≤ sint.Z clients → 0 ≤ sint.Z watchers → sint.Z clients + sint.Z watchers < 2 ^ 31 →
  0 ≤ sint.Z ops → 0 ≤ sint.Z wops →
  sint.Z clients * sint.Z ops + sint.Z watchers * sint.Z wops < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      -- (2026-11-05, hub step 7) the member's start bundle: its WAL directory fresh and the right
      -- to listen on its client address (`netAddrFree`, which program start gives once: D19d)
      etcdstart.memberStartRes (GF := GF) go!"k8setcd3" ⟨some go!"127.0.0.1:23906", some go!"127.0.0.1:23896"⟩ ∗
      threadTok ∗ premises N id ctxs boot }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Main))
      (Val #clients)) (Val #ops)) (Val #watchers)) (Val #wops))
  {{ (r : GoString), RET #r; ⌜r = go!"Ok" ∨ r = go!"Unknown"⌝ }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
