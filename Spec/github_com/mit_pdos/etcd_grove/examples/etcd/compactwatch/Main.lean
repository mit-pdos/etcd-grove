/-
**`compactkv`** (the client's `kv.Compact`, 2026-11-01): putgetc's file, for putgetc under
compaction pressure (`etcdstart.StartCompactingServer`, revision mode, retention 1; rounds of a put of
the round's key, a client compaction at the revision before it, a get of the key); putgetc's and
putget's history below is the originals'.

`Main()` (`examples/etcd/compactwatch/etcd_compactwatch.go`; item 9, stage 2, 2026-10-18): one etcd member started in
process with the auto-compactor on, a client connected to it, and five rounds of a `Put` of the
round's key with value `v`, a `Compact` at the revision before the put's and a `Get` of the key,
each with a panic unless the `Get` returned `v`. Lean-first (no Rocq counterpart).

**The triple:** from the package's `isPkgInit`, the right to listen on the client address
`127.0.0.1:23794` (`netAddrFree`, which program start gives once: D19d), the main thread's token
(`Start` forks the server's goroutines) and `Main`'s named premises (`etcd_compactwatch.premises`,
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/compactwatch/Defs.lean`), `Main()` returns: it does not
panic, so each round's `Get` that returned `nil` returned its `Put`'s value (D18's monotone
route, over the rounds: `etcd_compactwatch.roundsInv`).

**The pure premises:** the member id and bootstrap log Go computes (`etcd_compactwatch.BootFacts`); the
logic's thread bound and the time-receipt bounds (the adequacy theorem's choices: `threadBound GF ≤
2 ^ 28`, `receiptBound GF ≤ 2 ^ 48` and `≤ N + 1`); the named workload and effect premises of the
server's construction
(`apply.backendUnderQuota`, `grpcRepliesFit`, `storage.diskOk`); Go's method sets of the gRPC service values
(`v3rpc.ServerMethodSets`) and that `errors.As` takes `*rpctypes.EtcdError` as a target (both
discharged by the adequacy theorem, from the package assumptions).
The method-set facts of `*errorString` (`ErrorStringLeaf`, theorems of the package assumptions),
which make `io.EOF`'s package fact the server's `eofVar` (`v3rpc.eofVar_of_init`; until 2026-10-20, when Perennial's `io`
and `context` facts did not keep `EOF`'s value and `closedchan`'s invariant, the two named Props
`EofFromIoInit` and `ClosedchanFromContextInit` stood here). The proof
allocates the storage registry (D19r (B)); it is stated under the cache package's assumptions,
which the server's and the client's lemmas take (their files' section variables) although
`compactkv` does not import the cache.

**The member's peer address** (lease 7(b) Phase B (A), 2026-12-11): the member's start bundle holds its peer
address free, beside its other addresses (`memberStartRes`'s `some peer`), though the program never listens
there: a single member can forward a lease renewal to itself (`EtcdServer.LeaseRenew` posts to the leader's peer
URL, its own), so its network's facts (`peerAddrsOk`) must cover its own peer URL, and the start reserves the
address for the cluster's raft protocol. No other address or condition is added.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.Defs
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_compactwatch

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.Assumptions]

/-- See the file header. -/
abbrev Main.spec : Prop :=
  ∀ (N : Nat) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry),
  BootFacts id ctxs boot →
  threadBound GF ≤ 2 ^ 28 →
  -- (per-type stage B3) the levels of a thread token the server's gRPC runs use
  srvLevels (GF := GF) → receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  -- (2026-11-03, the whole-`bootOk` review, A) the write budget `bootstrap`'s own write-backs leave
  N + 7 + bootWB ≤ backend.wbInit →
  apply.backendUnderQuota → grpcRepliesFit → storage.diskOk →
  v3rpc.ServerMethodSets →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch ∗
      -- (2026-11-05, hub step 7) the member's start bundle: its WAL directory fresh and the right
      -- to listen on its client address (`netAddrFree`, which program start gives once: D19d)
      etcdstart.memberStartRes (GF := GF) go!"compactkv" ⟨some go!"127.0.0.1:23804", some go!"127.0.0.1:23794"⟩ ∗
      threadTok ∗ premises N id ctxs boot }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.Main)) (Val #()))
  {{ RET #(); True }}

end spec

end etcd_compactwatch
end EtcdGrove
end Perennial
