/- Lean-first (no Rocq counterpart).

`Main(nw, nops)` (`examples/etcd/cache/etcd_cache.go`): watchkv's `Main` (`Spec/.../watchkv/Main.lean`)
with the watch read through etcd's cache: the writers' `nw * nops` Puts picked (`genAll`), one
etcd member started in process (as `examples/etcd/putget`'s `Main`, on `cachekv`'s ports), a client
with etcd's default configuration (its default retries; D29), a cache of the prefix `ck/` over the
client (`cache.New`, the default options), the cache's watch of the prefix from revision `2`,
`nw` writer goroutines, then, after they are done, the successful Puts' log, the watch read up to
their highest revision (`collect`) and the check (`check`, which panics if the watch did not
report exactly the writes), after (2026-11-03) a progress notification of the cache's watch
(`RequestProgress`, the watch read up to it, `awaitProgress`) and its check (`checkProgress`,
which panics if its revision is past the last event: the watch claiming completeness past a
revision whose event it did not send); then (2026-11-02) the cache's `Get` of the prefix at that revision
(`WithRev`, under a timeout) and its check (`checkGet`, which panics unless it answers each key's
last watched value at or below the revision, and every key watched).

**The triple:** from the package's `isPkgInit`, the right to listen on the client address
`127.0.0.1:23873`, the main thread's token and `Main`'s named premises (`etcd_cache.premises`,
watchkv's at `cachekv`'s configuration), `Main(nw, nops)` does not panic and returns `Ok` (`0`:
the checks ran and passed), `Failed` (`1`: a step of the start failed), `WatchEnded` (`2`: the
watch ended before it reported every successful Put) or `GetFailed` (`3`: the cache's `Get`
returned an error). The premises are watchkv's: the cache needs
none of its own (its thread bound, `threadBound GF + 3 ≤ 2 ^ 31`, follows from the server's
`2 ^ 28`).

**The member's peer address** (lease 7(b) Phase B (A), 2026-12-11): the member's start bundle holds its peer
address free, beside its other addresses (`memberStartRes`'s `some peer`), though the program never listens
there: a single member can forward a lease renewal to itself (`EtcdServer.LeaseRenew` posts to the leader's peer
URL, its own), so its network's facts (`peerAddrsOk`) must cover its own peer URL, and the start reserves the
address for the cluster's raft protocol. No other address or condition is added.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.cache.Defs
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_cache

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.cache.Assumptions]

/-- See the file header. -/
abbrev Main.spec : Prop :=
  ∀ [go_etcd_io.etcd.cache.v3.Assumptions] [_root_.Perennial.errors.Assumptions]
    [_root_.Perennial.fmt.Assumptions] [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (N : Nat) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry) (nw nops : w64),
  etcd_putget.BootFacts id ctxs boot →
  threadBound GF ≤ 2 ^ 28 →
  -- (per-type stage B3) the levels of a thread token the server's gRPC runs use
  srvLevels (GF := GF) → receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  -- (2026-11-03, the whole-`bootOk` review, A) the write budget `bootstrap`'s own write-backs leave
  N + 7 + bootWB ≤ backend.wbInit →
  apply.backendUnderQuota → grpcRepliesFit →
  storage.diskOk → v3rpc.ServerMethodSets →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  0 ≤ sint.Z nw → sint.Z nw < 2 ^ 31 → 0 ≤ sint.Z nops →
  sint.Z nw * sint.Z nops < 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.cache ∗
      -- (2026-11-05, hub step 7) the member's start bundle: its WAL directory fresh and the right
      -- to listen on its client address (`netAddrFree`, which program start gives once: D19d)
      etcdstart.memberStartRes (GF := GF) go!"cachekv" ⟨some go!"127.0.0.1:23883", some go!"127.0.0.1:23873"⟩ ∗
      threadTok ∗ premises N id ctxs boot }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.cache.Main)) (Val #nw))
      (Val #nops))
  {{ (r : w64), RET #r; ⌜r = W64 0 ∨ r = W64 1 ∨ r = W64 2 ∨ r = W64 3⌝ }}

end spec

end etcd_cache
end EtcdGrove
end Perennial
