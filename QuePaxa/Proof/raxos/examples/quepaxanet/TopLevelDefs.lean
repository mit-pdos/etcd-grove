/- Lean-first (no Rocq counterpart).

# `quepaxanet`: the definitions its top-level statement is written in

QuePaxa over Go's net and gRPC (`examples/dsverify/quepaxa`): the thread bound the statement
(`QuePaxa/Spec/raxos/examples/quepaxanet/TopLevelRobustness.lean`) names. (The deployment and the
machines' programs, `quepaxa_dist`, are still in the statement's file.)
-/
module

public import Robustness.Statement

@[expose] public section

namespace Perennial

namespace raxos.examples.quepaxanet

/-- The statement's thread bound, `2 ^ 30`: every machine keeps fewer than `2 ^ 30` live threads
(`Robust`'s `threads`). The recorders serve gRPC, and `grpc.Server.Serve.spec` takes
`ThreadBoundLe GF (2 ^ 30)`: the model's `Serve` adds to two `sync.WaitGroup`s, `serveWG` once per
accepted connection and `handlersWG` once per stream, whose `int32` counters stay below
`threadBound GF + 2` and `2 * threadBound GF`, and `WaitGroup.Add` needs the new counter below `2 ^ 31`
(review r14; `notes/specs-only/ledger.md`, 2026-12-03). Since `Robust` at a bound covers every
execution with fewer threads, this is the statement for every bound up to `2 ^ 30`. -/
def quepaxaThreads : Nat := 2 ^ 30

end raxos.examples.quepaxanet
end Perennial
