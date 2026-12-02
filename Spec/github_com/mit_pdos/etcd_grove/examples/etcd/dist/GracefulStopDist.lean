/- Lean-first (no Rocq counterpart).

**DRAFT for review (etcd_safe D3 restart line; `notes/etcd-restart-axioms-packet.md`).** `gs.GracefulStop()` of the
gRPC server a member machine serves etcd's API with (grpc-go's `(*Server).GracefulStop`,
`models/grpc/server.go:1405`), at the distributed deployment's boundary. **A definition only: no axiom asserts it.**
Until Upamanyu decides on the interim axioms, a proof that needs it takes it as a hypothesis.

Compiled from S0's draft (`9e66b4dbac`, reviewed 2026-11-26 SOUND WITH FIXES, `notes/axiom-review/gracefulstop-dist.md`;
dropped from `lean` with its module in `f231e96e7a`, held on `etcd-safe-crashrestart-held/2026-11-28`). One change
from that text: **the right to stop, `grpcServing`, is a parameter `G`** of the spec (and of `serve_dist.spec`,
`ServeK.lean`, which makes it), not a trusted `opaque grpcServing : Loc → apply.AEnv GF → IProp GF := False`. A
proof takes both specs at the same `G`; nothing in this repository's trust base names it. If the axioms are
approved, each is stated at one opaque `G` (or `G` is defined from grpc's own predicates once phase 7 S2 has them).

* `G gs E` (exclusive, intended reading): the right to stop `gs`, the gRPC server of the member whose apply
  environment is `E`, serving etcd's table over the serving stocks `memberUpL` hands it (the gRPC run pool holds
  the stocks' store readers `srvStopReaders E` while no run is active).
* `GracefulStop_dist.spec G`: from `G gs E` at auth off (`E.authOn = false`, on which the post's truth rests: the
  proposed axiom's docstring, in the packet), `GracefulStop` returns with the store readers of the serving stocks
  (`srvStopReaders E`), what `HardStop`'s stop request takes (`srvStopReq`): so a member that served can be stopped,
  which `HardStop.spec`'s header (`EtcdServer__HardStop.lean:8-16`) says only a `GracefulStop` spec can allow.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.google_golang_org.grpc.InvGrpc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`gs.GracefulStop()` by the holder of the right to stop it** (DRAFT; see the file header), at auth off: it
returns with the serving stocks' store readers. `G` is the right to stop (S0's `grpcServing`). -/
abbrev GracefulStop_dist.spec (G : Loc → apply.AEnv GF → IProp GF) : Prop :=
  ∀ (gs : Loc) (E : apply.AEnv GF),
  {{ G gs E ∗ ⌜E.authOn = false⌝ }}
    (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"GracefulStop")) (Val #()))
  {{ RET #(); srvStopReaders E }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
