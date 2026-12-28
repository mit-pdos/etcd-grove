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
  environment is `E`, serving etcd's table from the gRPC run pool `memberUpL` holds (the pool holds the store
  readers while no run is active). Since #85 S3 (2026-12-05) `memberUpL` holds the pool, built at
  `Start` (`srvRunPool_init`), not the raw stocks: the peer server's routes borrow from the same pool, so it is full
  only when no client run **and no peer request** is active. A restart design's stop must therefore drain the peer
  server too (`GracefulStop` stops only `gs`; a peer request holds a pool loan and reads the backend, and a read
  after `Cleanup` is `issues/etcd-read-after-backend-close-panic.md`); and the plain pool has no reclaim, so `G`'s
  definition needs a pool that has one.
* `GracefulStop_dist.spec G`: from `G gs E` at auth off (`ρ.rd.kv.au = false`; until no-mode N3 m5a `E.authOn = false`, on which the post's truth rests: the
  proposed axiom's docstring, in the packet), `GracefulStop` returns. (Until #102 item 6, 2026-12-22, with the store readers of the
  serving stocks, for `HardStop`'s stop request, which now carries none: `run` collects the ones `start` lent): so a member that served can be stopped,
  which `HardStop.spec`'s header (`EtcdServer__HardStop.lean:8-16`) says only a `GracefulStop` spec can allow.

**Never `∀ G`** (AR-2's C6, C7, `/shared/tmp/ar2/verdict.md` §3; SOUND WITH CAVEATS at one `G`): at `G := fun _ _ =>
True` this spec was false while it gave the readers (readers from nothing; two calls and a `HardStop` close the backend twice). As a theorem's
variable it is harmless, the closed theorem discharging `serve_dist` and this spec at one `G`. As axioms both are
stated at one exclusive trusted `opaque G` with no law (not persistent, not duplicable, produced only by
`serve_dist`/`serve_distR`), which enters `etc/tcb-baseline.txt`; and the axiom's docstring carries the 11-26 review's
fixes F1, F4, F5 (`notes/axiom-review/gracefulstop-dist.md`: the auth-off argument, grpc-go's `handlersWG`, retirement).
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
returns (#102 item 6, 2026-12-22: until then with the serving stocks' store readers, which `run` now
collects from the requests' lending, before `Cleanup`). `G` is the right to stop (S0's `grpcServing`). -/
abbrev GracefulStop_dist.spec (G : Loc → apply.AEnv GF → IProp GF) : Prop :=
  ∀ (gs : Loc) (E : apply.AEnv GF) (ρ : ReqNames),
  {{ G gs E ∗ ⌜ρ.rd.kv.au = false⌝ }}
    (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"GracefulStop")) (Val #()))
  {{ RET #(); True }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
