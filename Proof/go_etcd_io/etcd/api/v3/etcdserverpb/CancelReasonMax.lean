/-
**The longest cancel reason etcd's watch server writes** (#81, the Watch reply bound, step W6, 2026-12-06;
`grpc/s14w/WATCH-PLAN.md` §3 (e2)). Lean-first (no Rocq counterpart). Pure: one constant.

The server's control responses (`watch.go`'s refused creates) carry an error's text as `CancelReason`: the
`rpctypes` errors (`ErrCompacted`'s description, the four `ErrGRPC*` auth refusals' `Error()`, at most 94 bytes)
and `mvcc: watcher range is empty`; `v3rpc.ctrlP` bounds them by this constant (proved at `recvLoop`, from
`v3rpc.watchReasons`).
-/
module

public import Perennial.Std.Attrs

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **The longest cancel reason the server writes** (its literal error texts are under 128 bytes). -/
@[word_unfold] def cancelReasonMax : Nat := 127

end EtcdPb
end EtcdGrove
end Perennial
