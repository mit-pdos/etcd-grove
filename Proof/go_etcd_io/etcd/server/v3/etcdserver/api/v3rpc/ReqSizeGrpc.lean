/-
**A request gRPC delivered fits `EtcdServer`'s methods** (#91, landing B1, 2026-12-23): a received request's encoding is
below `grpcMsgMax` (`2 ^ 32`, what the registered models' `recv` gives), hence below `EtcdPb.reqSizeMax`, the bound the
methods that propose the request take of it (a real restriction on their direct callers: `reqSizeMax`'s docstring).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize
public import Proof.google_golang_org.grpc.InvGrpc

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

/-- `grpcMsgMax` is below `reqSizeMax`. -/
theorem reqSize_of_grpc {n : Nat} (h : n < grpcMsgMax) : n < EtcdPb.reqSizeMax :=
  Nat.lt_of_lt_of_le h (by unfold grpcMsgMax EtcdPb.reqSizeMax; decide)

end v3rpc
end EtcdGrove
end Perennial

end
