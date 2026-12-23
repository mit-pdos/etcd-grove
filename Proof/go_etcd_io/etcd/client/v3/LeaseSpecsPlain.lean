/-
**etcd's `LeaseGrant` and `LeaseRevoke` specs at the registered request models**: `InvLease`'s
`etcdLeaseGrantSpecAnyW` and `etcdLeaseRevokeSpecW` at the message types the codec registers
(`pbLeaseGrantRequestU`, `pbLeaseRevokeRequestU`, `LeaseRequestCodec`, which imports `InvLease`:
hence this module, 2026-12-23).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [EM : EtcdModel GF]

/-- **`etcdLeaseGrantSpecAnyW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdLeaseGrantSpecAnyW`, over the models alone, what a service table holds; this is its
form at the message types). -/
def etcdLeaseGrantSpecAny :
    GrpcSpec (GF := GF) pbLeaseGrantRequestU pbLeaseGrantResponse :=
  etcdLeaseGrantSpecAnyW

/-- **`etcdLeaseRevokeSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdLeaseRevokeSpecW`, over the models alone, what a service table holds; this is its form
at the message types). -/
def etcdLeaseRevokeSpec :
    GrpcSpec (GF := GF) pbLeaseRevokeRequestU pbLeaseRevokeResponse :=
  etcdLeaseRevokeSpecW

end specs

end EtcdGrove
end Perennial
