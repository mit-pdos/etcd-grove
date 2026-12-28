/-
**etcd's lease specs at grpc's request models**: `InvLease`'s `etcdLeaseGrantSpecAnyW` and
`etcdLeaseRevokeSpecW`, and `InvLeaseRead`'s `etcdLeaseTTLSpecW` and `etcdLeaseLeasesSpecAnyW`, at the
message types grpc uses (`pbLeaseGrantRequestU`, ..., of `LeaseRequestCodec`, which imports both: hence this
module, 2026-12-23).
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

/-- **`etcdLeaseTTLSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdLeaseTTLSpecW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdLeaseTTLSpec :
    GrpcSpec (GF := GF) pbLeaseTimeToLiveRequestU pbLeaseTimeToLiveResponse :=
  etcdLeaseTTLSpecW

/-- **`etcdLeaseLeasesSpecAnyW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdLeaseLeasesSpecAnyW`, over the models alone, what a service table holds; this is its
form at the message types). -/
def etcdLeaseLeasesSpecAny :
    GrpcSpec (GF := GF) pbLeaseLeasesRequestU pbLeaseLeasesResponse :=
  etcdLeaseLeasesSpecAnyW

namespace client

/-- **etcd's lease reads registered at `addr`** (persistent): what `examples/etcd/lease`'s client
calls. -/
def etcdLeaseReadAt (addr : GoString) : IProp GF :=
  iprop(isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseTimeToLive" etcdLeaseTTLSpec ∗
    isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseLeases" etcdLeaseLeasesSpecAny)

instance etcdLeaseReadAt_persistent (addr : GoString) :
    Persistent (etcdLeaseReadAt (GF := GF) addr) := by
  unfold etcdLeaseReadAt; infer_instance

end client

end specs

end EtcdGrove
end Perennial
