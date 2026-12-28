/-
The main tree's four gRPC registries are empty. The client and server
prove each message's codec directly, including both Snapshot directions.
These interpretations keep the binders of the corresponding opaque tables.
See notes/axiom-review/pinA-reg.md and etc/model-param-check.py.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthAdmin
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthQuery
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.go_etcd_io.etcd.client.v3.PerTypeTxn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PerTypeLeaseKeepAlive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotModels

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section interp

/-- **The main tree's `grpcReqModelOf`**: no Go type is registered as a unary method's request (every model is
proved to be protobuf's codec, K-a2). -/
def grpcReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  fun _ => none

/-- **The main tree's `grpcRepModelOf`**: no Go type is registered as a unary method's reply (every model is
proved to be protobuf's codec, K-a2). -/
def grpcRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  fun _ => none

/-- All stream requests use proved codecs. -/
def streamReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  fun _ => none

/-- All stream replies use proved codecs. -/
def streamRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  fun _ => none

end interp

end EtcdGrove
end Perennial
