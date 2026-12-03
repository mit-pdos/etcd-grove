/-
**The schemas of etcd's gRPC message types** (#37 S4.1, 2026-12-03): the level schemas (`FieldSchema`,
`UfWire.lean`) of the etcd message types with a wire model (`etcdserverpb.PutRequest`, `PutResponse`, the
`ResponseHeader` and `mvccpb.KeyValue` they reach), **trusted** as `PbSchema.lean`'s are (read each
against its `.proto` and Go descriptor: an over-declared schema makes D1 false, an under-declared one D2),
and generated the same way, from the registered descriptors (`models/pbdesc`), by `etc/gen-pbschema.py`
between its marker lines (`TYPES_ETCD`; `--check` in `etc/gates.sh`).

Unlike `PbSchema.lean`'s, these schemas have no arm in `pbSchemaOf`: it would have to import their
packages' translations (`Code.go_etcd_io.etcd.api.v3.etcdserverpb`, which imports grpc's), which every
raft module importing `PbSchema.lean` would then load. `pbMsg` of these types (`InvPbCore.lean`) therefore
claims `ufWire (pbSchemaOf T) uf = ufWire [] uf`, the weakest claim, and each type's wire content states
its unknown fields' validity at its schema here itself (`EtcdPb.putReqHidden`, ...). Pure: no Go type.

Sources: etcd's `api/etcdserverpb/rpc.proto` and `api/mvccpb/kv.proto` at the fork's pin (proto3; every
field number below 16, so every tag is one byte).
-/
module

public import Proof.google_golang_org.protobuf.proto.UfWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

-- BEGIN etc/gen-pbschema.py (from the registered descriptors, models/pbdesc: do not edit, rerun it)

/-- `etcdserverpb.ResponseHeader` (`rpc.proto`, proto3): 1 `cluster_id` (optional uint64), 2
`member_id` (optional uint64), 3 `revision` (optional int64), 4 `raft_term` (optional uint64), 5
`leader_id` (optional uint64). -/
def EtcdPb.respHeaderSchema : FieldSchema := [(1, [0]), (2, [0]), (3, [0]), (4, [0]), (5, [0])]

/-- `etcdserverpb.PutRequest` (`rpc.proto`, proto3): 1 `key` (optional bytes), 2 `value` (optional
bytes), 3 `lease` (optional int64), 4 `prev_kv` (optional bool), 5 `ignore_value` (optional bool), 6
`ignore_lease` (optional bool). -/
def EtcdPb.putReqSchema : FieldSchema :=
  [(1, [2]), (2, [2]), (3, [0]), (4, [0]), (5, [0]), (6, [0])]

/-- `etcdserverpb.PutResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `prev_kv` (optional mvccpb.KeyValue). -/
def EtcdPb.putRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `mvccpb.KeyValue` (`kv.proto`, proto3): 1 `key` (optional bytes), 2 `create_revision` (optional
int64), 3 `mod_revision` (optional int64), 4 `version` (optional int64), 5 `value` (optional bytes),
6 `lease` (optional int64). -/
def EtcdPb.kvSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [0]), (4, [0]), (5, [2]), (6, [0])]

-- END etc/gen-pbschema.py

end EtcdGrove
end Perennial
