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

/-- `etcdserverpb.CompactionRequest` (`rpc.proto`, proto3): 1 `revision` (optional int64), 2
`physical` (optional bool). -/
def EtcdPb.compactReqSchema : FieldSchema := [(1, [0]), (2, [0])]

/-- `etcdserverpb.CompactionResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.compactRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.LeaseGrantRequest` (`rpc.proto`, proto3): 1 `TTL` (optional int64), 2 `ID`
(optional int64). -/
def EtcdPb.leaseGrantReqSchema : FieldSchema := [(1, [0]), (2, [0])]

/-- `etcdserverpb.LeaseGrantResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `ID` (optional int64), 3 `TTL` (optional int64), 4 `error` (optional
string). -/
def EtcdPb.leaseGrantRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [0]), (4, [2])]

/-- `etcdserverpb.LeaseRevokeRequest` (`rpc.proto`, proto3): 1 `ID` (optional int64). -/
def EtcdPb.leaseRevokeReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.LeaseRevokeResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.leaseRevokeRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.LeasePrimaryRequest` (`raft_internal.proto`, proto3): 1 `member_id` (optional
uint64). -/
def EtcdPb.leasePrimaryReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.DeleteRangeRequest` (`rpc.proto`, proto3): 1 `key` (optional bytes), 2 `range_end`
(optional bytes), 3 `prev_kv` (optional bool). -/
def EtcdPb.delRangeReqSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [0])]

/-- `etcdserverpb.RangeRequest` (`rpc.proto`, proto3): 1 `key` (optional bytes), 2 `range_end`
(optional bytes), 3 `limit` (optional int64), 4 `revision` (optional int64), 5 `sort_order`
(optional enum etcdserverpb.RangeRequest.SortOrder), 6 `sort_target` (optional enum
etcdserverpb.RangeRequest.SortTarget), 7 `serializable` (optional bool), 8 `keys_only` (optional
bool), 9 `count_only` (optional bool), 10 `min_mod_revision` (optional int64), 11 `max_mod_revision`
(optional int64), 12 `min_create_revision` (optional int64), 13 `max_create_revision` (optional
int64). -/
def EtcdPb.rangeReqSchema : FieldSchema :=
  [(1, [2]), (2, [2]), (3, [0]), (4, [0]), (5, [0]), (6, [0]), (7, [0]), (8, [0]), (9, [0]),
   (10, [0]), (11, [0]), (12, [0]), (13, [0])]

/-- `etcdserverpb.DeleteRangeResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `deleted` (optional int64), 3 `prev_kvs` (repeated mvccpb.KeyValue).
-/
def EtcdPb.delRangeRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [2])]

/-- `etcdserverpb.RangeResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `kvs` (repeated mvccpb.KeyValue), 3 `more` (optional bool), 4
`count` (optional int64). -/
def EtcdPb.rangeRespSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [0]), (4, [0])]

/-- `etcdserverpb.Compare` (`rpc.proto`, proto3): 1 `result` (optional enum
etcdserverpb.Compare.CompareResult), 2 `target` (optional enum etcdserverpb.Compare.CompareTarget),
3 `key` (optional bytes), 4 `version` (optional int64, oneof target_union), 5 `create_revision`
(optional int64, oneof target_union), 6 `mod_revision` (optional int64, oneof target_union), 7
`value` (optional bytes, oneof target_union), 8 `lease` (optional int64, oneof target_union), 64
`range_end` (optional bytes). -/
def EtcdPb.cmpSchema : FieldSchema :=
  [(1, [0]), (2, [0]), (3, [2]), (4, [0]), (5, [0]), (6, [0]), (7, [2]), (8, [0]), (64, [2])]

/-- `etcdserverpb.RequestOp` (`rpc.proto`, proto3): 1 `request_range` (optional
etcdserverpb.RangeRequest, oneof request), 2 `request_put` (optional etcdserverpb.PutRequest, oneof
request), 3 `request_delete_range` (optional etcdserverpb.DeleteRangeRequest, oneof request), 4
`request_txn` (optional etcdserverpb.TxnRequest, oneof request). -/
def EtcdPb.reqOpSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2]), (4, [2])]

/-- `etcdserverpb.ResponseOp` (`rpc.proto`, proto3): 1 `response_range` (optional
etcdserverpb.RangeResponse, oneof response), 2 `response_put` (optional etcdserverpb.PutResponse,
oneof response), 3 `response_delete_range` (optional etcdserverpb.DeleteRangeResponse, oneof
response), 4 `response_txn` (optional etcdserverpb.TxnResponse, oneof response). -/
def EtcdPb.respOpSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2]), (4, [2])]

/-- `etcdserverpb.TxnRequest` (`rpc.proto`, proto3): 1 `compare` (repeated etcdserverpb.Compare), 2
`success` (repeated etcdserverpb.RequestOp), 3 `failure` (repeated etcdserverpb.RequestOp). -/
def EtcdPb.txnReqSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2])]

/-- `etcdserverpb.TxnResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `succeeded` (optional bool), 3 `responses` (repeated
etcdserverpb.ResponseOp). -/
def EtcdPb.txnRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [2])]

/-- `etcdserverpb.WatchCreateRequest` (`rpc.proto`, proto3): 1 `key` (optional bytes), 2 `range_end`
(optional bytes), 3 `start_revision` (optional int64), 4 `progress_notify` (optional bool), 5
`filters` (repeated enum etcdserverpb.WatchCreateRequest.FilterType, packed), 6 `prev_kv` (optional
bool), 7 `watch_id` (optional int64), 8 `fragment` (optional bool). -/
def EtcdPb.watchCreateReqSchema : FieldSchema :=
  [(1, [2]), (2, [2]), (3, [0]), (4, [0]), (5, [0, 2]), (6, [0]), (7, [0]), (8, [0])]

/-- `etcdserverpb.WatchCancelRequest` (`rpc.proto`, proto3): 1 `watch_id` (optional int64). -/
def EtcdPb.watchCancelReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.WatchProgressRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.watchProgressReqSchema : FieldSchema := []

/-- `etcdserverpb.WatchRequest` (`rpc.proto`, proto3): 1 `create_request` (optional
etcdserverpb.WatchCreateRequest, oneof request_union), 2 `cancel_request` (optional
etcdserverpb.WatchCancelRequest, oneof request_union), 3 `progress_request` (optional
etcdserverpb.WatchProgressRequest, oneof request_union). -/
def EtcdPb.watchReqSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2])]

/-- `etcdserverpb.WatchResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `watch_id` (optional int64), 3 `created` (optional bool), 4
`canceled` (optional bool), 5 `compact_revision` (optional int64), 6 `cancel_reason` (optional
string), 7 `fragment` (optional bool), 11 `events` (repeated mvccpb.Event). -/
def EtcdPb.watchRespSchema : FieldSchema :=
  [(1, [2]), (2, [0]), (3, [0]), (4, [0]), (5, [0]), (6, [2]), (7, [0]), (11, [2])]

/-- `mvccpb.Event` (`kv.proto`, proto3): 1 `type` (optional enum mvccpb.Event.EventType), 2 `kv`
(optional mvccpb.KeyValue), 3 `prev_kv` (optional mvccpb.KeyValue). -/
def EtcdPb.eventSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2])]

/-- `etcdserverpb.LeaseTimeToLiveRequest` (`rpc.proto`, proto3): 1 `ID` (optional int64), 2 `keys`
(optional bool). -/
def EtcdPb.leaseTTLReqSchema : FieldSchema := [(1, [0]), (2, [0])]

/-- `etcdserverpb.LeaseKeepAliveRequest` (`rpc.proto`, proto3): 1 `ID` (optional int64). -/
def EtcdPb.leaseKeepAliveReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.LeaseKeepAliveResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `ID` (optional int64), 3 `TTL` (optional int64). -/
def EtcdPb.leaseKeepAliveRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [0])]

/-- `etcdserverpb.AuthUserAddResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authUserAddRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthRoleAddResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authRoleAddRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.LeaseLeasesRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.leaseLeasesReqSchema : FieldSchema := []

/-- `etcdserverpb.LeaseStatus` (`rpc.proto`, proto3): 1 `ID` (optional int64). -/
def EtcdPb.leaseStatusSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.LeaseLeasesResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `leases` (repeated etcdserverpb.LeaseStatus). -/
def EtcdPb.leaseLeasesRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthenticateRequest` (`rpc.proto`, proto3): 1 `name` (optional string), 2
`password` (optional string). -/
def EtcdPb.authenticateReqSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthenticateResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `token` (optional string). -/
def EtcdPb.authenticateRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthRoleAddRequest` (`rpc.proto`, proto3): 1 `name` (optional string). -/
def EtcdPb.authRoleAddReqSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthUserGetRequest` (`rpc.proto`, proto3): 1 `name` (optional string). -/
def EtcdPb.authUserGetReqSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthUserDeleteRequest` (`rpc.proto`, proto3): 1 `name` (optional string). -/
def EtcdPb.authUserDeleteReqSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthRoleGetRequest` (`rpc.proto`, proto3): 1 `role` (optional string). -/
def EtcdPb.authRoleGetReqSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthRoleDeleteRequest` (`rpc.proto`, proto3): 1 `role` (optional string). -/
def EtcdPb.authRoleDeleteReqSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthUserGrantRoleRequest` (`rpc.proto`, proto3): 1 `user` (optional string), 2
`role` (optional string). -/
def EtcdPb.authUserGrantRoleReqSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthUserRevokeRoleRequest` (`rpc.proto`, proto3): 1 `name` (optional string), 2
`role` (optional string). -/
def EtcdPb.authUserRevokeRoleReqSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthUserChangePasswordRequest` (`rpc.proto`, proto3): 1 `name` (optional string),
2 `password` (optional string), 3 `hashedPassword` (optional string). -/
def EtcdPb.authUserChangePasswordReqSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2])]

/-- `etcdserverpb.AuthEnableRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.authEnableReqSchema : FieldSchema := []

/-- `etcdserverpb.AuthEnableResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authEnableRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthDisableResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authDisableRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthUserDeleteResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authUserDeleteRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthUserChangePasswordResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authUserChangePasswordRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthUserGrantRoleResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authUserGrantRoleRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthUserRevokeRoleResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authUserRevokeRoleRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthRoleDeleteResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authRoleDeleteRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthRoleGrantPermissionResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authRoleGrantPermissionRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthRoleRevokePermissionResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.authRoleRevokePermissionRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.LeaseCheckpointResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.leaseCheckpointRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.LeaseTimeToLiveResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `ID` (optional int64), 3 `TTL` (optional int64), 4 `grantedTTL`
(optional int64), 5 `keys` (repeated bytes). -/
def EtcdPb.leaseTTLRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [0]), (4, [0]), (5, [2])]

/-- `authpb.UserAddOptions` (`auth.proto`, proto3): 1 `no_password` (optional bool). -/
def EtcdPb.userAddOptsSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.AuthUserAddRequest` (`rpc.proto`, proto3): 1 `name` (optional string), 2
`password` (optional string), 3 `options` (optional authpb.UserAddOptions), 4 `hashedPassword`
(optional string). -/
def EtcdPb.authUserAddReqSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2]), (4, [2])]

/-- `etcdserverpb.AlarmRequest` (`rpc.proto`, proto3): 1 `action` (optional enum
etcdserverpb.AlarmRequest.AlarmAction), 2 `memberID` (optional uint64), 3 `alarm` (optional enum
etcdserverpb.AlarmType). -/
def EtcdPb.alarmReqSchema : FieldSchema := [(1, [0]), (2, [0]), (3, [0])]

/-- `etcdserverpb.AlarmMember` (`rpc.proto`, proto3): 1 `memberID` (optional uint64), 2 `alarm`
(optional enum etcdserverpb.AlarmType). -/
def EtcdPb.alarmMemSchema : FieldSchema := [(1, [0]), (2, [0])]

/-- `etcdserverpb.AlarmResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `alarms` (repeated etcdserverpb.AlarmMember). -/
def EtcdPb.alarmRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.StatusRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.statusReqSchema : FieldSchema := []

/-- `etcdserverpb.DowngradeInfo` (`rpc.proto`, proto3): 1 `enabled` (optional bool), 2
`targetVersion` (optional string). -/
def EtcdPb.downgradeInfoSchema : FieldSchema := [(1, [0]), (2, [2])]

/-- `etcdserverpb.StatusResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `version` (optional string), 3 `dbSize` (optional int64), 4 `leader`
(optional uint64), 5 `raftIndex` (optional uint64), 6 `raftTerm` (optional uint64), 7
`raftAppliedIndex` (optional uint64), 8 `errors` (repeated string), 9 `dbSizeInUse` (optional
int64), 10 `isLearner` (optional bool), 11 `storageVersion` (optional string), 12 `dbSizeQuota`
(optional int64), 13 `downgradeInfo` (optional etcdserverpb.DowngradeInfo). -/
def EtcdPb.statusRespSchema : FieldSchema :=
  [(1, [2]), (2, [2]), (3, [0]), (4, [0]), (5, [0]), (6, [0]), (7, [0]), (8, [2]), (9, [0]),
   (10, [0]), (11, [2]), (12, [0]), (13, [2])]

/-- `etcdserverpb.DefragmentRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.defragReqSchema : FieldSchema := []

/-- `etcdserverpb.DefragmentResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.defragRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.HashRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.hashReqSchema : FieldSchema := []

/-- `etcdserverpb.HashResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `hash` (optional uint32). -/
def EtcdPb.hashRespSchema : FieldSchema := [(1, [2]), (2, [0])]

/-- `etcdserverpb.HashKVRequest` (`rpc.proto`, proto3): 1 `revision` (optional int64). -/
def EtcdPb.hashKVReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.HashKVResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `hash` (optional uint32), 3 `compact_revision` (optional int64), 4
`hash_revision` (optional int64). -/
def EtcdPb.hashKVRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [0]), (4, [0])]

/-- `etcdserverpb.MoveLeaderRequest` (`rpc.proto`, proto3): 1 `targetID` (optional uint64). -/
def EtcdPb.moveLeaderReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.MoveLeaderResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader). -/
def EtcdPb.moveLeaderRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.SnapshotRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.snapshotReqSchema : FieldSchema := []

/-- `etcdserverpb.SnapshotResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `remaining_bytes` (optional uint64), 3 `blob` (optional bytes), 4
`version` (optional string). -/
def EtcdPb.snapshotRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [2]), (4, [2])]

/-- `etcdserverpb.DowngradeRequest` (`rpc.proto`, proto3): 1 `action` (optional enum
etcdserverpb.DowngradeRequest.DowngradeAction), 2 `version` (optional string). -/
def EtcdPb.downgradeReqSchema : FieldSchema := [(1, [0]), (2, [2])]

/-- `etcdserverpb.DowngradeResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `version` (optional string). -/
def EtcdPb.downgradeRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `leasepb.LeaseInternalRequest` (`lease.proto`, proto3): 1 `LeaseTimeToLiveRequest` (optional
etcdserverpb.LeaseTimeToLiveRequest). -/
def EtcdPb.leaseInternalReqSchema : FieldSchema := [(1, [2])]

/-- `leasepb.LeaseInternalResponse` (`lease.proto`, proto3): 1 `LeaseTimeToLiveResponse` (optional
etcdserverpb.LeaseTimeToLiveResponse). -/
def EtcdPb.leaseInternalRespSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.AuthDisableRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.authDisableReqSchema : FieldSchema := []

/-- `etcdserverpb.AuthStatusRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.authStatusReqSchema : FieldSchema := []

/-- `etcdserverpb.AuthUserListRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.authUserListReqSchema : FieldSchema := []

/-- `etcdserverpb.AuthRoleListRequest` (`rpc.proto`, proto3): no fields. -/
def EtcdPb.authRoleListReqSchema : FieldSchema := []

/-- `authpb.Permission` (`auth.proto`, proto3): 1 `permType` (optional enum authpb.Permission.Type),
2 `key` (optional bytes), 3 `range_end` (optional bytes). -/
def EtcdPb.permSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2])]

/-- `etcdserverpb.MemberRemoveRequest` (`rpc.proto`, proto3): 1 `ID` (optional uint64). -/
def EtcdPb.memberRemoveReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.MemberPromoteRequest` (`rpc.proto`, proto3): 1 `ID` (optional uint64). -/
def EtcdPb.memberPromoteReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.MemberListRequest` (`rpc.proto`, proto3): 1 `linearizable` (optional bool). -/
def EtcdPb.memberListReqSchema : FieldSchema := [(1, [0])]

/-- `etcdserverpb.AuthStatusResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `enabled` (optional bool), 3 `authRevision` (optional uint64). -/
def EtcdPb.authStatusRespSchema : FieldSchema := [(1, [2]), (2, [0]), (3, [0])]

/-- `etcdserverpb.AuthUserGetResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `roles` (repeated string). -/
def EtcdPb.authUserGetRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthUserListResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `users` (repeated string). -/
def EtcdPb.authUserListRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthRoleListResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `roles` (repeated string). -/
def EtcdPb.authRoleListRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.Member` (`rpc.proto`, proto3): 1 `ID` (optional uint64), 2 `name` (optional
string), 3 `peerURLs` (repeated string), 4 `clientURLs` (repeated string), 5 `isLearner` (optional
bool). -/
def EtcdPb.memberSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2]), (4, [2]), (5, [0])]

/-- `etcdserverpb.MemberAddRequest` (`rpc.proto`, proto3): 1 `peerURLs` (repeated string), 2
`isLearner` (optional bool). -/
def EtcdPb.memberAddReqSchema : FieldSchema := [(1, [2]), (2, [0])]

/-- `etcdserverpb.MemberUpdateRequest` (`rpc.proto`, proto3): 1 `ID` (optional uint64), 2 `peerURLs`
(repeated string). -/
def EtcdPb.memberUpdReqSchema : FieldSchema := [(1, [0]), (2, [2])]

/-- `etcdserverpb.MemberRemoveResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `members` (repeated etcdserverpb.Member). -/
def EtcdPb.memberRemoveRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.MemberUpdateResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `members` (repeated etcdserverpb.Member). -/
def EtcdPb.memberUpdRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.MemberListResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `members` (repeated etcdserverpb.Member). -/
def EtcdPb.memberListRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.MemberPromoteResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `members` (repeated etcdserverpb.Member). -/
def EtcdPb.memberPromoteRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.MemberAddResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `member` (optional etcdserverpb.Member), 3 `members` (repeated
etcdserverpb.Member). -/
def EtcdPb.memberAddRespSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2])]

/-- `etcdserverpb.AuthRoleRevokePermissionRequest` (`rpc.proto`, proto3): 1 `role` (optional
string), 2 `key` (optional bytes), 3 `range_end` (optional bytes). -/
def EtcdPb.authRoleRevokePermissionReqSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2])]

/-- `etcdserverpb.AuthRoleGetResponse` (`rpc.proto`, proto3): 1 `header` (optional
etcdserverpb.ResponseHeader), 2 `perm` (repeated authpb.Permission). -/
def EtcdPb.authRoleGetRespSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.AuthRoleGrantPermissionRequest` (`rpc.proto`, proto3): 1 `name` (optional string),
2 `perm` (optional authpb.Permission). -/
def EtcdPb.authRoleGrantPermissionReqSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `etcdserverpb.RequestHeader` (`raft_internal.proto`, proto3): 1 `ID` (optional uint64), 2
`username` (optional string), 3 `auth_revision` (optional uint64). -/
def EtcdPb.reqHeaderSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [0])]

/-- `etcdserverpb.InternalAuthenticateRequest` (`raft_internal.proto`, proto3): 1 `name` (optional
string), 2 `password` (optional string), 3 `simple_token` (optional string). -/
def EtcdPb.internalAuthReqSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2])]

/-- `etcdserverpb.LeaseCheckpoint` (`rpc.proto`, proto3): 1 `ID` (optional int64), 2 `remaining_TTL`
(optional int64). -/
def EtcdPb.leaseCheckpointSchema : FieldSchema := [(1, [0]), (2, [0])]

/-- `etcdserverpb.LeaseCheckpointRequest` (`rpc.proto`, proto3): 1 `checkpoints` (repeated
etcdserverpb.LeaseCheckpoint). -/
def EtcdPb.leaseCheckpointReqSchema : FieldSchema := [(1, [2])]

/-- `etcdserverpb.DowngradeVersionTestRequest` (`rpc.proto`, proto3): 1 `ver` (optional string). -/
def EtcdPb.downgradeVersionTestReqSchema : FieldSchema := [(1, [2])]

/-- `membershippb.Attributes` (`membership.proto`, proto3): 1 `name` (optional string), 2
`client_urls` (repeated string). -/
def EtcdPb.attrsSchema : FieldSchema := [(1, [2]), (2, [2])]

/-- `membershippb.ClusterVersionSetRequest` (`membership.proto`, proto3): 1 `ver` (optional string).
-/
def EtcdPb.clusterVersionSetReqSchema : FieldSchema := [(1, [2])]

/-- `membershippb.ClusterMemberAttrSetRequest` (`membership.proto`, proto3): 1 `member_ID` (optional
uint64), 2 `member_attributes` (optional membershippb.Attributes). -/
def EtcdPb.clusterMemberAttrSetReqSchema : FieldSchema := [(1, [0]), (2, [2])]

/-- `membershippb.DowngradeInfoSetRequest` (`membership.proto`, proto3): 1 `enabled` (optional
bool), 2 `ver` (optional string). -/
def EtcdPb.downgradeInfoSetReqSchema : FieldSchema := [(1, [0]), (2, [2])]

/-- `etcdserverpb.InternalRaftRequest` (`raft_internal.proto`, proto3): 1 `ID` (optional uint64), 3
`range` (optional etcdserverpb.RangeRequest), 4 `put` (optional etcdserverpb.PutRequest), 5
`delete_range` (optional etcdserverpb.DeleteRangeRequest), 6 `txn` (optional
etcdserverpb.TxnRequest), 7 `compaction` (optional etcdserverpb.CompactionRequest), 8 `lease_grant`
(optional etcdserverpb.LeaseGrantRequest), 9 `lease_revoke` (optional
etcdserverpb.LeaseRevokeRequest), 10 `alarm` (optional etcdserverpb.AlarmRequest), 11
`lease_checkpoint` (optional etcdserverpb.LeaseCheckpointRequest), 12 `lease_revoke_claim` (optional
uint64), 13 `lease_primary` (optional etcdserverpb.LeasePrimaryRequest), 100 `header` (optional
etcdserverpb.RequestHeader), 1000 `auth_enable` (optional etcdserverpb.AuthEnableRequest), 1011
`auth_disable` (optional etcdserverpb.AuthDisableRequest), 1012 `authenticate` (optional
etcdserverpb.InternalAuthenticateRequest), 1013 `auth_status` (optional
etcdserverpb.AuthStatusRequest), 1100 `auth_user_add` (optional etcdserverpb.AuthUserAddRequest),
1101 `auth_user_delete` (optional etcdserverpb.AuthUserDeleteRequest), 1102 `auth_user_get`
(optional etcdserverpb.AuthUserGetRequest), 1103 `auth_user_change_password` (optional
etcdserverpb.AuthUserChangePasswordRequest), 1104 `auth_user_grant_role` (optional
etcdserverpb.AuthUserGrantRoleRequest), 1105 `auth_user_revoke_role` (optional
etcdserverpb.AuthUserRevokeRoleRequest), 1106 `auth_user_list` (optional
etcdserverpb.AuthUserListRequest), 1107 `auth_role_list` (optional
etcdserverpb.AuthRoleListRequest), 1200 `auth_role_add` (optional etcdserverpb.AuthRoleAddRequest),
1201 `auth_role_delete` (optional etcdserverpb.AuthRoleDeleteRequest), 1202 `auth_role_get`
(optional etcdserverpb.AuthRoleGetRequest), 1203 `auth_role_grant_permission` (optional
etcdserverpb.AuthRoleGrantPermissionRequest), 1204 `auth_role_revoke_permission` (optional
etcdserverpb.AuthRoleRevokePermissionRequest), 1300 `cluster_version_set` (optional
membershippb.ClusterVersionSetRequest), 1301 `cluster_member_attr_set` (optional
membershippb.ClusterMemberAttrSetRequest), 1302 `downgrade_info_set` (optional
membershippb.DowngradeInfoSetRequest), 9900 `downgrade_version_test` (optional
etcdserverpb.DowngradeVersionTestRequest). -/
def EtcdPb.irrSchema : FieldSchema :=
  [(1, [0]), (3, [2]), (4, [2]), (5, [2]), (6, [2]), (7, [2]), (8, [2]), (9, [2]), (10, [2]),
   (11, [2]), (12, [0]), (13, [2]), (100, [2]), (1000, [2]), (1011, [2]), (1012, [2]), (1013, [2]),
   (1100, [2]), (1101, [2]), (1102, [2]), (1103, [2]), (1104, [2]), (1105, [2]), (1106, [2]),
   (1107, [2]), (1200, [2]), (1201, [2]), (1202, [2]), (1203, [2]), (1204, [2]), (1300, [2]),
   (1301, [2]), (1302, [2]), (9900, [2])]

/-- `etcdserverpb.RangeStreamResponse` (`rpc.proto`, proto3): 1 `range_response` (optional
etcdserverpb.RangeResponse). -/
def EtcdPb.rangeStreamRespSchema : FieldSchema := [(1, [2])]

/-- `authpb.User` (`auth.proto`, proto3): 1 `name` (optional bytes), 2 `password` (optional bytes),
3 `roles` (repeated string), 4 `options` (optional authpb.UserAddOptions). -/
def EtcdPb.authUserSchema : FieldSchema := [(1, [2]), (2, [2]), (3, [2]), (4, [2])]

/-- `authpb.Role` (`auth.proto`, proto3): 1 `name` (optional bytes), 2 `keyPermission` (repeated
authpb.Permission). -/
def EtcdPb.authRoleSchema : FieldSchema := [(1, [2]), (2, [2])]

-- END etc/gen-pbschema.py

end EtcdGrove
end Perennial
