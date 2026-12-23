#!/usr/bin/env python3
"""Generate the trusted protobuf schemas of `Proof/google_golang_org/protobuf/proto/PbSchema.lean`
from the registered descriptors (`models/pbdesc`, the one descriptor source: the dump pbgen reads).

The schemas (`FieldSchema`, `UfWire.lean`: each declared field number with the wire types
protobuf-go's decoder takes for it) and `pbSchemaOf` (which Go type has which schema) are written
between the file's two marker lines (`-- BEGIN etc/gen-pbschema.py` ... `-- END etc/gen-pbschema.py`);
the rest of the file (its header, the lemmas `pbSchemaOf_*`, the `PbGoType` instances) is
hand-written. Never edit the region by hand: change `TYPES` below (which message types get a
schema, under which Lean name) and rerun.

What is derived, per field of each type's descriptor (as `examples/pbschema/descriptor_test.go`'s
`wireTypes`, which reads protobuf-go v1.36.12's coders: `internal/impl/codec_tables.go`'s
`fieldCoder`, the consumers of `internal/impl/codec_gen.go`): its number, and the wire types its
decoder takes: a varint kind (`bool`, `enum`, `int32`, `sint32`, `uint32`, `int64`, `sint64`,
`uint64`) 0, `fixed64`/`sfixed64`/`double` 1, `fixed32`/`sfixed32`/`float` 5, `string`/`bytes`/a
message 2, a group 3; a map field 2; a repeated field of a scalar kind (not 2 or 3) both its own
wire type and 2 (packed or not: protobuf-go's slice consumers take both, e.g. `consumeUint64Slice`).
Fields are listed by increasing number. Every message type a listed type's fields reach must be
listed too (else `pbSchemaOf` would give it `[]`): the script refuses a dump where one is not.

    etc/gen-pbschema.py            rewrite the region (runs `go run` in examples/, GOWORK=off)
    etc/gen-pbschema.py --check    write nothing; exit 1 if the region differs
    etc/gen-pbschema.py --target raft|etcd|wrapperspb   only that target (`PbSchema.lean`,
                                   `PbSchemaEtcd.lean` or `wrapperspb/PbSchema.lean`)
    etc/gen-pbschema.py --print-dump        print the dumps instead: one JSON object, a target's name
                                            to its pbdesc dump (`--target`: that one only)
    etc/gen-pbschema.py --dump F   read saved dumps instead of running Go: `--print-dump`'s object (each
                                   target selected reads its own entry), or one raw pbdesc dump (JSON)
                                   with `--target` naming the one target it is for

The dump runs in the examples' Go module (`examples/go.mod`: the etcd and raft pins, `models.lab`
by a `replace`), with Go `etc/goose.py`'s `GO_TOOLCHAIN` (`$GOTOOLCHAIN` overrides). The RaftNoAx
copy of the file is `etc/copy-part.py`'s: rerun it after a change.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
TARGET = "Proof/google_golang_org/protobuf/proto/PbSchema.lean"
BEGIN = "-- BEGIN etc/gen-pbschema.py"
END = "-- END etc/gen-pbschema.py"

# The message types with a schema: (protobuf full name, Go root "import/path.GoType", Lean name),
# in the order of the file. The Lean expression of a Go type is its translation's name with the
# namespace the file opens (`OPEN`) stripped.
TYPES = [
    ("raftpb.Entry", "go.etcd.io/raft/v3/raftpb.Entry", "entrySchema"),
    ("raftpb.Message", "go.etcd.io/raft/v3/raftpb.Message", "msgSchema"),
    ("raftpb.Snapshot", "go.etcd.io/raft/v3/raftpb.Snapshot", "snapSchema"),
    ("raftpb.SnapshotMetadata", "go.etcd.io/raft/v3/raftpb.SnapshotMetadata", "metaSchema"),
    ("raftpb.ConfState", "go.etcd.io/raft/v3/raftpb.ConfState", "csSchema"),
    ("raftpb.HardState", "go.etcd.io/raft/v3/raftpb.HardState", "hsSchema"),
    ("raftpb.ConfChange", "go.etcd.io/raft/v3/raftpb.ConfChange", "ccSchema"),
    ("raftpb.ConfChangeSingle", "go.etcd.io/raft/v3/raftpb.ConfChangeSingle", "ccsSchema"),
    ("raftpb.ConfChangeV2", "go.etcd.io/raft/v3/raftpb.ConfChangeV2", "cc2Schema"),
    ("walpb.Record", "go.etcd.io/etcd/server/v3/storage/wal/walpb.Record", "WalEnc.recSchema"),
    ("walpb.Snapshot", "go.etcd.io/etcd/server/v3/storage/wal/walpb.Snapshot", "WalEnc.walSnapSchema"),
]
OPEN = "go_etcd_io.raft.v3."

# (#37 S4.1, 2026-12-03) etcd's gRPC message types: their schemas only (no `pbSchemaOf` arm: `pbSchemaOf`
# would have to import their packages' translations, which every raft module importing `PbSchema.lean`
# would then load; `pbMsg` of these types claims `ufWire []`, the weakest, and their wire contents state
# validity at these schemas themselves), in a file of their own, between the same marker lines.
# (protobuf full name, Go root, Lean name), as TYPES.
TARGET_ETCD = "Proof/google_golang_org/protobuf/proto/PbSchemaEtcd.lean"
TYPES_ETCD = [
    ("etcdserverpb.ResponseHeader", "go.etcd.io/etcd/api/v3/etcdserverpb.ResponseHeader", "EtcdPb.respHeaderSchema"),
    ("etcdserverpb.PutRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.PutRequest", "EtcdPb.putReqSchema"),
    ("etcdserverpb.PutResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.PutResponse", "EtcdPb.putRespSchema"),
    ("mvccpb.KeyValue", "go.etcd.io/etcd/api/v3/mvccpb.KeyValue", "EtcdPb.kvSchema"),
    # (#37 S4.3 batch A)
    ("etcdserverpb.CompactionRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.CompactionRequest", "EtcdPb.compactReqSchema"),
    ("etcdserverpb.CompactionResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.CompactionResponse", "EtcdPb.compactRespSchema"),
    ("etcdserverpb.LeaseGrantRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseGrantRequest", "EtcdPb.leaseGrantReqSchema"),
    ("etcdserverpb.LeaseGrantResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseGrantResponse", "EtcdPb.leaseGrantRespSchema"),
    ("etcdserverpb.LeaseRevokeRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseRevokeRequest", "EtcdPb.leaseRevokeReqSchema"),
    ("etcdserverpb.LeaseRevokeResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseRevokeResponse", "EtcdPb.leaseRevokeRespSchema"),
    # (lease timing S5, #90: the fork's `lease-fix2`, InternalRaftRequest's `lease_primary`)
    ("etcdserverpb.LeasePrimaryRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.LeasePrimaryRequest", "EtcdPb.leasePrimaryReqSchema"),
    ("etcdserverpb.DeleteRangeRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.DeleteRangeRequest", "EtcdPb.delRangeReqSchema"),
    ("etcdserverpb.RangeRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.RangeRequest", "EtcdPb.rangeReqSchema"),
    ("etcdserverpb.DeleteRangeResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.DeleteRangeResponse", "EtcdPb.delRangeRespSchema"),
    ("etcdserverpb.RangeResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.RangeResponse", "EtcdPb.rangeRespSchema"),
    # (#37 S4.3 batch C: oneofs, recursion, watch)
    ("etcdserverpb.Compare", "go.etcd.io/etcd/api/v3/etcdserverpb.Compare", "EtcdPb.cmpSchema"),
    ("etcdserverpb.RequestOp", "go.etcd.io/etcd/api/v3/etcdserverpb.RequestOp", "EtcdPb.reqOpSchema"),
    ("etcdserverpb.ResponseOp", "go.etcd.io/etcd/api/v3/etcdserverpb.ResponseOp", "EtcdPb.respOpSchema"),
    ("etcdserverpb.TxnRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.TxnRequest", "EtcdPb.txnReqSchema"),
    ("etcdserverpb.TxnResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.TxnResponse", "EtcdPb.txnRespSchema"),
    ("etcdserverpb.WatchCreateRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.WatchCreateRequest", "EtcdPb.watchCreateReqSchema"),
    ("etcdserverpb.WatchCancelRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.WatchCancelRequest", "EtcdPb.watchCancelReqSchema"),
    ("etcdserverpb.WatchProgressRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.WatchProgressRequest", "EtcdPb.watchProgressReqSchema"),
    ("etcdserverpb.WatchRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.WatchRequest", "EtcdPb.watchReqSchema"),
    ("etcdserverpb.WatchResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.WatchResponse", "EtcdPb.watchRespSchema"),
    ("mvccpb.Event", "go.etcd.io/etcd/api/v3/mvccpb.Event", "EtcdPb.eventSchema"),
    # (#37 S4.3 batch B)
    ("etcdserverpb.LeaseTimeToLiveRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseTimeToLiveRequest", "EtcdPb.leaseTTLReqSchema"),
    ("etcdserverpb.LeaseKeepAliveRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseKeepAliveRequest", "EtcdPb.leaseKeepAliveReqSchema"),
    ("etcdserverpb.LeaseKeepAliveResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseKeepAliveResponse", "EtcdPb.leaseKeepAliveRespSchema"),
    ("etcdserverpb.AuthUserAddResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserAddResponse", "EtcdPb.authUserAddRespSchema"),
    ("etcdserverpb.AuthRoleAddResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleAddResponse", "EtcdPb.authRoleAddRespSchema"),
    # (#37 S4.3 batch D)
    ("etcdserverpb.LeaseLeasesRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseLeasesRequest", "EtcdPb.leaseLeasesReqSchema"),
    ("etcdserverpb.LeaseStatus", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseStatus", "EtcdPb.leaseStatusSchema"),
    ("etcdserverpb.LeaseLeasesResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseLeasesResponse", "EtcdPb.leaseLeasesRespSchema"),
    ("etcdserverpb.AuthenticateRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthenticateRequest", "EtcdPb.authenticateReqSchema"),
    ("etcdserverpb.AuthenticateResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthenticateResponse", "EtcdPb.authenticateRespSchema"),
    ("etcdserverpb.AuthRoleAddRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleAddRequest", "EtcdPb.authRoleAddReqSchema"),
    ("etcdserverpb.AuthUserGetRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserGetRequest", "EtcdPb.authUserGetReqSchema"),
    ("etcdserverpb.AuthUserDeleteRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserDeleteRequest", "EtcdPb.authUserDeleteReqSchema"),
    ("etcdserverpb.AuthRoleGetRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleGetRequest", "EtcdPb.authRoleGetReqSchema"),
    ("etcdserverpb.AuthRoleDeleteRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleDeleteRequest", "EtcdPb.authRoleDeleteReqSchema"),
    ("etcdserverpb.AuthUserGrantRoleRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserGrantRoleRequest", "EtcdPb.authUserGrantRoleReqSchema"),
    ("etcdserverpb.AuthUserRevokeRoleRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserRevokeRoleRequest", "EtcdPb.authUserRevokeRoleReqSchema"),
    ("etcdserverpb.AuthUserChangePasswordRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserChangePasswordRequest", "EtcdPb.authUserChangePasswordReqSchema"),
    ("etcdserverpb.AuthEnableRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthEnableRequest", "EtcdPb.authEnableReqSchema"),
    ("etcdserverpb.AuthEnableResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthEnableResponse", "EtcdPb.authEnableRespSchema"),
    ("etcdserverpb.AuthDisableResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthDisableResponse", "EtcdPb.authDisableRespSchema"),
    ("etcdserverpb.AuthUserDeleteResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserDeleteResponse", "EtcdPb.authUserDeleteRespSchema"),
    ("etcdserverpb.AuthUserChangePasswordResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserChangePasswordResponse", "EtcdPb.authUserChangePasswordRespSchema"),
    ("etcdserverpb.AuthUserGrantRoleResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserGrantRoleResponse", "EtcdPb.authUserGrantRoleRespSchema"),
    ("etcdserverpb.AuthUserRevokeRoleResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserRevokeRoleResponse", "EtcdPb.authUserRevokeRoleRespSchema"),
    ("etcdserverpb.AuthRoleDeleteResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleDeleteResponse", "EtcdPb.authRoleDeleteRespSchema"),
    ("etcdserverpb.AuthRoleGrantPermissionResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleGrantPermissionResponse", "EtcdPb.authRoleGrantPermissionRespSchema"),
    ("etcdserverpb.AuthRoleRevokePermissionResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleRevokePermissionResponse", "EtcdPb.authRoleRevokePermissionRespSchema"),
    ("etcdserverpb.LeaseCheckpointResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseCheckpointResponse", "EtcdPb.leaseCheckpointRespSchema"),
    # (#37 S4.3 batch F)
    ("etcdserverpb.LeaseTimeToLiveResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseTimeToLiveResponse", "EtcdPb.leaseTTLRespSchema"),
    ("authpb.UserAddOptions", "go.etcd.io/etcd/api/v3/authpb.UserAddOptions", "EtcdPb.userAddOptsSchema"),
    ("etcdserverpb.AuthUserAddRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserAddRequest", "EtcdPb.authUserAddReqSchema"),
    # (#37 S4.3 batch I) the Maintenance service's messages
    ("etcdserverpb.AlarmRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AlarmRequest", "EtcdPb.alarmReqSchema"),
    ("etcdserverpb.AlarmMember", "go.etcd.io/etcd/api/v3/etcdserverpb.AlarmMember", "EtcdPb.alarmMemSchema"),
    ("etcdserverpb.AlarmResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AlarmResponse", "EtcdPb.alarmRespSchema"),
    ("etcdserverpb.StatusRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.StatusRequest", "EtcdPb.statusReqSchema"),
    ("etcdserverpb.DowngradeInfo", "go.etcd.io/etcd/api/v3/etcdserverpb.DowngradeInfo", "EtcdPb.downgradeInfoSchema"),
    ("etcdserverpb.StatusResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.StatusResponse", "EtcdPb.statusRespSchema"),
    ("etcdserverpb.DefragmentRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.DefragmentRequest", "EtcdPb.defragReqSchema"),
    ("etcdserverpb.DefragmentResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.DefragmentResponse", "EtcdPb.defragRespSchema"),
    ("etcdserverpb.HashRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.HashRequest", "EtcdPb.hashReqSchema"),
    ("etcdserverpb.HashResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.HashResponse", "EtcdPb.hashRespSchema"),
    ("etcdserverpb.HashKVRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.HashKVRequest", "EtcdPb.hashKVReqSchema"),
    ("etcdserverpb.HashKVResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.HashKVResponse", "EtcdPb.hashKVRespSchema"),
    ("etcdserverpb.MoveLeaderRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.MoveLeaderRequest", "EtcdPb.moveLeaderReqSchema"),
    ("etcdserverpb.MoveLeaderResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.MoveLeaderResponse", "EtcdPb.moveLeaderRespSchema"),
    ("etcdserverpb.SnapshotRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.SnapshotRequest", "EtcdPb.snapshotReqSchema"),
    ("etcdserverpb.SnapshotResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.SnapshotResponse", "EtcdPb.snapshotRespSchema"),
    ("etcdserverpb.DowngradeRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.DowngradeRequest", "EtcdPb.downgradeReqSchema"),
    ("etcdserverpb.DowngradeResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.DowngradeResponse", "EtcdPb.downgradeRespSchema"),
    # (#37 S4.3 batch F, 2026-12-04) the lease HTTP handler's carriers (leasepb)
    ("leasepb.LeaseInternalRequest", "go.etcd.io/etcd/server/v3/lease/leasepb.LeaseInternalRequest", "EtcdPb.leaseInternalReqSchema"),
    ("leasepb.LeaseInternalResponse", "go.etcd.io/etcd/server/v3/lease/leasepb.LeaseInternalResponse", "EtcdPb.leaseInternalRespSchema"),
    # (#37 S4.3 batch H, 2026-12-04) the remaining Auth and the Cluster (Member) types
    ("etcdserverpb.AuthDisableRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthDisableRequest", "EtcdPb.authDisableReqSchema"),
    ("etcdserverpb.AuthStatusRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthStatusRequest", "EtcdPb.authStatusReqSchema"),
    ("etcdserverpb.AuthUserListRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserListRequest", "EtcdPb.authUserListReqSchema"),
    ("etcdserverpb.AuthRoleListRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleListRequest", "EtcdPb.authRoleListReqSchema"),
    ("authpb.Permission", "go.etcd.io/etcd/api/v3/authpb.Permission", "EtcdPb.permSchema"),
    ("etcdserverpb.MemberRemoveRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberRemoveRequest", "EtcdPb.memberRemoveReqSchema"),
    ("etcdserverpb.MemberPromoteRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberPromoteRequest", "EtcdPb.memberPromoteReqSchema"),
    ("etcdserverpb.MemberListRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberListRequest", "EtcdPb.memberListReqSchema"),
    ("etcdserverpb.AuthStatusResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthStatusResponse", "EtcdPb.authStatusRespSchema"),
    ("etcdserverpb.AuthUserGetResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserGetResponse", "EtcdPb.authUserGetRespSchema"),
    ("etcdserverpb.AuthUserListResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthUserListResponse", "EtcdPb.authUserListRespSchema"),
    ("etcdserverpb.AuthRoleListResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleListResponse", "EtcdPb.authRoleListRespSchema"),
    ("etcdserverpb.Member", "go.etcd.io/etcd/api/v3/etcdserverpb.Member", "EtcdPb.memberSchema"),
    ("etcdserverpb.MemberAddRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberAddRequest", "EtcdPb.memberAddReqSchema"),
    ("etcdserverpb.MemberUpdateRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberUpdateRequest", "EtcdPb.memberUpdReqSchema"),
    ("etcdserverpb.MemberRemoveResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberRemoveResponse", "EtcdPb.memberRemoveRespSchema"),
    ("etcdserverpb.MemberUpdateResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberUpdateResponse", "EtcdPb.memberUpdRespSchema"),
    ("etcdserverpb.MemberListResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberListResponse", "EtcdPb.memberListRespSchema"),
    ("etcdserverpb.MemberPromoteResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberPromoteResponse", "EtcdPb.memberPromoteRespSchema"),
    ("etcdserverpb.MemberAddResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.MemberAddResponse", "EtcdPb.memberAddRespSchema"),
    ("etcdserverpb.AuthRoleRevokePermissionRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleRevokePermissionRequest", "EtcdPb.authRoleRevokePermissionReqSchema"),
    ("etcdserverpb.AuthRoleGetResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleGetResponse", "EtcdPb.authRoleGetRespSchema"),
    ("etcdserverpb.AuthRoleGrantPermissionRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.AuthRoleGrantPermissionRequest", "EtcdPb.authRoleGrantPermissionReqSchema"),
    # (#37 IRR step 1, 2026-12-04) InternalRaftRequest and its leaves (membershippb's three and Attributes)
    ("etcdserverpb.RequestHeader", "go.etcd.io/etcd/api/v3/etcdserverpb.RequestHeader", "EtcdPb.reqHeaderSchema"),
    ("etcdserverpb.InternalAuthenticateRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.InternalAuthenticateRequest", "EtcdPb.internalAuthReqSchema"),
    ("etcdserverpb.LeaseCheckpoint", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseCheckpoint", "EtcdPb.leaseCheckpointSchema"),
    ("etcdserverpb.LeaseCheckpointRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.LeaseCheckpointRequest", "EtcdPb.leaseCheckpointReqSchema"),
    ("etcdserverpb.DowngradeVersionTestRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.DowngradeVersionTestRequest", "EtcdPb.downgradeVersionTestReqSchema"),
    ("membershippb.Attributes", "go.etcd.io/etcd/api/v3/membershippb.Attributes", "EtcdPb.attrsSchema"),
    ("membershippb.ClusterVersionSetRequest", "go.etcd.io/etcd/api/v3/membershippb.ClusterVersionSetRequest", "EtcdPb.clusterVersionSetReqSchema"),
    ("membershippb.ClusterMemberAttrSetRequest", "go.etcd.io/etcd/api/v3/membershippb.ClusterMemberAttrSetRequest", "EtcdPb.clusterMemberAttrSetReqSchema"),
    ("membershippb.DowngradeInfoSetRequest", "go.etcd.io/etcd/api/v3/membershippb.DowngradeInfoSetRequest", "EtcdPb.downgradeInfoSetReqSchema"),
    ("etcdserverpb.InternalRaftRequest", "go.etcd.io/etcd/api/v3/etcdserverpb.InternalRaftRequest", "EtcdPb.irrSchema"),
    # (#101 item 7, 2026-12-21) the streamed range's reply (`KV/RangeStream`)
    ("etcdserverpb.RangeStreamResponse", "go.etcd.io/etcd/api/v3/etcdserverpb.RangeStreamResponse", "EtcdPb.rangeStreamRespSchema"),
    # (#91 landing B2, 2026-12-23) the auth backend's stored records
    ("authpb.User", "go.etcd.io/etcd/api/v3/authpb.User", "EtcdPb.authUserSchema"),
    ("authpb.Role", "go.etcd.io/etcd/api/v3/authpb.Role", "EtcdPb.authRoleSchema"),
]

# (#37 S4.3, 2026-12-04) protobuf's own well-known `wrapperspb` types: their schemas only (as TYPES_ETCD's, no
# `pbSchemaOf` arm), in a file of their own in the package's proof directory (a google type has no place
# among etcd's). (protobuf full name, Go root, Lean name), as TYPES.
TARGET_WRAPPERSPB = "Proof/google_golang_org/protobuf/types/known/wrapperspb/PbSchema.lean"
TYPES_WRAPPERSPB = [
    ("google.protobuf.StringValue", "google.golang.org/protobuf/types/known/wrapperspb.StringValue",
     "WrappersPb.strValSchema"),
]

# The targets: name -> (file, types, whether it writes `pbSchemaOf`).
TARGETS = {"raft": (TARGET, TYPES, True), "etcd": (TARGET_ETCD, TYPES_ETCD, False),
           "wrapperspb": (TARGET_WRAPPERSPB, TYPES_WRAPPERSPB, False)}

VARINT = {"bool", "enum", "int32", "sint32", "uint32", "int64", "sint64", "uint64"}
FIXED64 = {"fixed64", "sfixed64", "double"}
FIXED32 = {"fixed32", "sfixed32", "float"}
LEN = {"string", "bytes", "message"}


class GenError(Exception):
    pass


def wire_types(f):
    k = f["kind"]
    if k in VARINT:
        wt = 0
    elif k in FIXED64:
        wt = 1
    elif k in FIXED32:
        wt = 5
    elif k in LEN:
        wt = 2
    elif k == "group":
        wt = 3
    else:
        raise GenError(f"field {f['name']}: unknown kind {k!r}")
    if f["is_map"]:
        return [2]
    if f["cardinality"] == "repeated" and wt not in (2, 3):
        return [wt, 2]
    return [wt]


def lean_go_type(g):
    """The Lean name of a Go type's `.ty` (`go.etcd.io/raft/v3/raftpb` `Entry` ->
    `raftpb.Entry.ty`, the file opening `go_etcd_io.raft.v3`)."""
    path = g["pkg"]
    first, *rest = path.split("/")
    full = ".".join([first.replace(".", "_").replace("-", "_")] + [p.replace(".", "_").replace("-", "_") for p in rest])
    full += "." + g["name"] + ".ty"
    return full[len(OPEN):] if full.startswith(OPEN) else full


def field_doc(f):
    card = f["cardinality"]
    kind = f["kind"]
    if kind == "message" and f.get("message"):
        kind = f["message"]
    elif kind == "enum" and f.get("enum"):
        kind = f"enum {f['enum']}"
    extra = ""
    if card == "repeated" and f["kind"] not in ("string", "bytes", "message", "group"):
        extra = ", packed" if f["packed"] else ", unpacked"
    if f.get("oneof") and not f.get("synthetic_oneof"):
        extra += f", oneof {f['oneof']}"
    return f"{f['number']} `{f['name']}` ({card} {kind}{extra})"


def render(dump, TYPES=TYPES, dispatch=True):
    msgs = {m["full_name"]: m for m in dump["messages"]}
    names = {t[0] for t in TYPES}
    for fn, _, _ in TYPES:
        if fn not in msgs:
            raise GenError(f"{fn}: not in the descriptor dump")
    for m in dump["messages"]:
        if m["full_name"] not in names:
            raise GenError(f"{m['full_name']}: reached by a listed type's field, but has no schema "
                           "in TYPES (pbSchemaOf would give it [])")
    out = [BEGIN + " (from the registered descriptors, models/pbdesc: do not edit, rerun it)", ""]
    for fn, root, lean in TYPES:
        m = msgs[fn]
        if m["go"] is None:
            raise GenError(f"{fn}: no registered Go type")
        if m["go"]["pkg"] + "." + m["go"]["name"] != root:
            raise GenError(f"{fn}: its Go type is {m['go']['pkg']}.{m['go']['name']}, TYPES says {root}")
        fs = sorted(m["fields"], key=lambda f: f["number"])
        nums = [f["number"] for f in fs]
        if len(set(nums)) != len(nums):
            raise GenError(f"{fn}: a field number twice")
        sch = ", ".join(f"({f['number']}, [{', '.join(str(w) for w in wire_types(f))}])" for f in fs)
        doc = f"/-- `{fn}` (`{m['file']}`, {m['syntax']}): " + (", ".join(field_doc(f) for f in fs) or "no fields") + ". -/"
        out.append(wrap_doc(doc))
        out.append(wrap_def(f"def {lean} : FieldSchema := [{sch}]"))
        out.append("")
    if not dispatch:
        out.append(END)
        return "\n".join(out) + "\n"
    out.append("section schemas")
    out.append("variable [GooseExts] [GoGlobalContext]")
    out.append("")
    out.append("/-- **The schema of a message type** (see the file header): "
               + ", ".join(f"`{fn}`'s" for fn, _, _ in TYPES) + "; `[]` for every other type. -/")
    out[-1] = wrap_doc(out[-1])
    out.append("def pbSchemaOf (ty : go.GoType) : FieldSchema :=")
    out.append("  open Classical in")
    for i, (fn, _, lean) in enumerate(TYPES):
        kw = "if" if i == 0 else "else if"
        out.append(f"  {kw} ty = {lean_go_type(msgs[fn]['go'])} then {lean}")
    out.append("  else []")
    out.append("")
    out.append(END)
    return "\n".join(out) + "\n"


def wrap(text, indent="", width=100):
    """Greedy word wrap at `width`, continuation lines indented by `indent`."""
    lines, cur = [], ""
    for w in text.split(" "):
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = indent + w
        else:
            cur = cur + " " + w if cur else w
    lines.append(cur)
    return "\n".join(lines)


def wrap_doc(doc):
    return wrap(doc)


def wrap_def(d):
    """`def X : FieldSchema := [...]`, the list on the next lines, broken between pairs, when it
    does not fit (as the hand-written `msgSchema` was)."""
    if len(d) <= 100:
        return d
    head, body = d.split(" := ", 1)
    items = re.findall(r"\(\d+, \[[0-9, ]*\]\)", body)
    lines, cur = [], "  ["
    for i, it in enumerate(items):
        piece = it + ("]" if i == len(items) - 1 else ",")
        if len(cur) + (1 if cur.strip() not in ("[", "") else 0) + len(piece) > 100:
            lines.append(cur)
            cur = "   " + piece
        else:
            cur = cur + piece if cur.endswith("[") else cur + " " + piece
    lines.append(cur)
    return head + " :=\n" + "\n".join(lines)


def go_toolchain():
    m = re.search(r'^GO_TOOLCHAIN = "([^"]+)"', open(os.path.join(ROOT, "etc", "goose.py")).read(), re.M)
    if not m:
        raise GenError("no GO_TOOLCHAIN in etc/goose.py")
    return os.environ.get("GOTOOLCHAIN", m.group(1))


def derive(TYPES=TYPES):
    """pbdesc's dump of TYPES' roots, run in the examples' Go module."""
    mod = os.path.join(ROOT, "examples")
    tmp = tempfile.mkdtemp(prefix="_pbschemadump", dir=mod)
    try:
        pkgs = sorted({r.rsplit(".", 1)[0] for _, r, _ in TYPES})
        with open(os.path.join(tmp, "main.go"), "w") as fh:
            fh.write("package main\n\nimport (\n\t\"models.lab/pbdesc\"\n")
            for p in pkgs:
                fh.write(f"\t_ \"{p}\"\n")
            fh.write(")\n\nfunc main() { pbdesc.Main() }\n")
        env = dict(os.environ, GOWORK="off", GOTOOLCHAIN=go_toolchain(),
                   PATH="/usr/local/go/bin:" + os.path.expanduser("~/go/bin") + ":" + os.environ.get("PATH", ""))
        r = subprocess.run(["go", "run", "./" + os.path.basename(tmp)] + [r for _, r, _ in TYPES],
                           cwd=mod, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            raise GenError(f"the descriptor dump failed (go run in {mod}):\n{r.stderr}")
        return json.loads(r.stdout)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def splice(cur, region, TARGET=TARGET):
    lines = cur.split("\n")
    b = [i for i, l in enumerate(lines) if l.startswith(BEGIN)]
    e = [i for i, l in enumerate(lines) if l.startswith(END)]
    if len(b) != 1 or len(e) != 1 or b[0] > e[0]:
        raise GenError(f"{TARGET}: expected one `{BEGIN}` line before one `{END}` line")
    return "\n".join(lines[:b[0]]) + "\n" + region + "\n".join(lines[e[0] + 1:])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--dump")
    ap.add_argument("--print-dump", action="store_true")
    ap.add_argument("--target", choices=sorted(TARGETS))
    a = ap.parse_args()
    names = [a.target] if a.target else list(TARGETS)
    saved = None
    if a.dump:
        saved = json.load(open(a.dump))
        if not (isinstance(saved, dict) and "messages" not in saved and set(saved) <= set(TARGETS)):
            # one raw pbdesc dump: for one target only (the other's types are not in it)
            if not a.target:
                print("gen-pbschema: FAILED: --dump of one raw pbdesc dump needs --target (or give "
                      "--print-dump's object, one dump per target)", file=sys.stderr)
                return 1
            saved = {a.target: saved}
    rc = 0
    printed = {}
    for name in names:
        target, types, dispatch = TARGETS[name]
        try:
            if saved is not None:
                if name not in saved:
                    raise GenError(f"--dump {a.dump}: no dump for target {name}")
                dump = saved[name]
            else:
                dump = derive(types)
            if a.print_dump:
                printed[name] = dump
                continue
            region = render(dump, types, dispatch)
            path = os.path.join(ROOT, target)
            cur = open(path, encoding="utf-8").read()
            new = splice(cur, region, target)
        except GenError as e:
            print(f"gen-pbschema: FAILED: {e}", file=sys.stderr)
            rc = 1
            continue
        if new == cur:
            print(f"gen-pbschema: ok ({len(types)} schemas of {target} agree with their descriptors)")
            continue
        if a.check:
            print(f"gen-pbschema: FAILED: {target} differs from the descriptors' schemas (rerun etc/gen-pbschema.py)")
            rc = 1
            continue
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(new)
        print(f"gen-pbschema: wrote {target}")
    if a.print_dump and rc == 0:
        json.dump(printed, sys.stdout, indent=1)
        print()
    return rc


if __name__ == "__main__":
    sys.exit(main())
