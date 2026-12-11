# Lease timing S5 stage B: the moved axiom fingerprints, per axiom (#90)

What this is: for each axiom whose deep fingerprint (`etc/tcb-report.py`) differs between `lean` at
`265051f5ec` and `lease-s5b/2026-12-06` at `bbc67cc59f`, the categories of the changed or new constants it
reaches, and which of the flagged definitions it reaches (`apply.lpOk`, `kvDepInv`, `lease.lessorPoolBody`,
...). It is the list the combined `axiom` review (coordinator-E, #90 7510790394) and the land request map to
reviews; committed so both use the same list.

How it was computed (on the build VM): `.lake/tcb.json` of both revisions (lean's from the VM worktree at
`265051f5ec`, after a full build and `etc/tcb-report.py --check`); for each axiom present in both with a
different `dfp`, the constants its type reaches (`/tmp/s5b-fpwhy.py`: definitions unfolded as the TCB report
does), intersected with the constants whose hash changed or that are new, and each one put in a category by name
(`/tmp/s5b-fpcat.py`; the categories: `pin/IRR claim fields`, `lpOk`, `lessor pools/levels`, `claim tie`,
`kvInv/kvDepInv/deposits/promises`, `client Txn view / txn.Commit arm D`, `clock`, else `other apply/server
defs`). The counts are numbers of constants. Format: `axiom | category count; ... | reaches: flagged defs`.

## Per axiom (68)

```
EtcdServer.leaseTimeToLive.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 66; clock 7; kvInv/kvDepInv/deposits/promises 23; lessor pools/levels 30; lpOk 1; other apply/server defs 11; pin/IRR claim fields 182 | reaches: apply.lpOk,kvDepInv,lease.lessorPoolBody
EtcdServer.monitorClusterVersions.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 17; clock 2; kvInv/kvDepInv/deposits/promises 29; lessor pools/levels 4; other apply/server defs 6; pin/IRR claim fields 143 | reaches: kvDepInv
EtcdServer.monitorStorageVersion.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 43; clock 2; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 4; other apply/server defs 5; pin/IRR claim fields 142 | reaches: kvDepInv
EtcdServer.rangeStream.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 66; clock 7; kvInv/kvDepInv/deposits/promises 23; lessor pools/levels 28; lpOk 1; other apply/server defs 11; pin/IRR claim fields 177 | reaches: apply.lpOk,kvDepInv,lease.lessorPoolBody
NewRaftLoggerZap.wp_proof | pin/IRR claim fields 6 | reaches: -
auth.NewAuthStore.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 23; pin/IRR claim fields 1 | reaches: -
bootstrap.wp_proofOne | claim tie (claim, mask, backend ok-flag, AEnv) 41; pin/IRR claim fields 12 | reaches: -
bootstrap.wp_proofRestart | claim tie (claim, mask, backend ok-flag, AEnv) 51; kvInv/kvDepInv/deposits/promises 2; other apply/server defs 1; pin/IRR claim fields 110 | reaches: -
bootstrap.wp_proofUnserved | claim tie (claim, mask, backend ok-flag, AEnv) 41; pin/IRR claim fields 12 | reaches: -
bootstrap.wp_proof_dist | claim tie (claim, mask, backend ok-flag, AEnv) 41; pin/IRR claim fields 12 | reaches: -
etcd_dist.NewPeerHandler_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 69; clock 7; kvInv/kvDepInv/deposits/promises 23; lessor pools/levels 29; lpOk 1; other apply/server defs 11; pin/IRR claim fields 177 | reaches: apply.lpOk,kvDepInv,lease.lessorPoolBody
etcd_dist.RequestProgress_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.Serve_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 70; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 28; lessor pools/levels 30; lpOk 1; other apply/server defs 14; pin/IRR claim fields 194 | reaches: client.etcdTxnSpecVLW,apply.lpOk,kvDepInv,lease.lessorPoolBody
etcd_dist.Watch_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Auth_AuthEnable_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Auth_RoleAdd_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Auth_UserAdd_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Auth_UserGrantRole_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.KV_DeleteOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.KV_GetOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.KV_PutOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Lease_GrantOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Lease_LeasesOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Lease_RevokeOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.New_user_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.Txn_CommitOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_dist.authd.WatchOn_dist.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 36; client Txn view / txn.Commit arm D 9; clock 7; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 27; other apply/server defs 4; pin/IRR claim fields 188 | reaches: client.etcdTxnSpecVLW,kvDepInv,lease.lessorPoolBody
etcd_noRefusal | claim tie (claim, mask, backend ok-flag, AEnv) 17; clock 2; kvInv/kvDepInv/deposits/promises 21; lessor pools/levels 4; other apply/server defs 5; pin/IRR claim fields 136 | reaches: kvDepInv
leasehttp.RenewHTTP.wp_proof | pin/IRR claim fields 4 | reaches: -
pbAuthEnableRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthEnableResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthRoleAddRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthRoleAddResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthRoleGrantPermissionRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthRoleGrantPermissionResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthUserAddRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthUserAddResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthUserGrantRoleRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthUserGrantRoleResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthenticateRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbAuthenticateResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbCompactionRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbCompactionResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbDeleteRangeRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbDeleteRangeResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseGrantRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseGrantResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseKeepAliveRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseKeepAliveResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseLeasesRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseLeasesResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseRevokeRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseRevokeResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseTimeToLiveRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbLeaseTimeToLiveResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbPutRequestT_reg | pin/IRR claim fields 2 | reaches: -
pbPutResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbRangeResponseT_reg | pin/IRR claim fields 2 | reaches: -
pbTxnRequestT_reg | pin/IRR claim fields 7 | reaches: -
pbTxnResponseT_reg | pin/IRR claim fields 7 | reaches: -
proto.MarshalIRR.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 1; pin/IRR claim fields 82 | reaches: -
storage.NewBackendQuota.wp_proof | pin/IRR claim fields 3 | reaches: -
txn.WarnOfExpensiveRequest.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 1; pin/IRR claim fields 83 | reaches: -
txn.WarnOfFailedRequest.wp_proof | claim tie (claim, mask, backend ok-flag, AEnv) 1; pin/IRR claim fields 83 | reaches: -
v3rpc.logUnaryRequestStats.wp_proof | pin/IRR claim fields 6 | reaches: -
v3rpc.pbWatchResponseT_reg | pin/IRR claim fields 2 | reaches: -
```

## Grouped by the same changed/new constant sets (48 groups)

The full lists of changed and new constants per group are too long to keep here (144 lines, up to 6.8k
characters each); the groups' members:

```
== GROUP of 17 axioms: etcd_dist.RequestProgress_dist.wp_proof, etcd_dist.Watch_dist.wp_proof, etcd_dist.authd.Auth_AuthEnable_dist.wp_proof, etcd_dist.authd.Auth_RoleAdd_dist.wp_proof, etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proof, etcd_dist.authd.Auth_UserAdd_dist.wp_proof, etcd_dist.authd.Auth_UserGrantRole_dist.wp_proof, etcd_dist.authd.KV_DeleteOn_dist.wp_proof, etcd_dist.authd.KV_GetOn_dist.wp_proof, etcd_dist.authd.KV_PutOn_dist.wp_proof, etcd_dist.authd.Lease_GrantOn_dist.wp_proof, etcd_dist.authd.Lease_LeasesOn_dist.wp_proof, etcd_dist.authd.Lease_RevokeOn_dist.wp_proof, etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof, etcd_dist.authd.New_user_dist.wp_proof, etcd_dist.authd.Txn_CommitOn_dist.wp_proof, etcd_dist.authd.WatchOn_dist.wp_proof
== GROUP of 3 axioms: bootstrap.wp_proofOne, bootstrap.wp_proofUnserved, bootstrap.wp_proof_dist
== GROUP of 2 axioms: NewRaftLoggerZap.wp_proof, v3rpc.logUnaryRequestStats.wp_proof
== GROUP of 2 axioms: txn.WarnOfExpensiveRequest.wp_proof, txn.WarnOfFailedRequest.wp_proof
== GROUP of 1 axioms: EtcdServer.leaseTimeToLive.wp_proof
== GROUP of 1 axioms: EtcdServer.monitorClusterVersions.wp_proof
== GROUP of 1 axioms: EtcdServer.monitorStorageVersion.wp_proof
== GROUP of 1 axioms: EtcdServer.rangeStream.wp_proof
== GROUP of 1 axioms: auth.NewAuthStore.wp_proof
== GROUP of 1 axioms: bootstrap.wp_proofRestart
== GROUP of 1 axioms: etcd_dist.NewPeerHandler_dist.wp_proof
== GROUP of 1 axioms: etcd_dist.Serve_dist.wp_proof
== GROUP of 1 axioms: etcd_noRefusal
== GROUP of 1 axioms: leasehttp.RenewHTTP.wp_proof
== GROUP of 1 axioms: pbAuthEnableRequestT_reg
== GROUP of 1 axioms: pbAuthEnableResponseT_reg
== GROUP of 1 axioms: pbAuthRoleAddRequestT_reg
== GROUP of 1 axioms: pbAuthRoleAddResponseT_reg
== GROUP of 1 axioms: pbAuthRoleGrantPermissionRequestT_reg
== GROUP of 1 axioms: pbAuthRoleGrantPermissionResponseT_reg
== GROUP of 1 axioms: pbAuthUserAddRequestT_reg
== GROUP of 1 axioms: pbAuthUserAddResponseT_reg
== GROUP of 1 axioms: pbAuthUserGrantRoleRequestT_reg
== GROUP of 1 axioms: pbAuthUserGrantRoleResponseT_reg
== GROUP of 1 axioms: pbAuthenticateRequestT_reg
== GROUP of 1 axioms: pbAuthenticateResponseT_reg
== GROUP of 1 axioms: pbCompactionRequestT_reg
== GROUP of 1 axioms: pbCompactionResponseT_reg
== GROUP of 1 axioms: pbDeleteRangeRequestT_reg
== GROUP of 1 axioms: pbDeleteRangeResponseT_reg
== GROUP of 1 axioms: pbLeaseGrantRequestT_reg
== GROUP of 1 axioms: pbLeaseGrantResponseT_reg
== GROUP of 1 axioms: pbLeaseKeepAliveRequestT_reg
== GROUP of 1 axioms: pbLeaseKeepAliveResponseT_reg
== GROUP of 1 axioms: pbLeaseLeasesRequestT_reg
== GROUP of 1 axioms: pbLeaseLeasesResponseT_reg
== GROUP of 1 axioms: pbLeaseRevokeRequestT_reg
== GROUP of 1 axioms: pbLeaseRevokeResponseT_reg
== GROUP of 1 axioms: pbLeaseTimeToLiveRequestT_reg
== GROUP of 1 axioms: pbLeaseTimeToLiveResponseT_reg
== GROUP of 1 axioms: pbPutRequestT_reg
== GROUP of 1 axioms: pbPutResponseT_reg
== GROUP of 1 axioms: pbRangeResponseT_reg
== GROUP of 1 axioms: pbTxnRequestT_reg
== GROUP of 1 axioms: pbTxnResponseT_reg
== GROUP of 1 axioms: proto.MarshalIRR.wp_proof
== GROUP of 1 axioms: storage.NewBackendQuota.wp_proof
== GROUP of 1 axioms: v3rpc.pbWatchResponseT_reg
```
