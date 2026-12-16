# pinA reg: shared interpretation of grpc's message registries (etcd-grove#94 batch A, 2026-12-16)

Convention G-6 (`/shared/tmp/ps2/pinA/helper-brief.md`; coordinator-E #94 7761141087, 7763783123): a sealed
opaque `c` is read, in every witness of every axiom naming it, as one definition `c.interp` with `c`'s binders.
This branch gives grpc's four message registries (`Proof/google_golang_org/grpc/InvGrpcBase.lean`:
`grpcReqModelOf`, `grpcRepModelOf`; `InvGrpcStream.lean`: `streamReqModelOf`, `streamRepModelOf`) their
interpretations, one per environment, and a witness for every axiom naming them.

## Meaning

A registry is one model per Go type and role: the record (`ProtoMsgT`/`StreamMsgT`) that a server and its clients
agree on for that type's messages (`GrpcMethod.reqReg`/`repReg`). `etc/ModelParamCheck.lean`'s rule 3 allows one
registration per (registry, Go type), so the registrations of a registry are the graph of a partial function, and
`c.interp` is that function: each registered Go type to its registered record, `none` for every other type (and
the empty table at an `hlc` other than `HasLC.hasLC`, the instance every registration is stated at). No Go type is
registered twice in one registry (checked over every registration axiom of every tree, 2026-12-16): no conflict.

## Main tree: `Proof/google_golang_org/grpc/RegistryInterp.lean`

Defs tier; imports the eight registration modules; loaded in run group 14 (Net, 159 roots) through
`Proof/go_etcd_io/etcd/client/v3/Results.lean` (a root of that group, linking tier: `public import` added). No other
run group loads a main-tree registration (import closures of every group of `etc/proof_roots.py lean_runs()`), and
no group loads both this module and QuePaxa's table (group 18 does not reach `client/v3/Results`).

| registry | Go type (file:line) | record | axiom (witness: `<axiom>_witness`) |
|---|---|---|---|
| `grpcReqModelOf` | `etcdserverpb.AuthUserAddRequest` (`api/etcdserverpb/rpc.pb.go:4657`) | `pbAuthUserAddRequestT` | `pbAuthUserAddRequestT_reg` |
| | `AuthUserGrantRoleRequest` (`:4877`) | `pbAuthUserGrantRoleRequestT` | `pbAuthUserGrantRoleRequestT_reg` |
| | `AuthRoleAddRequest` (`:4983`) | `pbAuthRoleAddRequestT` | `pbAuthRoleAddRequestT_reg` |
| | `AuthRoleGrantPermissionRequest` (`:5188`) | `pbAuthRoleGrantPermissionRequestT` | `pbAuthRoleGrantPermissionRequestT_reg` |
| | `AuthEnableRequest` (`:4497`) | `pbAuthEnableRequestT` | `pbAuthEnableRequestT_reg` |
| | `AuthenticateRequest` (`:4605`) | `pbAuthenticateRequestT` | `pbAuthenticateRequestT_reg` |
| | `PutRequest` (`:766`) | `pbPutRequestT` | `pbPutRequestT_reg` |
| | `RangeRequest` (`:523`) | `pbRangeRequestT` | `pbRangeRequestT_reg` |
| | `DeleteRangeRequest` (`:913`) | `pbDeleteRangeRequestT` | `pbDeleteRangeRequestT_reg` |
| | `CompactionRequest` (`:1594`) | `pbCompactionRequestT` | `pbCompactionRequestT_reg` |
| | `LeaseGrantRequest` (`:2431`) | `pbLeaseGrantRequestT` | `pbLeaseGrantRequestT_reg` |
| | `LeaseRevokeRequest` (`:2555`) | `pbLeaseRevokeRequestT` | `pbLeaseRevokeRequestT_reg` |
| | `LeaseTimeToLiveRequest` (`:2893`) | `pbLeaseTimeToLiveRequestT` | `pbLeaseTimeToLiveRequestT_reg` |
| | `LeaseLeasesRequest` (`:3027`) | `pbLeaseLeasesRequestT` | `pbLeaseLeasesRequestT_reg` |
| | `TxnRequest` (`:1462`) | `pbTxnRequestT` | `pbTxnRequestT_reg` |
| | `wrapperspb.StringValue` (protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`) | `pbStringValueT` | `pbStringValueT_reqReg` |
| `grpcRepModelOf` | `AuthUserAddResponse` (`:5504`) | `pbAuthUserAddResponseT` | `pbAuthUserAddResponseT_reg` |
| | `AuthUserGrantRoleResponse` (`:5688`) | `pbAuthUserGrantRoleResponseT` | `pbAuthUserGrantRoleResponseT_reg` |
| | `AuthRoleAddResponse` (`:5776`) | `pbAuthRoleAddResponseT` | `pbAuthRoleAddResponseT_reg` |
| | `AuthRoleGrantPermissionResponse` (`:6020`) | `pbAuthRoleGrantPermissionResponseT` | `pbAuthRoleGrantPermissionResponseT_reg` |
| | `AuthEnableResponse` (`:5302`) | `pbAuthEnableResponseT` | `pbAuthEnableResponseT_reg` |
| | `AuthenticateResponse` (`:5451`) | `pbAuthenticateResponseT` | `pbAuthenticateResponseT_reg` |
| | `RangeResponse` (`:692`) | `pbRangeResponseT` | `pbRangeResponseT_reg` |
| | `PutResponse` (`:860`) | `pbPutResponseT` | `pbPutResponseT_reg` |
| | `DeleteRangeResponse` (`:981`) | `pbDeleteRangeResponseT` | `pbDeleteRangeResponseT_reg` |
| | `TxnResponse` (`:1529`) | `pbTxnResponseT`, when `client.v3.Assumptions` holds | `pbTxnResponseT_reg` |
| | `CompactionResponse` (`:1650`) | `pbCompactionResponseT` | `pbCompactionResponseT_reg` |
| | `LeaseGrantResponse` (`:2485`) | `pbLeaseGrantResponseT` | `pbLeaseGrantResponseT_reg` |
| | `LeaseRevokeResponse` (`:2600`) | `pbLeaseRevokeResponseT` | `pbLeaseRevokeResponseT_reg` |
| | `LeaseTimeToLiveResponse` (`:2947`) | `pbLeaseTimeToLiveResponseT` | `pbLeaseTimeToLiveResponseT_reg` |
| | `LeaseLeasesResponse` (`:3107`) | `pbLeaseLeasesResponseT` | `pbLeaseLeasesResponseT_reg` |
| | `wrapperspb.StringValue` (`wrappers.pb.go:459`) | `pbStringValueRT` | `pbStringValueRT_repReg` |
| `streamReqModelOf` | `wrapperspb.StringValue` | `pbStringValueST` | `pbStringValueST_reqReg` |
| | `WatchRequest` (`:2010`) | `v3rpc.pbWatchRequestT` | `v3rpc.pbWatchRequestT_reg` |
| | `LeaseKeepAliveRequest` (`:2786`) | `pbLeaseKeepAliveRequestT` | `pbLeaseKeepAliveRequestT_reg` |
| `streamRepModelOf` | `wrapperspb.StringValue` | `pbStringValueST` | `pbStringValueST_repReg` |
| | `WatchResponse` (`:2313`) | `v3rpc.pbWatchResponseT` | `v3rpc.pbWatchResponseT_reg` |
| | `LeaseKeepAliveResponse` (`:2831`) | `pbLeaseKeepAliveResponseT` | `pbLeaseKeepAliveResponseT_reg` |

(etcd: the fork's `api/etcdserverpb/rpc.pb.go` at the `etcd` pin of `etc/goose.py`, 3196456127; all names in
namespace `Perennial.EtcdGrove`.) The record of `TxnResponse` is stated under the client package's `Assumptions`
(its definition uses them), so its entry is `if hA : client.v3.Assumptions then some (pbTxnResponseT (package_sem
:= hA)) else none` (classical); its axiom takes the class, and the witness discharges the test with it.

The stream registries have no pin-baseline rows; their tables are given anyway (cheap, and every axiom naming a
registry then has a witness under one table).

Proofs: each witness unfolds the table, rewrites each Go type to its `Named` literal (`X.ty.eq_1`) and decides
the name comparisons (`simp (config := { decide := true })`, kernel-checked `Decidable` on `GoString` byte lists;
no `native_decide`/`bv_decide`). Each witness takes exactly its axiom's classes: only `pbTxnRequestT_reg` and
`pbTxnResponseT_reg` take `client.v3.Assumptions` (an axiom keeps only the section classes it uses).

## QuePaxa: `QuePaxa/Proof/raxos/replica/src/PerTypeConsensus.lean`

`consensusReqModel`/`consensusRepModel` renamed to `Perennial.EtcdGrove.grpcReqModelOf.interp` /
`grpcRepModelOf.interp` (declared with `_root_`, same binders and bodies), docstrings with the Go types
(`examples/dsverify/quepaxa/replica/src/consensus.pb.go`: `ProposerMessage` :23, `DecideRequest` :173, `Decisions`
:267; `RecorderResponse` :102, `DecideResponse` :220, `Empty` :314). The six witnesses
(`Perennial.raxos.msg.pb{ProposerMessage,DecideRequest,Decisions}T_reqReg_witness`,
`pb{RecorderResponse,DecideResponse,Empty}T_repReg_witness`) are unchanged but for the name. Run group 18 loads only
these six registrations.

## Checked (VM, 2026-12-16)

- `lake build` of `RegistryInterp`, `PerTypeConsensus`, `client.v3.Results`: green.
- `etc/PinCheck.lean` (this branch's, without G-6) on the 38 main axioms (env: `RegistryInterp`) and the 6 QuePaxa
  ones (env: `PerTypeConsensus`), with the witness search forced on and `--witness-any-opaque`: every axiom's
  witness found and valid, substitution exactly `[c := @c.interp]`, no extra classes, axioms within Lean's three.
  Without `--witness-any-opaque` each is rejected only by the val-only rule ("replaces opaques that are not function
  bodies"), which G-6 lifts.
- `etc/tier-check.py --check`, `etc/api-check.py etc/api/*.txt --check`, `etc/bounds-check.py --check`,
  `etc/copy-part.py --check`, `etc/gen-raft-tla.py --check`: ok. `etc/model-param-check.py` not run (needs every
  root built); it walks axioms and `sorry`-theorems only, and this branch adds neither.

## Rows expected to clear

The 18 QuePaxa `dyn-cb` rows of `etc/pin-baseline.txt` (`raxos.msg.pb*T_{req,rep}Reg` `.Error`/`.Get`/`.Put`),
once the gate accepts G-6. The main-tree registrations have no rows; they are witnessed so that the unit rule holds
in group 14.

## Axioms reaching the registries only through definitions (not witnessed; the gate lists them)

No other axiom names a registry in its statement (every tree scanned). The registries occur in definitions that
specs and axioms are written in: `GrpcMethod` (its `reqReg`/`repReg` fields), `grpcInvokerOk`, `grpcServesEnt`,
`grpcRepliesBounded`, `grpcStreamerOk`, `streamIcOk`, `srvStreamInterceptorOk`/`WOk`, `etcdInterceptorOk`/`OkM`,
`etcdTyOf`/`etcdTys`, and the spec abbrevs `etcdConn.Invoke{,Md,MdE}.spec`, `etcdNewStream.spec`,
`grpc.ClientConn.NewStreamNoIc.spec`.

## Findings

None false. No Go type registered twice in a registry.
