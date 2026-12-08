# dsv-hraft: hashicorp/raft from dsverify-lab's hraft-4 (#48)

The plan is `/shared/tmp/ps2/hraft/PLAN.md`, agreed on mit-pdos/etcd-grove#48 by coordinator-E
(comment 7225501351). Its stages are:

- S0: the translation;
- S1: the kit over net/rpc;
- S2/S3: the port of the lab's proof;
- S4: the transport;
- S5/S6: the server machine, linearizability and `hraft_nocrash_robust`;
- S7+: crash and restart.

## Status

**S0 (2026-11-27, branch `hraft-s0/2026-11-27`): done.** The fork is in-tree. It is translated into
the part `Dsverify/` by project `dsv-hraft` (`etc/dsv/hraft.py`), and its two packages' initializers
are generated and proved (`etc/gen-init.py`). There is no proof of any function yet, no `Link` and
no tcb collection (P5 added both: `etc/tcb-collections/dsv-hraft.txt`).

The trust added is none:

- no goose `[[skip]]` or names-only entry (there is no `Dsverify/Code/github_com/hashicorp/**.toml`);
- no `TrustedCode`, axiom, `sorry` or `HYP_INITS`.

**S1 (2026-11-27, branch `hraft-s1/2026-11-27`): the kit and the statement, no proof** ("The kit" and
"The statement" below). The trust it adds, for coordinator-E's approval before it lands (#48): the
codec input `examples/hraftnet/rpc.toml` (rpcgen unchanged: its generated codec accepts the kit's types
without a refusal) and the statement's premises (the package-assumption classes and `DistDeploy`); no
goose `[[skip]]` or names-only entry, no `TrustedCode`, axiom, `sorry` or `HYP_INITS`.

**P1-P3 (2026-11-27): the lab's specs and defs ported** ("Port of the lab proof" below); still no proof of a
function, no axiom, `sorry` or premise.

**S4 (2026-11-27, branch `hraft-s4/2026-11-27`): the transport's proof, in progress.** First the two
program changes coordinator-E approved for it (#48 7228496199; "The kit's changes for the transport
proof" below), for the next packet to Upamanyu.
Batch 2: the pure layer (`copyBytes`, `toHeader`/`fromHeader`, the 16 conversions, the size check's 7
bounds), over `Proof/.../hraftnet/rpctransport/Wire.lean`. Batch 3: `Conn` (`NewConn`, `get`, `drop`, `Call`
over Net's `DialTimeout`, `rpc_register`, `NewClient`, `Client.Go`, `Close`, `time.After`;
`rpctransport/Conn.lean`), with kit change 3. Left: the codec laws (the generated codec's encodings and
decodings of the wire structs: stated as `CodecLaws` in `rpctransport/CodecLaws.lean`, round trips over
the pure encodings of `WireEnc.lean`, to prove of the generated codec), the transport's methods and `New`
(over the service spec `raftSvc` of `rpctransport/Facts.lean`: the lab's message facts over wire values),
the receiver
(`RaftRPC`, `deliver`), the pipeline, and the link.

**S4b (2026-11-27, branch `hraft-s4b/2026-11-27`): the transport's methods, receiver and pipeline proved.**
Vocabulary `rpctransport/Trans.lean`: server `i`'s transport (`isTrans t γ snapP i W C`, persistent: its
address, its consumer channel `isRpcChan γ snapP i`, its peers, each raft address `a` a `Conn` to a net/rpc
server whose `RaftRPC` service is `raftSvc γ snapP a` (`peerOk`), the heartbeat handler under the mutex
(`hbInv`: nil or `hbHandler γ i`), the registered codec `C` and `⌜CodecLaws C⌝`, S4c's laws, so every
result is parametric in them); the receiver `isRcv`; `errStr` (the `errors.New` errors the transport makes:
`errOk`, `errNoFmt`); the pipeline's `futQ`/`isPip` (the lab's `PipeBase`). `WireLen.lean`: a request
whose `*BoundN` is at most `MaxRequest` has an encoding that fits `maxFrameN`. `Ents.lean`: raft's
read-only `logPtr`s as wire contents and back. Proved (specs and proofs, over the real code): `New`,
`Receiver`, `send` (`Conn.Call` at the peer), `Consumer`, `LocalAddr`, `EncodePeer`, `DecodePeer`,
`SetHeartbeatHandler`, the five calls (conversion, size check, `send` with the codec laws, the response
facts rebuilt from `raftSvc`'s), `isHeartbeat`, `deliver` (the handler on a fresh goroutine,
`wp_fork_rtok`), the five `RaftRPC` methods (the lab's message predicates rebuilt from `raftSvc`'s wire
facts; their specs are what S4c's `methodOk` takes), the four `appendFuture` methods, `pipeline.run`,
`AppendEntries`, `Consumer`, `Close` and `AppendEntriesPipeline` (the lab's inproc proofs, ported).
`rpctransport/IsTransport.lean`: `Transport_isTransport`, from the method specs (hypotheses, as a proof's
callees), `isPkgInit ∗ isTrans t … ⊢ ∃ ch, isTransport ⟨*Transport, #t⟩ γ snapP i ch`. Kit change 4
(below, approved). Not linked yet (the kit's `Link`, S5). No axiom, `sorry` or premise.

**S4c (2026-11-27, branch `hraft-s4c/2026-11-27`): the kit's generated codec proved.** In
`Dsverify/Proof/github_com/hashicorp/raft/examples/hraftnet/`: `CodecDefs.lean` (hand-written: the codec spec
`hraftCodec`, the generated `rpcEncode`/`rpcDecode`/`rpcReceiver`'s WPs, so `encOk`/`decOk`/`rcvOk` hold by
definition; the pure decoders of every wire type and their round trips on `WireEnc.lean`'s encodings, under
`< 2 ^ 64`; the requests' encodings injective, `encAEReq_inj`, ...), `CodecPrim.lean` (hand-written, craq's: the
basic types' encoders and decoders, `rpcPutU64`, `rpcGetU64`, `rpcGetTag`, `rpcPutTag`, `rpcErrDecode`), and,
generated by `etc/dsv/tools/hraft-codec.py` from `rpc_gen.go`'s structs (`--check` in the gates): `CodecEnc.lean`
(the struct encoders: each field's `if rpcSent` joined after it with `wp_join`, so a proof is linear in its fields,
where craq's split into `2^n` cases), `CodecDec.lean` (`Header`, `Entry` and the slices of bytes and entries
decoded on any bytes, as craq's; the ten messages decoded on their encodings, each field joined), `CodecLawsProof.lean`
(through `rpcEncode`'s and `rpcDecode`'s type switches: `encLaw`/`decLaw` of all ten messages, so
`hraftCodecLaws : CodecLaws hraftCodec`, the sender's, and the receiver's reverse laws) and `CodecRcv.lean` (the
receiver: `rpcMeth.spec`, what the server needs of a `RaftRPC` method; `methodOk` of the five methods and `raftRcv`:
`rpcReceiver` on a `*RaftRPC` meets `rcvrIs hraftCodec _ S "RaftRPC" false`, `Server.Register`'s premise, given
`RaftRcvLaws`). `CodecRcvSvc.lean`: `raftRcv_raftSvc`, the same for `raftSvc γ snapP i` from S4b's five
`RaftRPC.*.spec` (hypotheses). `Register.lean` (spec and proof): `hraftnet.Register` gives `codecSet hraftCodec`
over `SetCodec`. The length bounds of the size check are S4b's `rpctransport/WireLen.lean`. Not linked yet (the
kit's `Link`, S5: pass `hraftCodecLaws` for S4b's `CodecLaws C`, `raftRcv_raftSvc` for the registration). No axiom,
`sorry` or premise.

**The closed theorem (2026-11-28, branch `hraft-top/2026-11-28`): `hraft_nocrash_robust` proved**
("The top level" below), as approved, unchanged. Its `#print axioms`: Lean's three and Net/'s interim
axioms `net.rpc.wp_initialize'` and `net.http.wp_initialize'` (the machines' boots run net/rpc's
initializer, which runs net/http's; craq's and gryff's rest on them too); no axiom, `sorry` or premise
of the kit's own.

**S5 (2026-11-27, branch `hraft-s5/2026-11-27`): the server machine, the clients, write linearizability,
in progress** ("S5" below). Batch 1: the state machine (`service.Store`) and raft's FSM contract for it,
with the linearization frontier; batch 2: the API service's methods but `Read` and `Status`; batch 3
(branch `hraft-s5b/2026-11-28`): `New`, the API's service spec and receiver, the clients' state and `linStep`.
The API service's codec (branch `hraft-s5b-codec/2026-11-28`): `CodecApi.lean`, generated by
`etc/dsv/tools/hraft-codec.py` (its `SVC_STRUCTS`, `API_METHS`, checked against `rpc_gen.go` and
`rpc_model_gen.go`): the encoders and decoders of the seven `service` structs (`rpc_gen.go` t37-t49),
`enc_X`/`dec_X : encLaw/decLaw hraftCodec service.X.ty xOwn encX` for each (`ApiWire.lean`'s records),
`apiMeth.spec`, `ApiRcvLaws` and `apiRcv`: `rpcReceiver` on a `*service.API` meets
`rcvrIs hraftCodec _ S "API" false`, from the nine methods' obligations. `ApiCodecDefs.lean` (hand-written):
the arguments' pure decoders and `encAdminArgs_inj`, `encApplyArgs_inj`, `encReadArgs_inj`. No axiom,
`sorry` or premise.

## Provenance

| | |
|---|---|
| Go | `examples/dsverify/hraft/` (Go module `github.com/hashicorp/raft`, MPL-2.0 `LICENSE` kept), copied from dsverify-lab `examples/hraft/fork/raft` at lab `c39f136`: the verification fork at commit `02f88d5` (branch `hr-stage4`), on hashicorp/raft v1.8.0 `0f543c0`. The fork's history is the lab's `examples/hraft/history/fork-raft.bundle`. |
| lab proof | dsverify-lab `examples/hraft/proof/` at `241f27e` (tag `final`, Perennial `4c8617a9`), not yet ported |

## Go changes against the lab fork `02f88d5`

1. **The in-process harness is removed:** `examples/{inproc,recorder,kvmodel,hr3}`. Porcupine is dropped
   from `go.mod`, along with its `replace`. `go.mod` gets a provenance comment.
2. **`examples/snapstore/reader.go`: inproc's `Reader`, `NewReader`, `ReadAll` and `copyBytes` move into
   `snapstore`.** `Store.Open` returned `inproc.NewReader(...)`. The code is unchanged apart from the
   package; S1's transport can use `snapstore.ReadAll`/`NewReader`. The lab's proofs of them
   (`examples/inproc/{NewReader,Reader__Read,Reader__Close,ReadAll}.lean`) move to `snapstore`'s
   namespace in the port.
3. **The goose select-send bug (lab D16/D22; mit-pdos/perennial#713), fixed in goose.** goose translated
   a `select` send case's value without converting it to the channel's element type (Perennial
   `goose/goose.go`'s `selectStmt`, `ctx.expr(c.Value)`). The fork converted explicitly at all five such
   sends (`raft.go`'s `case r.fsmMutateCh <- interface{}(...)`, lab D16), and the transport's pipeline at
   its send on a `chan raft.AppendFuture` (lab D22). With the fix (Perennial `72e8ecc4b`, the pin since
   `c01dcf33b`: `exprIntoType` as `sendStmt`) the six explicit conversions are gone: the translation is
   the same (only the pipeline's doc comment changed).

4. **Two `fmt.Errorf` sites format explicitly** (coordinator-E for Upamanyu, #48 comment 7227641440): error text
   differs; proof-driven; no behaviour change beyond the message. Perennial's `fmt` model is stuck on `%v` of a struct
   or a pointer with no `String()`/`Error()` (`printValue`, which needs reflection).
   - `checkConfiguration` (`configuration.go`): its three messages that showed a `Configuration` or a `Server` under
     `%v` ("empty ID in configuration", "empty address in configuration", "need at least one voter in
     configuration") pass `%s` of the new `formatConfiguration`/`formatServer`, which write `{[{Suffrage ID Address}
     ...]}` and `{Suffrage ID Address}` with `+` and `ServerSuffrage.String()`: the text `%v` wrote, byte for byte.
     Test: `fmtsites_test.go`'s `TestCheckConfigurationMessage` compares each message with `fmt.Sprintf` of the
     original format.
   - `leaderLoop` (`raft.go`): "cannot find replication state for %v" of `id`, a `*ServerID`, printed the pointer's
     address; it is `%s` of `*id` (non-nil there: the line above reads `replState[*id]`), the ID it pointed to. Test:
     `TestLeaderLoopTransferMessage` (a one-server cluster over a stub transport; a transfer to an unknown ID reports
     "cannot find replication state for nosuch"; it fails on the old code with `0x...`).

The fork's other comments citing `verify/notes/decisions.md` (D17 in `replication.go`, D33 in
`api.go`) refer to the lab's `examples/hraft/proof/notes/decisions.md`.

## Translation

- Project `dsv-hraft`: `local=examples/dsverify/hraft`, `root=Dsverify`, lean root
  `github.com/hashicorp/raft=Dsverify`, packages `.` and `./examples/snapstore`, owned
  `github_com/hashicorp`. S1 adds the kit's packages and Net's roots (craq's list).
- Modules:
  - `Dsverify.Code.github_com.hashicorp.raft`, which re-exports `.chunk0`..`.chunk3`;
  - `Dsverify.GeneratedProof.github_com.hashicorp.raft` (`.chunk1`..`.chunk6`);
  - `Dsverify.{Code,GeneratedProof}.github_com.hashicorp.raft.examples.snapstore`.

  The namespace is `Perennial.github_com.hashicorp.raft` (`.examples.snapstore`), as the lab's.
- Diff against the lab's `HrVerify/Code` with `HrVerify` replaced by `Dsverify`:
  - `raft.lean` and chunks 1–3 are identical;
  - `chunk0` differs only where goose now inlines imported constants (`time.Millisecond`/`time.Second`
    become `#(W64 1000000)`/`#(W64 1000000000)`, 9 places: `DefaultConfig`, `ValidateConfig`,
    `snapshotName`). This is BUMP.md's "goose inlines imported constants": the lab proofs that
    `unfold`/`simp` those constants need fixing;
  - `snapstore` differs by the reader move.

## Package facts and initializers

`Dsverify/Proof/github_com/hashicorp/raft{,/examples/snapstore}/Base.lean` hold the facts; the `Init.lean`
files are generated (`etc/gen-init.py`, configured by `etc/dsv/hraft.py`'s `special`), never edited by hand.

- **raft** (since P3): the lab's `pkgGlobals`, statement unchanged: the error variables hold pairwise distinct
  errors, each `errors.newVar` of its message (`errVals`, `isRaftErr`); the three stable-store keys hold
  read-only bytes; `nextObserverID` is in an invariant. Its proof is the lab's `initialize.lean`, moved into
  `hraft.py`'s `raft_cfg` (the generated steps) and `InitLemmas.lean` (its lemmas: `exclS` keeps three quarters
  of each new `errorString`'s field, so the variables' values are distinct, `exclS_nodup`; `wp_New_excl` also
  returns the persistent quarter, which Perennial's `errors.newVar` now holds).
- **snapstore**: the lab's `isInit` (its two `errors.newVar`s, named), from its `errors.New` variables, as craq's.

## Port of the lab proof (S2/S3)

The port is step by step (`/shared/tmp/ps2/hraft/PLAN.md`, section 2; the drift catalogue
`/shared/tmp/ps2/hraft/DRIFT.md`); every ported file starts with its lab path.

- **P1/P2** (`bc8f931ab5`): `proto/`, `gprot/`, `Threads/` (QTok re-proved over leveled thread tokens).
- **P3** (branch `hraft-p3/2026-11-27`): every spec (`Dsverify/Spec/github_com/hashicorp/raft/`, 171 files:
  the lab's but `initialize`; `examples/snapstore/`: 9 of the lab's, and the 5 of the readers that moved from
  inproc, `NewReader`, `Reader.Read`, `Reader.Close`, `ReadAll`, `copyBytes`, now snapstore's) and the defs
  modules (`EncodingLemmas`, `iface/`, `core/`, `leader/`, `handlers/`, `main/`, `DeferRespond`, the top-level
  `*Base`, `Repl*`, `Snap*`). Statements unchanged. Fixes: channel AUs are `|NC=…` now (`iapply
  ncfupd_of_fupd` before an `iinv`), and `lowMask_8`'s `bv_decide` is a kernel proof. The lab's `KitStd.Spec.io.Copy`
  becomes `Spec/io/Copy.lean` in the main tree (no general `io.Copy` spec existed), still to prove over
  Perennial's `io.Copy` body (P4). Not ported (the dropped harness): `inproc` (but its readers), `recorder`,
  `kvmodel`, porcupine, `hr3`, `Goal`, `DsvStatement`.
- **P4** (done): the 185 code-proof files, in four independent groups (`/shared/tmp/ps2/hraft/P4-SPLIT.md`).
  Two lab axioms are to be proved there: `fmt.wp_Errorf_tnErr` (`FmtErrorf.lean`) and `io.Copy`'s.
  - **Group C** (branch `hraft-p4c/2026-11-27`): layers 3-5 (21 files). `Raft__installSnapshot` takes
    `io.Copy.spec` and `io.Copy_Discard.spec` as callee hypotheses, as for raft's own callees (the lab used
    `KitStd.Axiom.io.Copy` directly). **`Spec/io/Copy.lean` is not provable as stated** over Perennial's
    `io.Copy`/`copyBuffer`: (1) a reader of dynamic type `*io.LimitedReader` is not a `WriterTo`, so the spec
    admits it, and then `copyBuffer` loads `l.N`, which `io.streamReader` does not own: the spec needs a
    premise `ts ≠ go.PointerType LimitedReader.ty` (installSnapshot's reader, `*countingReader`, meets it);
    (2) `copyBuffer` compares the reader's error with `io.EOF`, which the model steps only for an error
    whose pointer-typed value is a location (`io.ptrTyped`, as `io.errAt` carries it): `io.streamReader`'s
    `err` needs it; (3) `io.Copy_Discard.spec`'s `w` is any value `Discard` holds: Perennial's `io` fact
    (`io.isInit`, `"#HDiscard"`) says only that `Discard` holds some fixed `Writer`, not `discard{}`, and
    says nothing of `blackHolePool`, which `discard.ReadFrom` takes its buffer from: proving it needs that
    fact strengthened in Perennial (its initializer stores `discard{}`; mechanical). **Settled** (branch
    `hraft-iocopy/2026-11-27`, ledger 2026-11-27): the spec takes (1) and (2) (`io.streamReader`'s post has
    `io.ptrTyped err`; `InstallBase`'s `eof_ptrTyped` gives it for `streamReaderOk`'s `nil`/`io.EOF`), and
    `streamReader`/`streamWriter` are in `streamReaderOk`'s WP form over the resolved call (`methods ty m v`);
    for (3) Perennial `148615524` translates `discard.ReadFrom` and its `io.isInit` gains `"#HDiscardV"`
    (`discard{}`) and `"#HblackHolePool"` (proved). Proved in `Proof/io/Copy.lean`: `io.Copy.wp_proof`, and
    `io.Copy_Discard.wp_proof wp_Get wp_Put` (callees `sync.Pool.Get.spec`/`Put.spec`, Perennial's
    `sync.Pool.wp_Get`/`wp_Put`): P5's `Link.lean` passes these, no axiom.
- **P5** (branch `hraft-p5/2026-11-27`): the Links, `Dsverify/Proof/github_com/hashicorp/raft/Link.lean` and
  `.../raft/examples/snapstore/Link.lean`, generated by dsverify-lab's link generator ported as
  `etc/dsv/tools/hraft-link.py` (modes `etc/gen-link.py --hraft`/`--hraft-snapstore`, so `etc/gates.sh` checks
  them as every generated Link). Every `wp_proof` is applied to its callees' results: raft's and snapstore's
  own, Perennial's (`bytes`, `errors`, `fmt`, `strconv`, `strings`, `sync`, `sync/atomic`, `time` Links) and
  `FmtErrorf`'s theorem for the one `spec_<v>` variant a proof takes (`fmt.wp_Errorf_tnErr`; the generator
  refuses an axiom there). The results are `Perennial.EtcdGrove.raft.<…>.wp_<f>` and
  `Perennial.EtcdGrove.snapstore.<…>.wp_<f>` (`etc/proof_roots.py`: every Link's results are under
  `Perennial.EtcdGrove`; the package's qualifier first, as `etc/verified-code.py` reads a result). Trust base: collection
  `etc/tcb-collections/dsv-hraft.txt` (none of this repository's axioms or `sorry`s). All 188 proofs are linked:
  `Raft.installSnapshot`'s `io.Copy.spec`/`io.Copy_Discard.spec` (`Spec/io/Copy.lean`) by `Proof/io/Copy.lean`
  (branch `hraft-iocopy`), `Copy_Discard`'s over Perennial's `sync.Pool.wp_Get`/`wp_Put`; until then that cone
  (`installSnapshot`, `processRPC`, `runFollower`, `runCandidate`, `leaderLoop`, `runLeader`, `run`, `NewRaft`)
  was left out (the generator's `PENDING`, now empty).

## The kit (S1)

`examples/dsverify/hraft/examples/hraftnet` (Go; translated, packages listed in `etc/dsv/hraft.py`):

- **`rpctransport`**: a `raft.Transport` and `raft.WithPreVote` over net/rpc, generic (no kit constant):
  `New(local, peers, timeout)`. Per peer a `Conn`: one `*rpc.Client` (`net.DialTimeout` and
  `rpc.NewClient`, under the peer's mutex), dropped after a failed or late call so that the next call
  dials again. A call is `Client.Go` into a fresh wire reply and a `select` on its `Done` and
  `time.After`; the reply is converted into raft's response only after it came, so a late reply never
  reaches raft's memory. Wire structs are flat (`Header`, `Entry`, `AppendReq`, ...; rpcgen refuses
  embedded fields, `[]*Log` and `time.Time`; `Log.AppendedAt` is not sent: raft never reads a received
  one). Errors travel as `Failed`/`Err` in the reply; the methods return nil. The receiving side
  (`RaftRPC`): a heartbeat (upstream NetworkTransport's test) to raft's heartbeat handler on a
  goroutine of its own, the connection's waiting for its answer (S4: behavior-preserving), anything else on the consumer channel, then the wait on `RespChan`
  (buffered, so raft never blocks on an abandoned answer). A request whose wire-size bound exceeds `MaxRequest` (1 GiB, the model's frame) is refused with an error and retried by raft (S4: liveness only). The pipeline is inproc's (one goroutine,
  in-order calls; its select send converted explicitly until goose did, mit-pdos/perennial#713).
  InstallSnapshot reads the snapshot (`snapstore.ReadAll`) and sends its bytes in the request; the
  receiver hands raft `snapstore.NewReader` over them.
- **`service`**: the FSM, hr3's one-register `store` (a command is its kind, an 8-byte operation id,
  the value; a command too short to hold the id is a get: the FSM never fails on a command; it is a
  `raft.ConfigurationStore` that ignores the configurations, as hr3's in `Main`), and the API
  (`API`, net/rpc): `Apply` (status done / no effect: `ErrNotLeader`, `ErrEnqueueTimeout`,
  `ErrLeadershipTransferInProgress` / unknown), `Read` (after a `Barrier`; or hr3's way 2: a barrier of
  the current term, `VerifyLeader`, the term unchanged), `AddVoter`, `AddNonvoter`, `DemoteVoter`,
  `RemoveServer`, `LeadershipTransfer` (to raft's pick or a given server), `Snapshot`, `Status`
  (`State`, `LeaderWithID`, `GetConfiguration`'s counts). Each waits for its raft future at most
  `FutureMs` (hr3's `waitFuture`).
- **`hraftnet`**: the machines. `Server(id)`: waits for `n0` from the orchestrator (`awaitConf`, the
  craq/vr pattern), `raftConfig` (hr3's: upstream's test timeouts, `ShutdownOnRemove` off, random
  snapshot threshold, trailing logs and `MaxAppendEntries`), `raft.ValidateConfig` (an invalid one
  returns), in-memory stores and snapstore, `BootstrapCluster` if `id <= n0`, `NewRaft`, the two
  receivers on one `rpc.NewServer` accepting on `ServerAddrs()[id-1]`. `Client(c)`: `remote.ServeClient`
  whose operation tries the servers in turn (`Tries`), a write or a log read through `Apply`, the other
  reads through `Read`; a call sent but unanswered ends the operation unknown, a dial failure or a no-effect
  answer moves to the next server. `Orch()`: picks `n0` (3 or 5), configures, starts `admin`, then
  `remote.Check` of `chooseOps()` operations per client, drawn from 1 to `MaxOps` (`2^20`) as `n0` is
  (porcupine, run to completion; `Model()`: the register with pending writes, `Equal` always false as
  craq's). No workload cap for the checker's speed (Upamanyu, #48 7227997822): the tests pin a small
  number (`kit_test.go`'s `testOps`, HRAFTNET_OPS; `WarmOrch`'s `ops` in the fault runs).
  `admin`: forever, a random request of the six kinds about a random server, at a random server or (one
  time in two) the leader a random server names; hr3's guard of three voters is dropped (no steering:
  one voter is now reachable, the path of fix `0c7aa12`).
- Addresses (`kit_gen.go`, `etc/dsv/kitgen.py`'s `go_consts`): `examples/lib/robust`'s machine addresses,
  server `s` at `10.77.s.1`, client `c` at `10.77.(7+c).1` (the orchestrator, machine 12, listens nowhere),
  so the deployment runs as it is in network namespaces.
- Tests: `kit_test.go`'s `TestDeployment` (the non-vacuity test: runs of the twelve machines in one
  process, each in a network namespace of its own with the addresses on its loopback, `unshare -rn`; over
  the runs every kind of operation answered and every admin request succeeding, `n0` = 3 and 5 both;
  HRAFTNET_RUNS, HRAFTNET_PAR; the admin runs alone HRAFTNET_WARM ms first) and `TestControlStale` (the
  negative control: stale reads are caught); `rpc_gen_test.go` (rpcgen's). `examples/dsverify/hraftrobust`
  (examples module): the twelve machines as processes, one network namespace each, under
  `examples/lib/robust` with its network faults from the start (`covmachine`, tag `covmachine`: a machine
  binary that writes coverage counters, and `WarmOrch`, Orch with the admin alone first).

### Coverage against hr3

Statement coverage of the raft package (2187 statements, `go test -cover`/`covdata`, scripts in
`/shared/tmp/ps2/hraft-s1/tools/`): hr3's `Main` over 100 runs (the lab fork `02f88d5`, whose raft
package is this one's, line for line) against the kit: 40 in-process runs, and the fault runs under
`examples/lib/robust` (221 rounds, partitions one way or both, dropped, and netem link faults, from the start; the admin
alone 8-12 s first). Together: 1459 statements (66.7%) against hr3's 1457 (66.6%).

- hr3 covers 14 blocks (18 statements) the kit's runs did not reach, each in at most a third of hr3's
  runs: schedules of late or lost messages that hr3's adversary made on purpose (inproc's `SlowOut`: a
  leader's calls held up until they arrive in an old term) and the kernel's faults made rarely. They
  are `installSnapshot`'s older-term rejection, its "FSM already past the snapshot" answer (fork
  `db9dde4`) and its kept-log configuration rescan (fork `cc3148d`, 1 run of 100 in hr3),
  `sendLatestSnapshot`'s term check (fork `5894fa2`) and stale-term handling, `replicateTo`'s stop
  after a snapshot and its heartbeat-failure count, a verify future answered by `notifyAll`, a
  configuration change's enqueue timeout, and `max`'s second branch. None is out of the program's
  reach: each is an execution of the theorem's under the net extension's faults.
- The kit reaches 16 blocks hr3 never did, among them hr3's two "in scope, not reached" gaps where the
  lab's last fixes live: `verifyLeader` with a quorum of one (fork `0c7aa12`; hr3 kept three voters) and
  the leadership transfer timing out at the leader (`leaderLoop`, the schedule of fork `02f88d5`);
  also `checkConfiguration`'s "no voter" refusal, a transfer to the leader itself, and a transfer to a
  server not in the configuration.

## The kit's changes for the transport proof (S4)

Four changes to `rpctransport` (the theorem's program), for the next packet to Upamanyu: 1 and 2 approved
by coordinator-E (#48 7228496199), 3 (behavior-preserving) reported on #48 7229406627, 4 approved by
coordinator-E (#48, S4b, 2026-11-27). The lab's transport contract (`iface/Net.lean`, `isTransport`) was the
in-process transport's; over Net's net/rpc model it met two differences:

1. **The size check (option B).** Net's `Client.Go.spec` asks that the encoded request fit a frame
   (`maxFrameN`, 1 GiB): a longer one is the model's stuck point (`clientCodec.WriteRequest`). rpcgen
   encodes a `[]byte` at 8 bytes per byte, and the contract bounds no request (entries, data, IDs,
   snapshots). The transport now refuses a request whose conservative wire-size bound
   (`AppendReqBound`, `VoteReqBound`, `PreVoteReqBound`, `SnapReqBound`, `TimeoutReqBound` over
   `BytesBound`) exceeds `MaxRequest` (`1 << 30`), with an error (`"rpctransport: request too large"`),
   before sending it. raft retries it as any failed call: **an oversized request is refused and retried,
   a liveness-only cost**; no request of the kit comes near it (commands of at most 9 bytes plus a short
   value, a one-register snapshot). The program checks a fact it can check, so the theorem takes no
   premise. Test: `examples/hraftnet/bound_test.go`'s `TestBounds` (3000 random requests of each kind,
   values and pointers, against the generated encoder `rpcEncode`: the bound is at least the encoding's
   length). Not taken: a size premise in the contract, discharged by raft (option A: above the
   transport), or a model change making an oversized frame an error (option C: trusted, and unfaithful
   to gob, which leaves the stream half-written).
2. **The heartbeat fast path on a fresh goroutine.** The contract's heartbeat handler (`hbHandler`)
   takes the calling thread's quarter token (`rtok`); a net/rpc method runs with none (Net's `callObl`;
   the method goroutine's token is the server's WaitGroup's, `tokJoin.ownDone`). `deliver` now runs the
   handler with `go fn(r)` and waits on `respCh` as before: **behavior-preserving** (upstream's
   NetworkTransport runs it on the connection's goroutine, which waits for the answer either way).

3. **`Conn.Call` reads the received call** (S4 batch 3, reported on #48 7229406627): `case done :=
   <-call.Done: if done.Error != nil`, where S1 read `call.Error` after `case <-call.Done`. Net's
   `Client.Go.spec` gives the call's outcome (its `Error` field, `callPost`) for the value received on
   `Done`, not for the `*Call` `Go` returned; net/rpc sends that same `*Call`, and Go's `rpc.Client.Call`
   reads the received one (`call := <-client.Go(...).Done; return call.Error`). **Behavior-preserving.**
   Diff:

```diff
@@ -377,4 +377,5 @@ func (p *Conn) Call(method string, args any, reply any, d time.Duration) uint64
 	select {
-	case <-call.Done:
-		if call.Error != nil {
+	case done := <-call.Done:
+		// done is call (net/rpc sends the call on its Done), read as rpc.Client.Call does
+		if done.Error != nil {
 			p.drop(c)
```

4. **`RaftRPC.InstallSnapshot` answers a failed install with a constant message** (S4b): `reply.Err =
   installFailed` (`"rpctransport: snapshot install failed"`) where S1 sent `err.Error()`. The contract lets
   raft's `installSnapshot` answer with any non-nil error (`isRpcP`'s `rpcRespAnyP`: `io.Copy`'s, the sink's
   `Close`, the FSM's `Restore`, `decodePeers`'), whose `Error()` nothing specifies, so calling it cannot be
   proved. Only the error text the leader gets changes; the leader's raft only tests that error against nil
   (the contract's InstallSnapshot gives the sender `⌜err ≠ nil⌝`). Not taken: strengthening `rpcRespAnyP` to
   `errOk`, which would change raft's side (the store and FSM contracts). Diff:

```diff
+// installFailed is the error message of a failed install: raft's InstallSnapshot error may be any
+// error (io.Copy's, the sink's, the FSM's Restore's), whose Error() the receiver does not call; the
+// sender only tests the error against nil.
+const installFailed = "rpctransport: snapshot install failed"
+
 func (s *RaftRPC) InstallSnapshot(args *SnapReq, reply *SnapResp) error {
 	resp, err := s.t.deliver(fromSnapReq(args), snapstore.NewReader(args.Data), false)
 	if err != nil {
 		reply.Failed = true
-		reply.Err = err.Error()
+		reply.Err = installFailed
 		return nil
 	}
```

The diff of changes 1 and 2 (`git diff` of `rpctransport.go`, S1's against S4's batch 1):

```diff
@@ -10,4 +10,5 @@
 // As upstream's NetworkTransport does: a heartbeat (an AppendEntries with a term and a leader and
-// nothing else) goes to the handler raft set (SetHeartbeatHandler), on the receiving connection's
-// goroutine, not through raft's RPC channel; AppendEntriesPipeline is a pipeline whose requests
+// nothing else) goes to the handler raft set (SetHeartbeatHandler), not through raft's RPC
+// channel (upstream runs it on the receiving connection's goroutine; here it runs on a goroutine of
+// its own while the receiving one waits for its answer); AppendEntriesPipeline is a pipeline whose requests
 // are sent one after another and whose answers come back in order; InstallSnapshot carries the
@@ -15,3 +16,5 @@
 // The transport maps a peer's raft address to its network address (New's peers): a raft address
-// need not be a network address.
+// need not be a network address. A request whose encoding may be longer than MaxRequest (the
+// net/rpc model's frame bound; *ReqBound) is refused with an error before it is sent, which raft
+// retries as any failed call: a liveness cost only, which no request of the kit comes near.
 package rpctransport
@@ -142,2 +145,68 @@ type TimeoutResp struct {
 
+// --- the size check
+
+// MaxRequest is the longest encoded request the transport sends: the net/rpc model has no
+// behavior for a request frame longer than 1 GiB (models/net/rpc/codec.go's maxFrame: a client
+// writing one is stuck), so a request whose wire-size bound exceeds it is refused (an error, which
+// raft retries like any failed call: only liveness is lost; no request of the kit comes near it).
+const MaxRequest uint64 = 1 << 30
+
+// tooLarge is the error of a refused request.
+const tooLarge = "rpctransport: request too large"
+
+// BytesBound bounds the encoded length of a byte-slice field (rpcgen's encoding,
+// models/net/rpc/rpcgen_core.py: a sent flag, the length, 8 bytes per byte), saturating above
+// MaxRequest (so that the sums below do not overflow).
+func BytesBound(b []byte) uint64 {
+	n := uint64(len(b))
+	if n > MaxRequest {
+		return MaxRequest + 1
+	}
+	return 17 + 8*n
+}
+
+// hdrBound bounds the encoded length of a Header field (its flag, the struct's, the version's,
+// both slices).
+func hdrBound(h *Header) uint64 {
+	return 16 + BytesBound(h.ID) + BytesBound(h.Addr)
+}
+
+// tagBound bounds the encoded length of a request's type tag and struct marker (the longest
+// tag, rpctransport.TimeoutResp's, has 68 bytes, after its 8-byte length).
+const tagBound uint64 = 128
+
+// AppendReqBound is a conservative bound on the length of the encoding of a (rpcgen's codec):
+// at least it (rpctransport_test.go's TestBounds, against the generated encoder).
+func AppendReqBound(a *AppendReq) uint64 {
+	n := tagBound + hdrBound(&a.Hdr) + BytesBound(a.Leader) + 64
+	for _, e := range a.Entries {
+		if n > MaxRequest {
+			return n
+		}
+		n = n + 64 + BytesBound(e.Data) + BytesBound(e.Extensions)
+	}
+	return n
+}
+
+// VoteReqBound is a conservative bound on the length of the encoding of a (TestBounds).
+func VoteReqBound(a *VoteReq) uint64 {
+	return tagBound + hdrBound(&a.Hdr) + BytesBound(a.Candidate) + 64
+}
+
+// PreVoteReqBound is a conservative bound on the length of the encoding of a (TestBounds).
+func PreVoteReqBound(a *PreVoteReq) uint64 {
+	return tagBound + hdrBound(&a.Hdr) + 64
+}
+
+// SnapReqBound is a conservative bound on the length of the encoding of a (TestBounds).
+func SnapReqBound(a *SnapReq) uint64 {
+	return tagBound + hdrBound(&a.Hdr) + BytesBound(a.Leader) + BytesBound(a.Peers) +
+		BytesBound(a.Configuration) + BytesBound(a.Data) + 128
+}
+
+// TimeoutReqBound is a conservative bound on the length of the encoding of a (TestBounds).
+func TimeoutReqBound(a *TimeoutReq) uint64 {
+	return tagBound + hdrBound(&a.Hdr)
+}
+
 // copyBytes is a fresh copy of b (nil for nil).
@@ -376,3 +445,3 @@ func (t *Transport) DecodePeer(buf []byte) raft.ServerAddress {
 
-// SetHeartbeatHandler sets the handler heartbeats go to, on the receiving connection's goroutine.
+// SetHeartbeatHandler sets the handler heartbeats go to (deliver).
 func (t *Transport) SetHeartbeatHandler(cb func(rpc raft.RPC)) {
@@ -384,4 +453,8 @@ func (t *Transport) SetHeartbeatHandler(cb func(rpc raft.RPC)) {
 func (t *Transport) AppendEntries(id raft.ServerID, target raft.ServerAddress, args *raft.AppendEntriesRequest, resp *raft.AppendEntriesResponse) error {
+	w := toAppendReq(args)
+	if AppendReqBound(w) > MaxRequest {
+		return errors.New(tooLarge)
+	}
 	reply := new(AppendResp)
-	if err := t.send(target, "AppendEntries", toAppendReq(args), reply); err != nil {
+	if err := t.send(target, "AppendEntries", w, reply); err != nil {
 		return err
@@ -396,4 +469,8 @@ func (t *Transport) AppendEntries(id raft.ServerID, target raft.ServerAddress, a
 func (t *Transport) RequestVote(id raft.ServerID, target raft.ServerAddress, args *raft.RequestVoteRequest, resp *raft.RequestVoteResponse) error {
+	w := toVoteReq(args)
+	if VoteReqBound(w) > MaxRequest {
+		return errors.New(tooLarge)
+	}
 	reply := new(VoteResp)
-	if err := t.send(target, "RequestVote", toVoteReq(args), reply); err != nil {
+	if err := t.send(target, "RequestVote", w, reply); err != nil {
 		return err
@@ -408,4 +485,8 @@ func (t *Transport) RequestVote(id raft.ServerID, target raft.ServerAddress, arg
 func (t *Transport) RequestPreVote(id raft.ServerID, target raft.ServerAddress, args *raft.RequestPreVoteRequest, resp *raft.RequestPreVoteResponse) error {
+	w := toPreVoteReq(args)
+	if PreVoteReqBound(w) > MaxRequest {
+		return errors.New(tooLarge)
+	}
 	reply := new(PreVoteResp)
-	if err := t.send(target, "RequestPreVote", toPreVoteReq(args), reply); err != nil {
+	if err := t.send(target, "RequestPreVote", w, reply); err != nil {
 		return err
@@ -425,4 +506,8 @@ func (t *Transport) InstallSnapshot(id raft.ServerID, target raft.ServerAddress,
 	}
+	w := toSnapReq(args, b)
+	if SnapReqBound(w) > MaxRequest {
+		return errors.New(tooLarge)
+	}
 	reply := new(SnapResp)
-	if err := t.send(target, "InstallSnapshot", toSnapReq(args, b), reply); err != nil {
+	if err := t.send(target, "InstallSnapshot", w, reply); err != nil {
 		return err
@@ -437,4 +522,8 @@ func (t *Transport) InstallSnapshot(id raft.ServerID, target raft.ServerAddress,
 func (t *Transport) TimeoutNow(id raft.ServerID, target raft.ServerAddress, args *raft.TimeoutNowRequest, resp *raft.TimeoutNowResponse) error {
+	w := &TimeoutReq{Hdr: toHeader(args.RPCHeader)}
+	if TimeoutReqBound(w) > MaxRequest {
+		return errors.New(tooLarge)
+	}
 	reply := new(TimeoutResp)
-	if err := t.send(target, "TimeoutNow", &TimeoutReq{Hdr: toHeader(args.RPCHeader)}, reply); err != nil {
+	if err := t.send(target, "TimeoutNow", w, reply); err != nil {
 		return err
@@ -568,4 +657,7 @@ func isHeartbeat(a *raft.AppendEntriesRequest) bool {
 // deliver hands raft cmd (with data, InstallSnapshot's reader; nil otherwise): a heartbeat (hb)
-// to the heartbeat handler if raft set one, on this goroutine, anything else to the consumer;
-// then it waits for raft's response.
+// to the heartbeat handler if raft set one, on a goroutine of its own, anything else to the
+// consumer; then it waits for raft's response. (Upstream's NetworkTransport runs the handler on
+// the connection's goroutine; here the RPC's goroutine waits on respCh while it runs, which is the
+// same behavior: the fresh goroutine is what gives the handler a thread of its own in the proof,
+// since net/rpc's method goroutine lends none.)
 func (t *Transport) deliver(cmd any, data io.Reader, hb bool) (any, error) {
@@ -580,3 +672,3 @@ func (t *Transport) deliver(cmd any, data io.Reader, hb bool) (any, error) {
 	if fn != nil {
-		fn(r)
+		go fn(r)
 	} else {
```

**S5's kit change** (approved by coordinator-E, #48 7232449238, 2026-11-28): `service.API.Status` calls
`Raft.LeaderWithID` on a goroutine of its own and waits for its answer on a channel (behavior-preserving; as
change 3's `deliver`): `LeaderWithID`'s read lock needs a reader slot, which only a thread token pays for, and a
net/rpc method's goroutine lends none.

## The statement (S1)

`Dsverify/Spec/github_com/hashicorp/raft/examples/hraftnet/TopLevelRobustness.lean`,
`hraft_nocrash_robust.spec` (hand-written: kitgen's statement quantifies the thread bound), over
kitgen's `TopLevelDefs.lean` (`system`, `hraftKitAddrs`, `hraftStepBound := 2 ^ 62`,
`hraftThreadBound := 2 ^ 28`) and `Addrs.lean`. No proof file yet. Premises, classified (the robustness
skill's checklist): `cmd.*.Assumptions` and `go.BasicIntoValInj` (package assumptions of the
translations, trusted); `DistDeploy hraftKitAddrs (system σ) g` (start state and environment: the
addresses distinct and valid, no connection, no listener; Net's audited definition); nothing else (the
configuration is chosen and validated in Go). The bounds are the lab proof's (hraft-4: `ReceiptBoundLe
(2 ^ 62)`, D2; D15's quarter thread tokens); the port either keeps them or states higher ones.


## Deviations from upstream v1.8.0

The fork's commits on v1.8.0 `0f543c0` (dsverify-lab `examples/hraft/history/fork-raft.bundle`, branch
`hr-stage4`), less the lab's `examples/` commits (S0 removed them). Upstream `main` (`dd4346d`,
2026-11-23) has the same Go code as v1.8.0 (copyright lines only). Each fix's test fails at both and
passes on the fork; the lab's issue tests are run with `issues/hraft-harness/run.sh`. Every finding of
the lab's 15 that upstream did not already know is in this repository's `issues/hraft-*`: hraft-4's five
since S1 (2026-11-27), and seven of stages 1-3 since 2026-12-08 (`hraft-installsnapshot-stale-rollback`,
`hraft-verifyleader-installsnapshot-stale-vote`, `hraft-deposed-leader-sends-snapshot`,
`hraft-deposed-leader-mixed-append`, `hraft-pipeline-mixed-append`,
`hraft-verifyleader-stale-heartbeat-vote`, `hraft-verifyleader-fsm-lag`: each 5 of 5 fails at v1.8.0 and
`main`; all but the first pass 5 of 5 on the fork, whose patch R4 keeps the first's schedule from
happening). S1 had left those seven in dsverify-lab
(`examples/hraft/proof/issues/<slug>/`) as "lab findings", never checked upstream, so the upstream check
of 2026-11-30, which read only `issues/`, missed them, and #767 reported the first independently. The
remaining three are upstream's own: `follower-overcommit` (#733, the lab's test reproduces it),
`heartbeat-fastpath-race` (#695), `snapshot-install-conflict` (#721); they stay in the lab.

| commit | change | reason | test |
|---|---|---|---|
| `5faf1a9` | the raft package only (no net/TCP transports, file snapshot store, peers.json, test helpers, `InmemTransport`); hclog and go-metrics statements removed (an AST pass), with the variables, config fields and parameters only they used, and the saturation metric (floating point); MsgPack replaced by a hand-written `Configuration` encoding (`encoding.go`); `crypto/rand`, `math/rand` by `primitive.RandomUint64`; `container/list` (`leaderState.inflight`) by a slice; `sort.Sort` of the match indexes by an insertion sort; `replicate`'s and `replicateTo`'s gotos and two labeled breaks by loops with flags | Goose and Perennial: no model of hclog, go-metrics, msgpack, `container/list`, `sort.Sort` over an interface; no goto or label | none (no behavior change intended; the goto rewrite is the one that touches control flow) |
| `39e0c82` | `appendEntries` commits only up to the index the request vouches for | upstream hashicorp/raft#733 (PR #734) | #733's (lab `follower-overcommit`, not rerun) |
| `004dfaa` | `replicateTo` does not send an AppendEntries built across a change of term | state-machine safety | lab `deposed-leader-mixed-append` |
| `f97e955` | explicit `interface{}` conversions at the select sends on `fsmMutateCh` (reverted in-tree with Perennial pin `c01dcf33b`, which converts) | goose's select-send bug, mit-pdos/perennial#713 (no behavior change) | none |
| `a1d5582` | `appendStats` takes the entry count as an `int` | the stripped metric's leftover (no behavior change) | none |
| `ae71703` | the heartbeat fast path changes neither the term nor the state | upstream hashicorp/raft#695 | lab `heartbeat-fastpath-race` |
| `4dd03b4` | `pipelineSend` does not send an AppendEntries built across a change of term | state-machine safety | lab `pipeline-mixed-append` |
| `d660d8b` | `verifyLeader` counts only responses to heartbeats sent after the verify was registered | linearizability of `VerifyLeader` reads | lab `verify-stale-vote` |
| `ea6e596` | `VerifyLeader` answers once the FSM has applied every entry committed before it | linearizability of `VerifyLeader` reads (Raft's read-only queries, step 4) | lab `verify-read-fsm-lag` |
| `5c0b97e` | `installSnapshot` discards the log unless it holds the snapshot's last entry | upstream hashicorp/raft#721 (Fig. 13 steps 6-7) | lab `snapshot-install-conflict` |
| `db9dde4` | `installSnapshot` does not restore a snapshot the FSM has applied past | linearizability (the FSM went back) | lab `snapshot-rollback` |
| `4daeb61` | `sendLatestSnapshot` does not answer verify futures with an InstallSnapshot's response | linearizability of `VerifyLeader` reads | lab `snapshot-stale-vote` |
| `5894fa2` | `sendLatestSnapshot` does not send a snapshot after the term changed | state-machine safety | lab `deposed-leader-snapshot` |
| `9f26652` | `latestConfiguration` is an `atomic.Pointer[Configuration]` | Perennial's `atomic.Value` (no behavior change) | none |
| `6c3454c` | `verifyLeader` counts only the latest configuration's voters' responses | upstream hashicorp/raft#725 (PR #740) | `issues/hraft-verifyleader-nonvoter-vote` |
| `4bb3955` | the leader's own vote counts only if it is a voter of its latest configuration | linearizability of `VerifyLeader` reads | `issues/hraft-verifyleader-removed-leader-self-vote` |
| `0c7aa12` | with a quorum of one, `VerifyLeader` answers once the FSM has applied every committed entry | `ea6e596`'s wait on the one-voter path | `issues/hraft-verifyleader-single-voter-fsm-lag` |
| `cc3148d` | `installSnapshot`, keeping the log, takes the latest configuration from the entries after the snapshot | state-machine safety | `issues/hraft-installsnapshot-drops-newer-configuration` |
| `02f88d5` | `runCandidate` counts the election's votes against the latest configuration's quorum, after the pre-vote | election safety | `issues/hraft-candidate-stale-quorum` |
| R0 (branch `hraft-r0-fixes`) | `NewRaft` scans every entry after the snapshot for configurations, the latest committed if the restored commit index reaches it | upstream hashicorp/raft#728 (PR #731); dsverify-lab reference `0001` | `issues/hraft-restore-committed-logs-config` |
| R0 (branch `hraft-r0-fixes`) | `NewRaft` finishes the log discard of an `InstallSnapshot` a crash interrupted | a crash after `sink.Close`, before the discard (our #721 fix's window); dsverify-lab reference `0002` | `issues/hraft-installsnapshot-crash-keeps-log` |
| R0 (branch `hraft-r0-fixes`) | `persistVote` writes `LastVoteCand` before `LastVoteTerm` | upstream hashicorp/raft#746 (PR #747, the same order) | `issues/hraft-persistvote-torn-vote` |

In-tree after S1 (branch `hraft-fmtsites/2026-11-27`, P4; coordinator-E #48 7227641440, Upamanyu's
standing decision of 2026-11-24): two `fmt.Errorf` call sites rewritten to format explicitly, since
Perennial's `fmt` model does not format `%v` of a struct or a pointer (`printValue` needs reflection):
`checkConfiguration`'s message on a configuration (its servers' suffrage, ID and address written
field by field) and `leaderLoop`'s on a `*ServerID` (dereferenced, `%s`, nil guarded). Error text
differs; proof-driven; no behavior change beyond the message; each with a test that the message still
names the same values.

In-tree since (S0): inproc's `Reader`, `NewReader`, `ReadAll`, `copyBytes` moved into
`examples/snapstore/reader.go`; the conversions' comments cited mit-pdos/perennial#713 (the conversions
went with Perennial pin `c01dcf33b`).

## Antithesis's patches R1-R5 in the fork (#68, 2026-11-30)

Antithesis's five patches to hashicorp raft (`antithesishq/hashicorp-raft-formalized` @ `abcc6e4`,
`antithesis-fm/patches/`, their README), which their model `HashicorpRaft.tla` assumes, applied to the fork in
their form, one commit each (branch `hraft-antithesis-h2b-rcp/2026-11-30`). Their numbering (patches R1-R5) is not
our hooks' (hooks R1-R8, `notes/hraft-antithesis-h2-refinement.md`).

| patch | change | ours before | now |
|---|---|---|---|
| R1 | `replicateTo`/`pipelineSend` send only while the node leads the replicator's term (state and term) | `004dfaa`/`4dd03b4`: term only | theirs |
| R2 | `persistVote` writes the candidate before the term | fork fix 3: the same code | ours kept, their comment |
| R3 | `processLogs` hands the FSM no batch once the shutdown channel is closed | none | theirs |
| R4 a, b, g | `appendEntries`: a snapshot counts as log (previous entry at or below the snapshot's index; entries it covers skipped; lookups re-read the snapshot index) | none | theirs |
| R4 e | `sendLatestSnapshot` sends only while the node leads its term | `5894fa2`: term only | theirs |
| R4 f | `takeSnapshot` records its snapshot only if newer (`advanceLastSnapshot`) | none | theirs |
| R4 c | `installSnapshot` keeps the log iff it continues the snapshot; `NewRaft` discards a log left by a stop mid-install | `5c0b97e`, fork fixes 2 and 4: the same rule (with `cc3148d`'s configuration scan, which theirs lacks) | ours kept, no code change |
| R4 d | `installSnapshot` acknowledges a snapshot not newer than the node's | `db9dde4`: `<= lastApplied`, which implies theirs (`lastSnapshot <= lastApplied`, `applLb`) | ours kept |
| R5 | `appendEntries` commits up to `min(LeaderCommitIndex, PrevLogEntry + len(Entries))`, only forward | `39e0c82`: the same bound, could move back | theirs |

Evidence: `i68_commit_test.go` runs by default (`TestI68CommitIndexRegresses` failed before R5, passes;
`TestI68R5FollowerCommit`, their reproducer ported, passes); `GOWORK=off go test ./...` of the fork passes.
Re-proved (no spec changed; no axiom, premise or `sorry`): `replicateTo`, `pipelineSend`, `sendLatestSnapshot` (a
`getState` check), `processLogs` (the non-blocking check; the shutdown channel is never closed, `deadChan`),
`appendEntries` (R4 a/b/g: `prevMatch_snap`, the snapshot's index is at most `lastApplied`, inside the durable
prefix, where the log is the request's term's leader log; entries at or below it match, `matched_skip`; R5),
`takeSnapshot` over the new `raftState.advanceLastSnapshot` (spec and proof, the same facts as
`setLastSnapshot`). The commit-index regression below is gone.

## The follower commit index can move back (#68, 2026-11-29; a deviation of the fork's code; fixed 2026-11-30 by Antithesis's patch R5, above)

Found by the #68 design (`notes/hraft-antithesis-plan.md`), comparing the fork with Antithesis's patched
model of hashicorp raft. Our fork's `39e0c82` (`appendEntries` commits only up to the index the request
vouches for) guards on `LeaderCommitIndex > commitIndex` and then sets the commit index to
`min(LeaderCommitIndex, lastVouched)`, which can be **below** the current commit index: a late request of
the same term built when the leader's log was shorter (prev 1, no entries), carrying a commit index read
later (3), moves a follower that had committed 2 back to 1. Antithesis's fix of the same bug (their R5)
moves only forward (`if idx := min(LC, prev+len); idx > commitIndex`).

- **Effect:** none visible. `lastApplied` already covers the old commit index, so nothing is re-applied,
  and `hraft_robust`'s statements (linearizability, no panic) are unaffected: not a claim weakener. It is
  not a behaviour of their model, though (the commit index of `HashicorpRaft.tla` never decreases), and
  the binding only tolerates it (a reported commit at or below the model's is no step).
- **Test:** `examples/dsverify/hraft/i68_commit_test.go` (build tag `i68regress`, since it fails until the
  fix is made): `go test -tags i68regress -run TestI68 .` — `TestI68CommitIndexRegresses` fails on the
  fork ("commit index moved back from 2 to 1"); `TestI68R5FollowerCommit`, their R5 reproducer ported to
  the fork's stub transport, passes (it fails at upstream v1.8.0).
- **Fix proposed, held** for the project lead (#68, question 3): R5's "only forward" form, which changes
  `appendEntries` (a small re-proof of `Raft.appendEntries`, no statement change). This is our fork's
  code, not upstream's, so it is recorded here, not in `issues/`.

## S5

### The state machine (batch 1)

`service.Store` is proved over the real code (`Dsverify/{Spec,Proof}/github_com/hashicorp/raft/examples/hraftnet/
service/`: `NewStore`, `encodeState`, `Store.Apply`, `Store.StoreConfiguration`, `Store.Snapshot`, `Store.Restore`,
`snapshot.Persist`, `snapshot.Release`), and `FsmIface.lean` derives raft's FSM contract (`iface/FSM.lean`'s
`isFSM`, `fsmNotBatching`) from their specs, as the lab's hr3 `ServerFSM.lean`. The vocabulary
(`FsmDefs.lean`) is hr3's (`ServerDefs.lean`): the register after a committed prefix (`regOf`), the answer to
its last command (`respAt`), the store's mutex invariant (`storeInv`), the snapshot's bytes (`snapBytes`),
`respP`/`snapP` (raft's `RCtx` fields), with the kit's command format (a put is `P`, an 8-byte id, the value;
anything else is a get) and Perennial's `strconv.Itoa` (`fmtInt`) for the snapshot's index.

**The linearization frontier.** hr3 linearized offline (`LinPure`, over the committed prefixes every response
carried). remote's clients need online linearization points (`remote.lin`, an atomic update the far side
fires once). The commit step is gprot's (`commit_upd`, in `leaderLoop`), so firing there would change the
lab's protocol invariant; the FSMs fire instead. `frInv γ fc` keeps the **frontier**: the longest committed
prefix any server's FSM has applied, ending with a command, with the clients' state at it (`fc.Q es`, the
clients' choice). An FSM that applies the command right after the frontier moves it, and moves the clients'
state by their law `linStep` (`Q es ={⊤ \ frN}=∗ Q (es ++ ns ++ [e])`: there the clients fire the update of
`e`'s operation, helping); an FSM behind the frontier applies the same entries and moves nothing
(`frontier_apply`: the frontier cannot stop between the FSM's prefix and its next command, which is the
only command there). Every response and snapshot carries `frLb` of its prefix: a client whose `Apply`
answered `nil` finds its operation already linearized, its output the FSM's answer. The first application
of an index is monotone in the index (an FSM applies in order), and it lies between the operation's call
(the command is appended after it) and its return (the leader's FSM answers the future), so it is a valid
linearization point. Reads outside the log (S6) read some FSM's state, which may be behind the frontier:
they need the frontier at their call (the barrier's bound) instead.

`Store.Restore` takes `strconv.Atoi_dec.spec` (`Spec/strconv/Atoi_dec.lean`: `Atoi` of `Itoa(n)`, `n ≥ 0`,
returns `(n, nil)`) as a callee hypothesis, proved by `strconv.Atoi_dec.wp_proof` (`Proof/strconv/Atoi_dec.lean`,
2026-11-28) from Perennial's functional `strconv.Atoi.spec` (Perennial `atoi-functional`: `Atoi`'s result is
`parseInt s 10 0`'s); the kit's Link passes it for `Restore`'s `wp_Atoi`.

### The API service (batch 2)

Proved over raft's API specs (`Dsverify/{Spec,Proof}/.../hraftnet/service/API__*.lean`, vocabulary
`ApiDefs.lean`: `isAPI`, `applyOut`): `waitFuture` (hr3's, the future's answer `Q` a hypothesis triple of its
`Error()`: `wp_future_Error` for `Apply`'s future, `wp_futWait_Error` for the others), `API.done`, `API.Apply`
(hr3's `apply`: the error compared with raft's distinct error values; no effect gives the command's token back;
`nil` gives the committed entry and the FSM's answer, `respP`, so the frontier passed it), the four membership
changes (`AddVoter`, `AddNonvoter`, `DemoteVoter`, `RemoveServer`: the request names a server of the protocol,
its address its ID, as raft's specs ask), `LeadershipTransfer` (an empty ID, or a server of the protocol) and
`Snapshot`. Not yet: `Read` (S6: its barrier/verify facts), `Status`: it calls `Raft.LeaderWithID`, whose
spec takes a quarter thread token (`rtok`), which a net/rpc method does not have (S4's finding for the
heartbeat handler); `Status` needs a kit change (the call on a goroutine of its own, as the heartbeat) or a
token-free `LeaderWithID` spec. Reported to coordinator-E.

### Batch 3 (branch `hraft-s5b/2026-11-28`): `New`, the API's service spec and receiver, the clients' state

- **`service.New`** (`New.lean`): `isAPI` over `isRaft`, the store and a fresh mutex (`apiMuInv`).
- **`API.Status`'s kit change** (approved by coordinator-E, #48 7232449238): `LeaderWithID` now runs on a goroutine
  of its own, which the method waits for (S4's `deliver` pattern). A token-free `LeaderWithID` spec (coordinator-E's
  first choice) needs a reader slot of `leaderLock` (Perennial's `RWMutex.RLock` takes `ownRLockToken`, which the
  ported proof borrows from the lock's pool with the thread token), so an unbounded number of concurrent `Status`
  calls has none: a real protocol change. `Status`'s proof is not done yet (below).
- **The API's wire** (`ApiWire.lean`): the seven `service` structs' records, encodings and ownership; the codec
  laws and the receiver (`CodecApi.lean`, above).
- **The API's service spec** `apiSvc γ fc` (`ApiSvc.lean`): `Apply`'s deposit carries the command's operation token
  `opTok γ d n` itself (no escrow is needed for it: a net/rpc deposit is used once, and `Conn.Call` gives it back
  when the request was not sent), and its reply facts are `applyOut`; the admin methods' requests carry what their
  specs ask (`addReqW`, `srvReqW`, `transferReqW`); `Status` and `Read` carry nothing yet (S6 states `Read`'s).
- **The receiver** (`ApiRcvSvc.lean`): `apiRcv_apiSvc`, a server's `*API` is a net/rpc receiver of `apiSvc`
  (`Server.Register`'s premise), from the methods' specs, with `Read`'s and `Status`'s receiver obligations
  hypotheses.
- **The far side's store** (`Kit.lean`): `regB`, linkv's pending-writes store of the register on the kit's inputs
  `HIn` (`Codec()`'s bounds: a way below 3, a value below 256 bytes), and `regR g : RBase` (the model's half of the
  ghost variable `g`, the update's mask `kitE = frN ∪ escN`, `Codec()`'s values and bytes).
- **The clients' state at the frontier** (`KitQ.lean`): `kitQ γ g es` holds the model's other half at `regOf es`,
  gprot's `opsAuth` and `Inv`, and the escrow, one entry per registered datum (`g.esc`): the operation's update while
  the datum is no command of the frontier, or, once fired, the committed prefix ending at its command and the
  continuation of the output (or the client's token, once it took it). **`kitQ_linStep`** proves the FSMs' clients'
  law `linStep` for it: the command's datum is registered (`cmd_committed_ops`) and no command of the frontier
  (`cmd_unique`), so its entry is pending and fires with the register after the frontier, which is the FSM's answer.

### S5c batch 1 (branch `hraft-s5c/2026-11-28`): `API.Status`

- **`Raft.GetConfiguration.spec`** gains the future's `deferWait` (answer `True`; ledger 2026-11-28), proved: the
  consumer side of `init`'s channel, `err` and `ShutdownCh` still zero.
- **`API.Status`** (`service/API__Status.lean`): `State`; `LeaderWithID` on the forked goroutine, with the quarter
  thread token `wp_fork_rtok` gives it, its answer on a 1-buffered bag channel (predicate `True`); `GetConfiguration`
  and `waitFuture` on its future (`snapFut.wp_cf_Error`); on `nil`, the loop over the latest configuration's servers
  (`cfgOpt`'s `Servers' ↦*□ ss`). The reply carries no facts. `apiMeth_Status` (`ApiRcvSvc.lean`) replaces the
  receiver's `mStatus` hypothesis: `apiRcvLaws_of`/`apiRcv_apiSvc` take `API.Status.spec` instead.

### S5c batch 2: the clients' registration and claim (`KitQ.lean`)

- **Freshness**: `KG` gains `seq`, a ghost map from a client to its operation counter; client `c` owns
  `seqOwn g c m` (exclusive). `kitQ` keeps the map's authority and, for every registered datum `d`, `idOf d =
  (c, s)` with `s` below `c`'s counter (`idOf`: the datum's bytes 1-8, `opID`'s, as client and count). A datum
  whose id is `(c, m)` for the client's own `m` is then unregistered, and so no command of the frontier
  (`not_cmdIn_ops`: a committed command's datum is in `opsAuth`, `cmd_committed_ops`). `kitQ`'s register bound
  is now `putsShort es` (every put of the frontier has a value under 256 bytes), which prefixes inherit
  (`regShort_of_putsShort`).
- **`kit_register`**: from `frInv`, a credit, `seqOwn g c m`, `datumOf i d`, `idOf d = (c, m)` and the update
  `slotUpd (regR g.st) i Φ`: `opTok γ d n` (the `Apply` deposit's token), `seqOwn g c (m+1)` and the claim
  `kitTicket g d i Φ` (the escrow's entry, the saved `Φ`, the client's token).
- **`kit_claim`**: from `frInv`, two credits, the claim and `applyOut`'s done facts (`CIdx γ k e`, `e.data = d`,
  `cIdxs γ es'` with `|es'| = k`, `frLb fc es'`): `Φ (firedOut i es')` (the entry fired at `es'`, by
  `cmd_unique`), `datumOf i d`, `es'.getLast? = some e`, `putsShort es'`; **`firedOut_respAt`** says the output
  is the FSM's answer `respAt es'` (nothing found for a put).
- **`kitQ_alloc`**: the clients' state at the empty frontier from `Inv γ ∗ opsAuth γ ∅`, with the model's other
  half and every client's counter.

### S5c batch 2: the kit's `Codec()` (`KitCodecDefs.lean`, `KitCodec.lean`)

`Codec()` meets `codecOk (regR g)` over the real code (vr's `CodecProof`, adapted): its helpers `flag`,
`encStr` (appends a length byte and the bytes) and `decStr` (on an encoded string: the string, a rest as long as
the remaining bytes, the input's bytes back) are proved first; `EncIn`/`DecIn` (put flag, way, value), `EncOut`/
`DecOut` (unknown and found flags, value; `encOutV_outVal` from `Out`'s injective values), `IsRead`, `Unknown`,
`IsUnknown`.

Still to do in S5 (`/shared/tmp/ps2/hraft/S5-HANDOFF.md`): the client's proof that its datum's id is `(c, m)`
(`opID`/`command`'s bytes, `idOf`) and that `m < 2^56` (remote's call budget, `budUsed_add`), the kit's `Model`/`Codec`/`Gen` proofs (vr's `ModelProof`, `CodecProof`), the server machine,
`Sys.op`/`try` and `Client`, the orchestrator and the admin, and the link.

### S5d batch 1 (branch `hraft-s5d/2026-11-28`): the server machine's helpers, the draw, the conf protocol

- **Kit change 6** (approved by coordinator-E, #48 7233410712): `Server` registers its API before
  `go srv.Accept(listen(...))` (it used to serve first). Net's `Server.Accept.spec` asks that every service the rpc world
  gives the address be registered (`srvServes`), and a request before `Register(api)` would be answered "can't find
  service"; peers' and clients' failed dials are retried. `TestDeployment` passes.
- **The draw of the first configuration** (coordinator-E's design (a)-(e), (e1), #48 7233410712). `gprot.GNames` fixes
  the genesis, `bootConfiguration(n0)`, and `n0` is drawn by the orchestrator at run time, while the rpc world's specs
  are fixed at the start. So `gprot.alloc` is split: `alloc_names` (the names and the protocol's initial ghost state,
  no receipt: the start allocates one protocol per size 3 and 5) and `alloc_init` (= `alloc_core`, the two receipts:
  the orchestrator, after its draw); `alloc` is their composition (one protocol, nothing added). The draw is
  `chosen γc n` (`Choice.lean`, persistent, agreeing). The world's specs are wraps: `svcK γc Sn` (`∃ n, chosen n ∗
  Sn n`) for `RaftRPC`, whose callers know the draw, and `svcKE γc ok Sn` (`⌜ok⌝ ∗ ∀ n, chosen n -∗ |={⊤}=> Sn n`)
  for the API, whose clients do not: the server, which does, turns the deposit into the drawn protocol's (so the
  clients' registration of an operation runs in the server's method, on the client's draw-free resources).
- **`rpctransport` over the wrapped world**: `peerOk` and `New.spec` take `svcAt` (the world's spec at the peer's
  address accepts `raftSvc`'s deposits), `Transport.send` weakens the encoder's continuation with the new
  `CodecLaws.enc_mono` (ledger 2026-11-28). `raftRcvLaws_svcK`/`apiRcvLaws_svcK` (`ChoiceRcv.lean`, `ApiRcvK.lean`): the
  receiver laws for the wrapped specs, from the drawn protocol's.
- **The server machines' share** (`ServerShare.lean`): `HK` (the draw, the protocol and frontier per size, the rpc
  world, the share tokens), `kitSS` (the world's services at the servers' addresses), `srvPkg K n j` (what server `j`
  runs raft with in the protocol of size `n`), `drawInv` (the draw, with every server's package until it takes it),
  `claim_pkg` (server `j`, knowing the draw, takes its package), `srvShare`, `srvBoot`, the specs' `errOk`.
- **Proved over the real code** (`Dsverify/{Spec,Proof}/.../hraftnet/`): `rnd`, `serverID`, `serverAddr` (`sidOf`, the
  number in decimal), `peers` (`peersUpTo 6`), `bootConfiguration` (`bootSrvs n0`, a valid configuration over the six
  servers, `srvsOkIn_bootSrvs`), `raftConfig` (`cfgOk`), `ServerAddrs`/`ConfAddrs`/`ClientAddrs`, `listen`, and the
  conf protocol's `awaitConf` (`ConfDefs.lean`: `confProto γc`, a prefix of the drawn size's byte; vr's proof on one
  byte).
- Landed at `754015a493`.

### S5d batch 2: the server machine `Server`

- **`Server.spec`** (`Spec/.../hraftnet/Server.lean`): server machine `j` (`1 ≤ j ≤ 6`) from its share `srvShare K j`
  (the configuration addresses' protocols, the world's server addresses and listening right at its own, `kitSS`,
  `γsOk` (the protocol of each size: the six servers, the genesis `bootSrvs n`, `cfgDec`), `drawInv`, its
  `shareTok`), `srvBoot` (net/rpc's codec unregistered, its server's variables, `log`'s initialization), the bounds
  and a thread token; `ThreadBoundLe GF (2 ^ 28)`, `ReceiptBoundLe GF (2 ^ 62)`.
- **`Server.wp_proof`** (`Proof/.../hraftnet/Server.lean`), over the real code, step by step (as the lab's hr3
  `run.lean` per server): `awaitConf` on a goroutine and the future (`confOk`: the drawn size `n`), `claim_pkg` (a
  later credit), `Register()`, `raftConfig` and `ValidateConfig`, two `NewInmemStore`s and `snapstore.New`,
  `rpctransport.New` over `peers()` in the wrapped world (`peers_ok`: `svcAt_svcK` per peer), `NewServer` (owned
  registry), `Register(trans.Receiver())` (`raftRcv` of `raftRcvLaws_svcK`), `BootstrapCluster` of
  `bootConfiguration(n)` iff `j ≤ n` (`j`'s ID among the genesis voters iff `j ≤ n`), `NewStore` (`durBound_of`),
  `NewRaft` (`store_isFSM`, `inmem_isLogStore` (ported: `InmemLogIface.lean`), `inmem_isStableStore`,
  `Transport_isTransport`), `New` (its post now gives `a ≠ null`, ledger 2026-11-28), `Register(api)` (`apiRcv` of
  `apiRcvLaws_svcK`), `listen` and `Accept` on a goroutine (`srvServes`: `RaftRPC` and `API` registered, their
  `errOk`), the sleep loop. Callees are hypotheses (the API's `Read` obligation `mRead` among them, S6). Not linked
  yet.
- Next (S5d): `Sys.try`/`op`/`Client` (the clients' side of (e1): see `S5-HANDOFF.md`).

### S5e (branch `hraft-s5e/2026-11-28`): the kit's `Model()` and `Gen`

- **The pure simulation** (`ModelSet.lean`, craq's `craqnet/ModelSet.lean` adapted to the register): `stepSpec` asks
  `step`'s verdict to be exactly whether `pSeq regB` allows the step, so the Go state `(a, P)` (the register
  `State{Present, V}`, the values of the pending writes `Pend = P.map pendV`) **brackets** the model's set: `Sim a P S`
  holds every configuration reachable from `⟨a, P⟩` (`Funl`) and only configurations reachable from `a` with pending
  inputs whose *values* are some of `P`'s (`Fall`). Values, not inputs: Go keeps only a write's value, and a read of
  `w` erases the first pending write of value `w` (`findPend`/`erasePend`), which need not be the input a
  configuration applied (two writes of one value in different ways); `map_erase_perm` closes the gap. `goStep` is
  kit.go's `step` on the decoded answer; `sim_step` (the verdict is `goStep`'s, the next set bracketed by its next
  state), from `reach_cons`, `reach_sub`, `reach_val` (the register after late effects: before, or a pending write's
  value, which may be taken to have fired first). Side conditions kept in the rep: every pending input a write, the
  register's value short (`RegOk`: the get's answer `bndO (regOut st)` is then the register's).
- **The Go side** (`ModelDefs.lean`): `pushPend`, `findPend`, `erasePend` over read-only `[]string`, `wp_step` (every
  branch of `step`; `find_idx`: `findPend`'s index is `P`'s first write of the value, `goStep`'s `find?`), `regDec`
  (boxed `In`, boxed short `Out`; `decAns`), `regS0`/`regRep`/`regS` (the porcupine model spec), `regS_pendDec` and
  `regR_encOut_inj` (remote's `Check` premises, for the orchestrator), `Model.spec`, `Gen.spec`.
- **`Model.wp_proof`, `Gen.wp_proof`** (`KitProof.lean`), over the real code. `Equal` is always false (nothing to
  prove beyond its triple). **`Gen.spec` is `isPkgInit hraftnet ⊢ genSpec …`**: `Gen` calls `strconv.Itoa`, whose spec
  needs `strconv`'s initialization, and `lintest.genSpec`'s triple has no package premise (the other kits' `Gen`
  build their digits by hand); the orchestrator holds `isPkgInit hraftnet` where it passes `Gen`. A write's value
  `"v" ++ Itoa(c) ++ "." ++ Itoa(n)` is shorter than 256 bytes by `fmtInt_length_le`; a read's way is below 3.
- Not linked yet (as `Codec.wp_proof`): the orchestrator (S6) passes `Model.wp_proof`, `Codec.wp_proof`,
  `Gen.wp_proof`, `regS_pendDec`, `regR_encOut_inj` to remote's `Check`. No axiom, `sorry` or premise.

### S5f batch 1 (branch `hraft-s5f/2026-11-28`): the kit's ghost state at the start, the clients' commands

- **The clients' ghost state is allocated at the start** (S5d's design change; an untrusted restructuring): a client
  cannot know the drawn protocol, so `KG` (one for both sizes, now a field `g` of `HK`, with the frontier's name
  `fr`; `HK.fcs n := kitFC (γs n) g fr` is a definition, no longer a field) is allocated by `kit_start` (the model's
  halves, the escrow's empty map, the clients' counters and the **ids' invariant** `idInv g`), and the draw makes
  the drawn protocol's clients' state and frontier from it (`kitQ_init`, `frInv_init`: `Inv γ ∗ opsAuth γ ∅ ∗
  kitPre g`, the frontier's list allocated empty at the start). `kitQ_alloc` is gone.
- **Freshness by id reservations**, not by the counters inside `kitQ`: a client reserves the id `(c, m)` of its next
  operation in `idInv` (`id_reserve`: its counter `seqOwn g c m` moves to `m + 1`, it gets the exclusive
  `idTok g (c, m)`), and the escrow keeps each registered datum's `idTok g (idOf d)`, so `kit_register` (which now
  takes `idTok g (idOf d)` in place of `seqOwn` and `idOf d = (c, m)`) sees that the datum is not registered.
  The counter stays with the client when a deposit is lost (a failed call), which the counter inside `kitQ` could not.
- **`drawInv`'s drawn branch holds the drawn protocol's `frInv`** (persistent); `draw_frInv` (a later credit) gives
  it to whoever knows the draw: the server's method registering a client's operation, the client claiming it.
- **`rpctransport.Conn.Call.spec`**: the deposit is a resource `R` with a wand to the encoder's premise, and
  `CallNotSent` gives `R` back (the code returns before touching the arguments), so a client retries at the next
  server with its operation's state (ledger 2026-11-28; `Transport.send` passes the encoder's premise itself).
- **The clients' commands** (`ClientDefs.lean`, pure): `opIDB c s` (`opID`'s bytes, `beBytes` of `c << 56 |
  s % 2^56`), `cmdB` (`command`'s), `idOf_cmdB` (`idOf (cmdB c s ..) = (c, s % 2^56)` for `c < 256`, by
  `beBytes_fold`), `datumOf_cmdB`. **Proved over the real code**: `opID` (the loop, as rabia's `putU64`), `command`.

### S5f batch 2: the clients' deposits, `Sys.try`, `Sys.op`

- **`ClientDeps.lean`** (coordinator-E's (e1) on the client's side): `opSt K d i Φ`, an operation's state (not
  registered: its id's reservation and the update; or registered in the drawn protocol: the draw, its `frInv`, the
  command's `opTok`, the claim); `apply_dep` (the `Apply` deposit `apiSvcK` from `opSt` and two credits: the server,
  knowing the draw, takes the drawn `frInv` (`draw_frInv`) and runs `kit_register` on its thread, or deposits the
  registered token); `applyOk` (what the success answer gives back: the draw, `frInv`, `applyOut`, the claim);
  `apply_done` (`kit_claim` and `firedOut_respAt`: `Φ` of an output whose fields are the reply's),
  `applyOut_noEffect` (the token back: the operation becomes registered), `slotUpd_readUpd`, `sysConns`, `cliEnv`,
  `outRes`.
- **`readCall.law`** (S6's, pending): `Conn.Call("API.Read", ...)` at a server with a read's `□ lin` answers, when
  `reply.Ok`, an output with `Φ` of it whose fields are the reply's. `apiSvc`'s `Read` carries no facts yet, so the
  law is a hypothesis of `Sys.try.wp_proof`; S6 proves it from `Conn.Call.spec` and the strengthened `apiSvc`.
- **Proved over the real code**: `apiTimeout`; `Sys.try` (an `Apply`'s `NotSent`/`NoEffect` give the state back,
  `Failed`/other statuses the unknown output, `Done` the claimed output; a read outside the log by the law);
  `Sys.op` (the count moved, `command`, the id reserved (`id_reserve`, `idOf_cmdB` with `seq + 1 < 2^56`), `try` at
  the servers in turn, `Tries` times, `1 + j % NS`).

### S5f batch 3: the client machine `Client`

- **`Client.spec`** (`Spec/.../hraftnet/Client.lean`): client machine `c < 5` from its share of the start:
  net/rpc's codec unregistered (`Register`'s premise), `kitSS K`, `drawInv K`, `idInv K.g` and `seqOwn K.g c 1`, the
  world's server addresses (`rpcAddr`), its address serving the far side's store (`remoteAddr (regR K.g.st)`), whose
  budget `N` satisfies `N + 1 < 2 ^ 56` (the operations' counts stay below `opID`'s 56 bits), `receiptBound GF ≤ 2^64`.
- **`Client.wp_proof`** over the real code: `Register()`, `ClientAddrs()[c]`, `Codec()` (`codecOk_wireOk`),
  `attempt()`, `remote.ServeClient` with the system's state `sysTok` (the `*Sys`, its count `seq` with the counter at
  `seq + 1` and `seq` at most the calls served, `budUsed`); the operation closure meets `opMaybe` (`budUsed_add` bounds
  the count, `Sys.op`, `Out` boxed as the store's output or unknown), the `newClient` closure makes a `Sys` from
  `serverConns()` and `1 + rnd(NS)`. Also proved: `serverConns` (`NewConn` per server address), `attempt`.
- What the start (S6) must give each client machine: the above share; the orchestrator's start gives `kit_start`'s
  `seqOwn K.g c 1` (`S := {c ↦ 1 | c < 5}`) and `idInv`.

## S6 (branch `hraft-s6/2026-11-28`): reads outside the log

### Design: how a read linearizes against the frontier

`API.Read` (`WayBarrier`, or `WayVerify`: a barrier of the current term, cached in `barrierIn`, then
`VerifyLeader`, the term unchanged) reads the FSM's register, which is `regOf es_r` for the store's prefix
`es_r` at the read: a committed prefix ending with a command that the frontier has passed (`storeInv`), but
possibly far behind it (other servers' FSMs move the frontier). The read must fire its `□ lin` when the model
state is `regOf es_r`, which was the frontier's state only at the moment the frontier passed `es_r`, in
another thread. So the read is **helped**:

- **Registration** (on the server's thread, in the API deposit's draw wrapper `apiSvcK`, after the client's
  call began): open `frInv` at the frontier `es0`; take a gprot snapshot `sc` of now with `|es0| ≤ sc.maxDur`;
  fire the read's `□ lin` at `regOf es0` and record the output; append the read to the frontier's **read
  escrow** (a mono list in `kitQ`: per read its token, its saved continuation, its input, `n0 = |es0|`, and the
  outputs at every command-ending frontier position `k ≥ n0` it has seen, or the reader's token once claimed).
- **Helping**: every frontier step (`kitQ_linStep`, at `es ++ ns ++ [e]`) fires every pending read's `□ lin`
  at the new state (a read leaves it unchanged, `reads_stay`) and records the output at the new position.
- **The read bound** (the lab's `hr3.readAt`, restated): with `sc` given to `Barrier` (or to `CurrentTerm`'s
  witness, then `VerifyLeader`), `barrierOk`/`verifyOk` give `fsmAt s` with `sc.maxDur ≤ s`: the store had
  applied the command at `k0 ≤ s` and no command lies in `(k0, s]`. The store's `es_r` has `k0 ≤ |es_r|`
  (`appliedLb`). The frontier needs `|es0| ≤ sc.maxDur`: **`frInv` now keeps a server whose durable prefix
  covers the frontier** (`frDur`: `Store.Apply` moves it with `durLb γ i k`, and `isStore` now holds
  `isSrv γ i`), so the snapshot covers it (`histLb_now`).
- **The claim** (on the server, after the FSM read): `es0` ends with a command (or is empty) and is committed,
  `|es0| ≤ s`, no command in `(k0, s]`, so `|es0| ≤ k0 ≤ |es_r|` (`cmd_not_between`); `es_r` is a prefix of
  the frontier ending with a command, so its position was recorded: the reader swaps its token for the recorded
  output at `|es_r|`, which is `Φ` of the register `regOf es_r`, the reply's value. Its linearization point is
  the frontier's passing of `es_r` (or the registration, if `es_r = es0`), between the call and the return.
- **The interface**: `apiSvc`'s `Read` deposit carries `histLb γ sc`, `n0 ≤ sc.maxDur` and the claim
  `rdClaim γ fc n0 Ψ` (for any `es` with `lastCmd es`, `k0 ≤ |es|`, `noCmdBetween γ k0 (k+1)`, `n0 ≤ k`,
  `frLb fc es`: `Ψ` of `regOf es`'s found/value); the reply's facts are `Ok → Ψ Found V`. The kit builds the
  claim from its ticket (`kit_rdReg`, `kit_rdClaim`); `service` sees no kit state.
- No change to raft's `Barrier`/`VerifyLeader` specs was needed: `barrierOk`/`verifyOk` as ported suffice.

### S6 batch 1: what is proved

- **The frontier covered by a durable prefix** (`FsmDefs.lean`): `frInv` holds `frDur γ es`; `isStore` holds
  `isSrv γ i`; `NewStore.spec`'s premise gains `isSrv γ i` (ledger 2026-11-28).
- **The read escrow** (`KitQ.lean`): `KG` gains `rd` (a mono list, allocated by `kit_start`, empty in `kitPre`);
  `kitQ` gains `rdsQ g es`; `read_fire`, `rdEnt_step`, `rds_step` (every frontier step fires every registered read,
  `kitQ_linStep`). `KitRead.lean`: `rdTicket`, `frDur_snap`, **`kit_rdReg`**, **`kit_rdClaim`**, `readOut_eq`.
- **The service** (`service/`): `barrierFact`, `apiMuInv` with it, `rdClaim` (`ApiDefs.lean`); `apiSvc`'s `Read`
  (`ApiSvc.lean`); **`Store.read`** and **`API.Read`** proved over the real code (`API__Read.lean`: the lab's
  `readAt`, with the API's `barrierIn` for hr3's `readers`, `wp_join` for both ways); `apiMeth_Read`
  (`ApiRcvSvc.lean`): `apiRcvLaws_of`/`apiRcv_apiSvc` take **`API.Read.spec`** where they took `mRead`, and so
  does `Server.wp_proof` (`wpRd`).
- **The client** (`ReadCall.lean`): `read_dep` (the deposit, `kit_rdReg` on the server's thread),
  **`readCall_law_holds`** from `Conn.Call.spec`; `Sys.try.wp_proof` no longer takes `readCall.law` (its read path
  gets two credits from `apiTimeout`'s step).
- For the kit's Link: `API.Read.wp_proof` takes `Raft.Barrier`, `Raft.VerifyLeader`, `Raft.CurrentTerm`,
  `waitFuture`, `deferError.Error`, `errorFuture.Error`, `Store.read`, `Mutex.Lock/Unlock`; `Server` takes it as
  `wpRd`; nothing about reads stays PENDING.

### S5g batch 1: the orchestrator machine `Orch`

Branch `hraft-s5g/2026-11-28` (#48). The orchestrator is proved over the real code; the start (`Hstart`) and the
kit's `Link` are the next batches.

- **`OrchDefs.lean`** (defs): the masks of remote's `Check` (`pendN_kit`, `lintestN_kit`); `drawPre K` (what the
  orchestrator draws with, from the start: both sizes' `opsAuth`/`allocPre` (`gprot.alloc_names`), `kitPre K.g`, the
  frontier's list `K.fr` empty); **`kit_draw`** (`£ 1 ∗ drawInv K ∗ drawTok K ∗ drawPre K ∗ ⧗ 2 ⊢ |={⊤}=> chosen K.γc n ∗
  srvsOf K n`: `gprot.alloc_init` with the two receipts, `frInv_init`, `kitQ_linStep`, the draw's invariant closed in
  its drawn branch with every server's `srvPkg`; it needs `[ReceiptBoundLe GF (2 ^ 62)]`); `srvsOf K n` (the drawn
  protocol's six `isSrv`); `adminCtx K` (what the admin calls the API with: `kitSS`, `γsOk`, the server addresses, the
  draw and `srvsOf`); **`admin_dep`** (an admin request of kind `k < 6` naming server `s`, or a transfer to raft's pick:
  its method `adminMeths[k]` and its deposit at `apiSvcK K`, `addReqW`/`srvReqW`/`transferReqW` from `γsOk` and
  `srvsOf`), **`status_dep`**; `adminAns`/`statusAns` (the answers' encodings), `encAdminArgs_length`,
  `adminMeths_len`; `orchBud = 3 * 2 ^ 20` (remote's `MaxOps * readTries`, the clients' budget: `N + 1 < 2 ^ 56`);
  **`orchShare K γp`** (the orchestrator's share of the start: `confProtos`, the server addresses, `kitSS ∧ γsOk`,
  `drawInv`, `drawTok`, `drawPre`, remote's `remoteAddr (regR K.g.st)` per client address, `mapCtx`, `pendCtx`/`pendLib`
  over `regS`, the call units `orchBud`).
- **Proved over the real code** (spec and proof each): `chooseN0` (3 or 5, with the two receipts of its `*` and `+`,
  `wp_go_step_receipt'`), `sendConf` (vr's, on one byte), `configure`, `chooseOps`, `adminMethods`, `adminTarget`
  (the `Status` call, `status_dep`; a named leader among the servers), `admin` (forever: sleep, `adminTarget`, a random
  request (`admin_dep`), its call; post `False`), `remoteCheck` (remote's `Check` with `Model()`, `Codec()`, `Gen`,
  `regS_pendDec`, `regR_encOut_inj`), **`Orch`** (`Orch.spec`: from `orchShare K γp` and the codec unregistered;
  `chooseN0`, `kit_draw` with a credit, `configure`, `Register()`, `go admin()`, `remoteCheck(chooseOps())`).
- **The start, `Start.lean`** (defs; vr's `vsrnet/Start.lean`): **`hraft_start`** (`[ReceiptBoundLe GF (2 ^ 62)]`,
  `kit_start`'s): `regCtx -∗ ([∗list] a ∈ hraftKitAddrs, addrUnset a) ={⊤}=∗ ∃ ρ K γp, orchShare K γp ∗ ([∗list] c ∈
  range 5, cliShare K c) ∗ ([∗list] j ∈ range' 1 6, srvShare K j)`: remote's slot map (`mapCtx_alloc`, budgets
  `orchBud`), `kit_start seqs0` (counters at 1), `pend_alloc` over `regS`, `gprot.alloc_names` for sizes 3 and 5 (the
  six servers, `genesisOf (bootSrvs n)`, `cfgDec allSids`), the draw's map, the frontier's list, the share tokens
  (keys 0..6), the rpc world (`kitSSOf K0`: its services do not depend on the world, so `kitSS_of` holds by `rfl`),
  its registry, a listener at each server address (`rpcLis_set_all`, `addrUnset_lisUnset'`: rpcdriver's, for any
  `GF`), the configuration and client addresses' protocols, the draw's invariant undrawn (`drawInv_alloc`).
  `cliShare K c` is `Client.spec`'s precondition but the packages' facts and the codec. Note for the top level: the
  shares are stated over the kit's `HeapGS` (as `srvShare` is, S5d), so the start runs at some machine's `hG`; each
  machine's share is the same proposition at its own `hG` only up to `hG.goose_globalGS` (definitional).
- Not linked (the kit's `Link`, next batch). No axiom, `sorry` or premise.

### S5g batch 2: the kit's Link

- **`Dsverify/Proof/github_com/hashicorp/raft/examples/hraftnet/Link.lean`**, generated by
  `etc/dsv/tools/hraft-kit-link.py` (`etc/gen-link.py --hraft-kit`, checked by the gates' `links`): all 116 of the kit's
  proofs (`hraftnet`, `rpctransport`, `service`), each `<F>.wp_proof` applied to its callees' results, in dependency
  order, results `EtcdGrove.hraftnet.…` (`hraftnet.wp_Orch`, `hraftnet.wp_Server`, `hraftnet.wp_Client`,
  `hraftnet.rpctransport.Conn.wp_Call`, `hraftnet.service.API.wp_Read`, …). The callees, written relative to the
  proofs' namespaces and `open`s, are resolved as Lean does: the kit's own results; raft's and snapstore's Links;
  Perennial's (`sync`, `time`, `strconv`); and a table for the others: Net's `net.{Dial,DialTimeout,Listen,
  Listener.Accept,Conn.*}` proofs, net/rpc's `Results` (`NewServer.wp_owned`, `Server.Register.wp_fresh`,
  `Server.Accept.wp`, `SetCodec.wp`, `NewClient.wp`, `Client.{Go,Close}.wp`), remote's `wp_Check`/`wp_ServeClient`,
  and the main tree's `EtcdGrove.strconv.Atoi_dec.wp_proof` for `Store.Restore`'s `wp_Atoi`.
- `hraftCodecLaws`, `raftRcv_raftSvc`, `apiRcv_apiSvc`, `Transport_isTransport` are used inside `Server.wp_proof`
  (over the specs it takes, now all linked), so the Link passes only specs. Nothing is PENDING: S6's
  `API.Read.wp_proof` is linked (`Server`'s `wpRd`, `Sys.try`'s read path through `readCall_law_holds`).
- A result stated under remote's `[NaInvG GF]` (`wp_Client`, `wp_remoteCheck`, `wp_Orch`) or raft's
  `[ThreadBoundLe GF (2 ^ 28)]` (`wp_Server`) takes it as an instance, as vr's kit Link does.
- Trust base (`etc/tcb-collections/dsv-hraft.txt`, roots `^Dsverify/Proof/github_com/hashicorp/`, now with the kit's
  Link): no axiom, no `sorry`; the one addition is net/http's `opaque godebugHttpmuxgo121` (net/rpc imports net/http),
  as in the other net/rpc kits' collections.
- Left: the closed theorem (done: "The top level" below).

## The top level (branch `hraft-top/2026-11-28`): `hraft_nocrash_robust`

- **`TopLevelRobustness.lean`** (`Proof/.../hraftnet/`): dsv-epaxos's `robust_of_distProtoLisRBTT` (no wildcard
  listener; `hraftStepBound` steps, `hraftThreadBound` threads per machine, each machine's main thread's token),
  `ReceiptBoundLe GF (2 ^ 62)` from the step bound, `ThreadBoundLe GF (2 ^ 28)` from the thread bound;
  `hraft_start` at the start; each machine's boot by `wp_bootR` from its first-run boot and its `main`'s spec.
- **The shares and the heap (S5g's open point)**: the shares (`orchShare`, `cliShare`, `srvShare`) are stated over
  a `HeapGS`, as raft's `gprot` vocabulary they are written in is (`Inv`, `srvOwn`, ...; `HK`, `drawInv` over them),
  and the bridges' start has only the global `G`. Chosen: (a), run `hraft_start` at a heap of its own,
  `atStart lctx G` (`StartAt.lean`: `G` with arbitrary local names `anyLocal`, built from `remoteGF`'s
  `GooseGpreS`; never a machine's), and convert each share to the machine's heap (`srvShare_at`, `cliShare_at`,
  `orchShare_at`). Craq/vr/gryff state their kit vocabulary over `G` (option (b)); here that would restate raft's
  `gprot` definitions (418 lines, imported by all of raft's proofs) and the kit's over `G`, a rebuild of the whole
  raft proof for a top-level concern. What the conversion needs: `with_unfolding_all` (`gprot`'s `Inv`, `srvOwn`,
  ... are `@[irreducible]`; a plain `rfl` timed out); the orchestrator's share conjunct by conjunct, since unfolding
  all of it unfolds `budUnits a orchBud`, a recursion `3 * 2 ^ 20` deep (the kernel times out), and remote's pending
  library through its model only (`regS_M_at`: `regS`'s representation is a heap's points-to, so `regS` itself
  differs between the heaps; `pendCtx`/`pendLib` read only `regS.M`).
- **The boot**: `BootLinked.lean` (hand-written, craq's): `boot_hraftnet`, `hraftnet`'s first initialization, whose
  second import is net/rpc's first run (`net.rpc.wp_init_first` over `NewServer.wp_owned`), returns net/rpc's
  `codecUnset`; `BootTable.lean` and `BootCmdsLinked.lean` generated by kitgen (`etc/dsv/hraft.py`'s `boot`; owned
  packages `hraftnet` and net/rpc), every command's `wp_boot`.
- **`Mains.lean`**: each command's `main` from its share, the codec unregistered (and, for a server, its thread
  token); the packages' facts the callees take (`hraftnet`, `sync`, `log`, net/rpc's mutex and server variables,
  `rpcInit_access`) from the command's.
- Counts (`etc/theorem-loc.py hraft_nocrash_robust`): see `notes/STATUS.md`'s entry.

## hraft_robust: R0 (branch `hraft-r0/2026-11-28`; approved by zeldovich, 2026-11-28, #48)

The plan: `/shared/tmp/ps2/hraft/PLAN-ROBUST.md`, decisions (a)-(g) asked on #48 (7237258330). R0 is the Go
and the statement, with no proof; nothing of it lands before coordinator-E approves the packet on #48.

**Bug tests** (`issues/hraft-harness/run.sh`, against v1.8.0 `0f543c0`, `main` `dd4346d` and the fork): each
fails at both upstream revisions and passes on the fork with its fix.

| issue | test | upstream | fix (branch `hraft-r0-fixes/2026-11-28`) |
|---|---|---|---|
| `issues/hraft-restore-committed-logs-config` | the lab's `repro-restorecommitted` | #728 (PR #731) | the lab's reference `0001`: `NewRaft` scans every entry after the snapshot, the latest configuration committed if the restored commit index reaches it |
| `issues/hraft-installsnapshot-crash-keeps-log` | the lab's `repro-installcrash` | #721 (fails there without a crash) | the lab's reference `0002`: `NewRaft` finishes the discard when the log holds entries at or below the snapshot but not its last entry |
| `issues/hraft-persistvote-torn-vote` | new: B's stable store imaged before each write of its vote, B restarted from each; and the second vote write failing (R1's §5.2) | **confirmed**; #746 (Antithesis, open), PR #747 | `LastVoteCand` written before `LastVoteTerm` (PR #747's order, coordinator-E 7237272902/7237516368: the order the proof needs) |

The fixes change raft's `NewRaft` and `persistVote`, so `hraft_nocrash_robust`'s proofs of them must be redone
with them: they are on their own branch, off this one, to land with R4/R5's re-proofs (or as a stage of
their own), not with R0.

**The kit (Go).** `hraftnet` is unchanged (so is `hraft_nocrash_robust`'s program, but for the fixes above).
New:
- `examples/hraftnet/disk`: `Disk` (raft's `LogStore`, `StableStore`, `CommitTrackingLogStore`: the log a
  partial map kept by index, `LastIndex` the highest index held, the stable keys as association lists, a staged
  commit index written with the next `StoreLogs`), every change rewriting `dir/raft` whole with
  `durable.Write`; `Snaps` (`snapstore`'s single retention), `Close` writing `dir/snap` (metadata, bytes and the
  next ID); `Fresh`/`FreshSnaps` (empty, written), `Open`/`OpenSnaps` (decoded, an error on a missing or
  undecodable file); a hand-written codec (`codec.go`). `AppendedAt` is not kept. `disk_test.go`: reopen
  round trips.
- `examples/hraftnet/rserver`: `ServerR(id, dir)`, Server's program over `disk`, `RestoreCommittedLogs` drawn
  per start; the first start (no marker `dir/n0`) waits for n0, starts from `Fresh` stores, bootstraps if
  `id <= n0`, writes the marker last and only then acknowledges n0 (`awaitConfDurable`); a restart opens the
  stores and acknowledges resends of the marker's n0. Server's unexported helpers are copied into
  `helpers.go` (unchanged), since `rserver` is a package of its own to keep `hraftnet` as it is.
- `cmd/rserver1..6` (hand-written, not kitgen's: kitgen's roles are the no-crash `system`).
- The translation: `examples/lib/durable` with its bodies into `Dsverify/` (project `durable`'s third part,
  KvRaft's configuration), `disk`, `rserver`, `cmd/rserver*` in project `dsv-hraft` (`etc/dsv/hraft.py`; its
  lean roots map `durable` to `Dsverify` and `os`, `path/filepath` to the main tree's). No goose `.toml`, no
  `[[skip]]` or names-only entry, no `TrustedCode`. `gen-init` has no configuration for the new packages yet
  (R3/R6).
- Tests: `examples/dsverify/hraftrobust`'s `TestRobustCrash` (the robust harness: the servers restartable, each
  in a group of its own, killed with `SyncFS` or power loss; `covmachine rserver<id> DIR` prints what `DIR`
  holds before each start).

**The statement.** `hraft_robust.spec` in the same `TopLevelRobustness.lean` (its header: what it says, the one
premise, the extensions, the trust), over `TopLevelCrashDefs.lean` (hand-written: `bootFs`, `crashServers`,
`stableMachines`, `fsOf`, `hraftDataDir`; kitgen's `TopLevelDefs.lean` unchanged): `Robust (crashServers σ)
(stableMachines σ) g hraftThreadBound hraftStepBound` over `kvraftExts`, premise: `/var/lib/hraft` an empty
root on each server's machine. Witness: `hraft_robust.premisesSat` (`TopLevelWitness.lean`). Built on the VM.

## hraft_robust: the kit's and the fork's Go changes (approved by zeldovich, 2026-11-28)

Every Go change `hraft_robust` rests on, beyond upstream v1.8.0 and the no-crash kit (`## Deviations from
upstream v1.8.0`, the S-stage kit changes above):
- **Fork fix 1** (#728): `NewRaft`'s configuration scan from `snapshotIndex+1`, the latest configuration committed
  when the restored commit index reaches it (`issues/hraft-restore-committed-logs-config`).
- **Fork fix 2** (our #721 fix): `NewRaft` finishes an interrupted install's discard
  (`issues/hraft-installsnapshot-crash-keeps-log`).
- **Fork fix 3** (#746, PR #747's order): `persistVote` writes `LastVoteCand` before `LastVoteTerm`
  (`issues/hraft-persistvote-torn-vote`).
- **Fork fix 4** (found by the proof, R4a): `NewRaft` raises `lastLog` to the restored snapshot's last entry when the
  log store ends below it, as `installSnapshot` does (`issues/hraft-restart-empty-log-config-rollback`).
- **The crash kit** (R0, above): `disk`, `rserver.ServerR` (marker `dir/n0` written last, ack after persisting n0,
  `Fresh` stores on a first start, `RestoreCommittedLogs` drawn per start, restart over `Open`), `cmd/rserver1..6`.
- **R6's reorder** (`3aad4b7b9e`): `ServerR` creates the transport, the rpc server and registers the receiver
  after `readN0`/the n0 wait (both paths), not before: the proof names the drawn protocol at `rpctransport.New`
  (no behavior change: nothing is served before `Accept`).

## hraft_robust: L2 (landed 2026-11-28)
Raft re-proved over the crash state (R2-R5), the disk (R3), `RestoreCommittedLogs` either way (rcl), the snapshot
Close's crash law (sw), the kit's Link with the disk and the bodied `durable` copy, `rserver`'s helpers and the
`cmd/rserver*` boots (kitgo), the thread-bounded crash bridge `Net.robust_of_netFsBootT` and `hraft_robust_of`
(r7). Left: R6 (`rserver.ServerR`, its per-generation crash cell, `rsrvPc_first`/`rsrvPc_crashBoot`), then
`hraft_robust` itself. State: `/shared/tmp/ps2/hraft/robust/HANDOFF.md`.

## hraft_robust: proved (R6, R7; 2026-11-28)
`theorem hraft_robust : hraft_robust.spec` (`Dsverify/Proof/.../hraftnet/TopLevelRobustness.lean`): `hraft_robust_of` at the
restartable server's precondition `rserver.rsrvPc`, its first generation `rsrvPc_first` and every generation's
`rsrvPc_crashBoot1..6` (`rserver/BootLinked.lean`). The server (`rserver/`): `ServerR`, `readN0`, `awaitConfDurable`, the
per-generation invariant `rgInv` (phases from the unmarked first start to the armed raft, credits banked, the stores booted by
the caller), the crash wand `rg_crash` (`diskCrash_nv`, `snapsCrash_nv`, durable's crash of `dir/n0`, `raft_crash*`,
`dead_fire`, `dead_snapfire`, `dead_discard_empty`, `dead_compact_lo`, `dead_voteCandV`, `dead_vacant`) and the heap-free crash
state `deadCoreH` kept between generations. Raft side for it: the exact-`FirstIndex` flag `RCtx.fx` (every stored key ≥ lo,
`DurNames.lo`), the delete ranges in `logWin`, `snapWin`'s pending-close record. `#print axioms hraft_robust`: `propext`,
`Classical.choice`, `Quot.sound`, `net.http.wp_initialize'`, `net.rpc.wp_initialize'` (as `hraft_nocrash_robust`).

## Appends: porcupine over a list (#48, coordinator-E 7243076994; approved by zeldovich, 2026-11-28)

Upamanyu's requirement: a register cannot show a committed command applied twice (two identical puts leave
the state of one), so the check is over a list of appends, with fresh elements. Plan:
`/shared/tmp/ps2/hraft/append/PLAN.md`; the before/after posted for Upamanyu on #48 (7243470031).

### The kit's Go changes (A0)

1. **`Model()` is a list with pending appends** (`kit.go`): `State{Log []string; Pend []pend}`, `pend{V; At}`.
   A known append adds `in.V` at the end of `Log`; an unknown one joins `Pend` at `At = len(Log)`; a read's `o.V`
   must split into 8-byte elements (`split8`) forming `Log` with some pending appends inserted, each at most once
   and after `Log`'s first `At` elements (`match`, greedy); after it `Log = r` and the pendings left have
   `At = len(r)`. `Equal` stays always false.
2. **`newGen(nc)` replaces `Gen`**: an append's element is `opID(c, k)`, `k` from client `c`'s `atomic.Uint64`
   counter (`ctr[c % nc]`: lintest's generator spec quantifies over every id), so no two appends carry the same
   element. The client count is a parameter (#47).
3. **`Codec()`**: `DecIn` refuses a put whose `V` is not 8 bytes or whose way is not 0; `EncOut`/`DecOut` write
   `V`'s length in 8 bytes, little-endian (`encLStr`/`decLStr`), not one.
4. **The state machine keeps the list** (`service/service.go`): `Store{index; log string}`; a put does
   `log = log + string(Data[9:])`; every read (all three ways) answers `{found: true, value: log}`; the
   snapshot is `index|L<log>`, `Restore` sets `log = st[1:]`. The reply types are unchanged (the rpc codec too).
5. **`remote.MaxLen` is `2 ^ 26`** (was `2 ^ 20`; `examples/lib/remote`, posted on #28): a read of the longest
   list (`5 * 2 ^ 20` elements, 40 MiB) fits a frame, so every read within the workload bound is checked.
6. **Tests** (`kit_test.go`): `TestModelAppend` (13 hand-made histories through `porcupine.CheckOperations`),
   `TestControlDup` (a store that applies every append twice is caught), `TestControlStale` (reworked: reads of
   the list as after the first append), `TestControlHonest` (the controls' fakes with a correct store are never
   caught); `TestDeployment` requires a read that saw two or more elements (`read-list>1`).
7. **`Model()`'s `Equal` is exact** (A6): `equal(a, b)` compares the two states' lists and pending appends
   (element and `At`) index by index, so porcupine merges equal states (the Go state determines the model's set:
   `Sim` is an equivalence, and a pending put's input is its element's). Proved: `wp_equal` (`ModelGo.lean`),
   `Model.wp_proof`'s `equalSpec` (`KitProof.lean`, `pendG_list_inj`).

### The proof (A1-A4)

`service.Reg` is the list's bytes (`List w8`, the elements concatenated); `regB` appends a put's element and
answers a read `(true, st)`; outputs are bounded by `outBound = 2 ^ 62` bytes. `ModelStep.lean`: kit.go's step,
pure (`goStep`, `goMatch`, `split8P`), and the Go state's invariant `GoInv`; `ModelSet.lean`: the bracket `Sim`
and the simulation; `ModelDefs.lean`/`KitProof.lean`: the Go model computes `goStep`; `service/`: the list FSM;
`KitQ.lean`: the list at the frontier, and the bound `|regOf es| ≤ 2 ^ 62` from counting the committed puts'
distinct ids (for any client count up to 8).

## The deployment value (#47; branch `hraft-deploy/2026-11-28`; statements sent to Upamanyu for review)

etcd/dist's pattern (coordinator-E's proposal, 7243317874): the kit's machines receive the deployment
as a Go value and check it first, so the top-level statements quantify over every deployment and take
no premise on it.

- **Go** (`examples/hraftnet/deployment.go`): `Deployment{Servers []Member{RPC, Conf}; Clients []string}`,
  `Addrs()`, `WellFormed(d)` (1..`MaxServers` = 255 servers: `configure`'s one-byte size and rserver's
  one-byte marker; 1..`MaxClients` = 8 clients: an element names its client in its top byte and the
  list's length bound holds for at most 8; every address `AddrOk`, distinct), `AddrOk`/`decimal`
  (etcd/dist's, copied), `KitDeployment()` (the old six servers and five clients). Entry points
  `Server(d, i)`, `Client(d, c)`, `Orch(d)`, `rserver.ServerR(d, i, dir)`: each returns at once if `d`
  is not well formed (or the index is no machine's), else runs the old body over `d` (`server`,
  `client`, `serverR`; raft server ID `i + 1`). The constants `NS`/`NC` and the address functions are
  gone, and so are the per-machine commands `cmd/*` (and their Lean packages). `chooseN0(n)` now draws
  the first configuration's size from 1..n (was 3 or 5), so no lower bound on the servers is needed.
  Tests: `TestWellFormed` (random deployments of every size, edge sizes, malformed ones),
  `TestBadDeployment` (every program returns), `TestDeployment` over random deployments (1-7 servers,
  1-8 clients).
- **The statements** (`Spec/.../hraftnet/TopLevelRobustness.lean`): `∀ d σ g`, the machines
  `hraft_dist.machines d σ` (orchestrator `σ 0`, client `c` at `σ (1 + c)`, server `i` at
  `σ (1 + nc + i)`; `TopLevelDefs.lean`, hand-written, no longer kitgen's), each `pkg.initialize' #() ;;
  entry(deploymentLit d, i)`; one `Assumptions` per package (`hraftnet`, and `rserver` for the crash
  theorem). `hraft_nocrash_robust` lost its `DistDeploy` premise (the addresses are the programs'
  check; the network's start is `Robust`'s own). The corollaries `hraft_nocrash_robust_kit` and
  `hraft_robust_kit` restate the statements at `kitDeployment`, the twelve machines spelled out at the
  old indices.
- **The proof**: `DeployDefs.lean` (`D.srvA`, `D.cfgA`, `D.addrs`, `D.WF`, `deployRepr`); `HK` carries the
  deployment and its well-formedness (`K.D`, `K.hD`), and every kit definition that named the constants
  is over `K.D` (`kitSS`, `γsOk`, `drawInv`, `drawPre` over every size `1..ns`, `N0Ok ns`, `confProtos γc D`,
  `peersUpTo sa n`, `sidsUpTo ns`; `sidOf` injective below `2 ^ 63`, from `strconv`'s round trip); the
  start allocates one raft protocol per size `1..ns` (`alloc_family`). `WellFormed`'s spec returns
  `decide D.WF`; the literal `deploymentLit d` evaluates to a value holding `d` (`wp_deploymentLit`, over
  the generic slice-literal lemmas moved out of etcd/dist into `Proof/SliceLit.lean`). Each machine's
  program from its share (`ProgsLinked.lean`; rserver's `rsrvPc_crashBoot`); a malformed deployment by
  the same bridges at no address, every machine returning after its check (`wp_*Prog_bad`,
  `rserverBad_crashBoot`).

## Antithesis's patches R1-R5 (#68 H2b, 2026-11-30)

The fork takes Antithesis's five patches (`antithesishq/hashicorp-raft-formalized`, `antithesis-fm/patches/`
at `abcc6e4`) in their form (the project lead's decision; notes/hraft-antithesis-plan.md, "H2b"), one
commit per patch: R1 theirs (adds `state == Leader` to our term-only checks), R2 ours is line-for-line
theirs, R3 as is, R4 (a, b, e, f, g) theirs, R5 theirs ("only forward": the commit index no longer moves
back; `i68_commit_test.go` now passes, untagged). **R4 (c): ours kept** (the lead's decision): our rule is a
strict fix of theirs, also rescanning for a newer configuration
(`issues/hraft-installsnapshot-drops-newer-configuration`), identical on what their model observes (no
membership changes). Their `setLastLog(0, 0)` after a discard is not taken (ours sets the snapshot's last
entry); `getLastIndex`/`getLastEntry` agree; whether a raw `getLastLog` reader changes any observable step is
not determined. **R4 (d): ours**, the same requests acked (`snapIdx <= lastApplied`, the proof's `applLb`).
