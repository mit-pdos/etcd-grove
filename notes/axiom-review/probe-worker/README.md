# Peer probe worker review

This is a conditional proof on a review branch. Run from the repository
root on the build VM.

```
p=notes/axiom-review/probe-worker
lake build +Proof.github_com.xiang90.probing.Init $(sed -n 's/^import /+/p' "$p/ProbeCheck.lean")
lake env lean "$p/ProbeCheck.lean"
lake env lean "$p/DirectDecode.lean"
lake env lean notes/axiom-review/probe-worker/RegistryBoot.lean
GOTOOLCHAIN=go1.27.3 go test -race -count 20 notes/axiom-review/probe-worker/probe_test.go
```

The theorem `rafthttp.addPeerToProber.direct` in ProbeCheck.lean
composes registration, both goroutines, the HTTP reader and the
[generated Health decoder](DirectDecode.md). Lean reports only its
three standard axioms and the existing `http.RespCloseAny_implOk`.
The decoder specialization itself uses only the standard three.

The theorem proves `addPeerToProber.directSpec`. Compared with the
ordinary spec, its caller also supplies `codecDirect`, a persistent fact
obtained when a process leaves the codec registry empty. The registration
proof passes it to AddHTTP, which can give the same fact to every forked
worker. No HTTP method has to know about JSON registration.
`rafthttp.Transport.AddPeer.direct` checks this composition at the ordinary
AddPeer interface with the usual callee specs and three explicit method
contracts. Its printed axiom set matches that of the registration proof.

* `literalImpl` must allow the literal probe path and return the original
  Background context. Existing NewRequest admits only two other literal
  paths, and a request produced by WithContext also satisfies reqOwn.
* `tripImpl` needs a response or a transport error from the peer's concrete
  transport. The URL proof supplies a plain host, a fixed path, no headers,
  an empty body and the names-only request predicate. It also supplies
  the protocol and proxy facts for the actual host. The worker uses the status text
  for diagnostics. Only a 200 reply needs fresh reader permission.
* `timeSpec` covers UnmarshalText on a temporary zero time with a fresh
  byte copy. The generated decoder installs it only on success.

## Address registration and method witnesses (2026-12-28)

This review continues from `3c72df12348`. It takes the address premise of
`addPeerToProber` on `31416eb0e7b` (#102 comment 8068917929).
`Transport.AddPeer_core` recovers `httpProtoAt` from the peer registry
for both probers. The registration code gives the persistent premise to
AddHTTP and hence to the worker. At each tick `probing.probeAddr` picks
the host using the same list index as the worker's slice read. This also
covers the first tick after a failed probe changes the pinned index.
`tripImpl` now requires the registered protocol and the process's
permission to dial directly at precisely that host.

Run `bash notes/axiom-review/probe-worker/check_witness.sh` for
`ProbeCheck.lean`, both timestamp witnesses and `ProbeWitness.lean`.
The existing net/http consistency models suffice for both HTTP methods.
In this interpretation the probe URL needs no escaping and the model's
request context predicate holds trivially. Its transport always fails the
dial, so it never constructs a successful response. The timestamp method
lemma gives exactly the worker's `timeSpec` under the stated body and
method pin. These checks only use Lean's three standard axioms. No
witness is installed as a method. The three method contracts remain
premises of the registration and distributed proofs.

Since the selected address is registered and dialed directly, the
transport contract can use the ordinary HTTP response body types.
This revision restores `Code/net/http`, `GeneratedProof/net/http`,
`Code/net/http.toml` and `TrustedCode/net/http.lean` to `244a2f5791a`.
The trust comparison at the end describes the older review at
`3c72df12348`. Its counts need to be recomputed for production.

## Checking the server links

`server_link.py` prints a scratch Lean module using the generated server
`Link.lean` and the hand-written `StartLentLinked.lean`. It replaces the
registration call with `addPeerToProber.direct` and passes its three
contracts as arguments along the affected call paths. It checks both
`applyConfChange` and `applySnapshot`, including the crash snapshot path.
Both source files and the production link generator remain untouched.

```
p=notes/axiom-review/probe-worker
python3 "$p/server_link.py" > .lake/ProbeLink.lean
lake build $(sed -n 's/^public import /+/p' .lake/ProbeLink.lean)
lake env lean .lake/ProbeLink.lean > .lake/ProbeLink.out
python3 "$p/server_link.py" --baseline > .lake/ProbeBefore.lean
```

Run the last generated file with `lake env lean` in a built checkout of
the review base `244a2f5791a`. Each of the 18 queries prints the original
axioms for the corresponding result. Compare the names as sets because
their order can differ.

* All 18 lose `rafthttp.addPeerToProber.implOk`. Only the registration
  proof gains `http.RespCloseAny_implOk`, already used by its callers.
* Each of `EtcdServer.wp_Start`, `wp_StartPool` and `wp_StartL` goes from
  37 to 36 printed axioms. Each theorem also takes the three explicit
  probe contracts. `#print axioms` excludes theorem parameters.

This comparison covers names on the review base. Production integration
still needs the reviewed contracts, member startup wiring and a fresh
trust comparison on the landing base, including changed statements.

## The two HTTP premises

`ofHTTP` specializes the conditional proof to the concrete method bodies.
The proposed `literalImpl` and `tripImpl` are hypotheses for review. The
registered-address contract is unchanged. The theorem
`probing.decodeProbe.direct` supplies the decoder premise using `timeSpec`.

The response exposes only StatusCode, Status and Body. A non-200 response
provides one copy of an existential precondition and a Close triple that
consumes it. The [101 test](upgrade.md) shows why a plain URL would
have been insufficient. The current precondition supplies
`httpProtoAtP`. The same argument as `http.cliBodyTyOk` applies
(`Proof/net/http/Boundary.lean`). The registered server cannot return
an Upgrade response. The worker calls RoundTrip directly, so the
`Client` timeout wrapper is also absent. The proposed contract limits the
body types to `noBody`, `*body`, `*bodyEOFSignal` and `*gzipReader`.
No new Go type, method or import is needed in net/http.

For 200 the transport supplies a closer and a fresh reader whose state is
private to the decoder. Each read can use all of the destination as scratch
and can return bytes and an error together. There is no progress guarantee.
After a read returns no bytes and EOF or unexpected EOF, subsequent reads
cannot yield bytes. This matters when the decoder fetches again after a
number. In Go 1.27.3, see net/http/transport.go lines 3250–3271 for
bodyEOFSignal and 3346–3373 for gzip initialization errors, and
compress/gzip/gunzip.go lines 245–284 for gzip read errors. The reader
does not grant a protocol fact, a byte limit, or a prediction of contents.

`fetchOfRead` instantiates the translated `Decoder.fetch` proof with
the 200 response reader. It covers buffer compaction, growth, retry on
zero bytes with no error, and a final read that returns data and an error
together. An empty EOF becomes unexpected EOF. Other errors keep their
pointer typing for Go equality. The existing connection proof and this
one share the same allocation and copy steps.

`Decoder__badStart_reader.lean` derives the first Decode’s fetch size bounds
from the live slice and its capacity. It also proves the malformed-prefix
path. After an initial comma or colon, the temporary cursor skips whitespace
and may reach the end of several consecutive buffers. The loop restores the
whole buffer before each fetch. A read error ends the loop with a JSON syntax
error. `badStartOfRead` checks this path with the HTTP reader and proves the
caller can use the resulting error for diagnostics.

`ScanFirst.lean` proves that on Done the signed indices in the first
readValue select one nonempty valid JSON value, even before EOF. The
proof skips the leading whitespace, shifts the scan to offset zero, and
cuts off anything after the value.

`readValueOfRead` applies the entire translated `readValue` loop to the
200 response reader. It takes a Scan field satisfying `scanOk JsonScan.scanF`.
Each iteration retains all bytes read so far and the reader state agrees
with the EOF flag. After a number at EOF, another fetch can return an error
or keep retrying, but it cannot produce data. This rules out the explicit
unsupported case in the Go model. A successful call returns an owned valid
JSON slice. Every returned error supports the probe’s diagnostics. Lean
reports only propext, Classical.choice and Quot.sound for this theorem.

The direct decoder proof gets the Scan field from the unregistered
`decoderCodec` path. The worker retains the separate Close permission
while Decode consumes the reader. It closes the response even on a
read, syntax or destination error.

## Establishing an empty registry

`RegistryBoot.lean` checks the first call to the actual JSON initializer.
The lock owns half of the registry cell. A server that will never register a
codec can make the other half permanently read-only at nil. Each worker can
then prove that the value read while holding the lock is nil and give the
lock its half back. A process that registers a codec needs the writable
half for `SetCodec` and must keep its existing initialization proof.

The ownership argument is independent of the scanner change in #102.
`Transport.Start` takes this process's observation and saves it with the
two probers in `trProbers`. Each `Transport.AddPeer` opens that predicate
before registering pipeline and stream probes. This works for later peer
additions too. Remove and Stop can forget the observation. The extra fact
is never part of the durable image. After a crash the replacement process
must obtain its own fact from its new initializer.

To check the individual server construction proofs with the observation
as an explicit input, run these targets together.

```
p=Proof.go_etcd_io.etcd.server.v3.etcdserver
d=Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash
lake build +$p.NewServer +$p.NewServerR +$p.NewServerLent \
  +$d.skel.NewServerFreshCore +$d.restart.NewServerRestartCore \
  +$d.restart.NewServerRestartCoreSel +$d.m1.NewServerRestartCoreSelRt \
  +$p.api.rafthttp.TransportRemove +$p.api.rafthttp.TransportStop
```

These are conditional proofs. The generated production server link still
expects the original registration proof. The guarded, linked constructors
and their callers need the same startup input when that link is replaced.

## Why close alone on a failed probe

With Go 1.27.3 and a standard HTTP/1 transport, the local test gets
`*http.readWriteCloserBody` on 101 with an Upgrade header, even though
the request was a plain GET. A 200 and a 503 with no data both returned
`http.noBody`. All 60 cases passed under the race detector. The existing
registered-address rule excludes an Upgrade response. A plain URL alone
cannot justify applying that rule. On a non-200 response the worker only
closes the body and records failure. The contract asks for exactly one
Close on that branch.

Registration and Status take the map lock separately. A duplicate
registration leaves the existing target in place. Removal in between can
produce a lookup miss or a different target. Once selected, the monitor
keeps the selected status's own measurement mutex and stop-channel
observation, without owning the right to close the channel.

## Finding the first call

Run `python3 notes/axiom-review/probe-worker/first_json.py` from the repository
root. The check uses the translated initializer's execution order and skips
each earlier import only if its transitive imports exclude `encoding.json`.
For a fresh package table, the distributed etcd server reaches JSON through
`etcdstart → v3rpc → membership`. The single-process etcd and Kubernetes
programs take this same path through `restartN` and `cluster3`, respectively.
The distributed Kubernetes proof runs the etcd server as a separate process.

## Checking the distributed server initializer

Run with the package tables generated for this branch.

```
python3 etc/gen-init.py --check
for root in etcd.dist.server etcd.all k8s.all; do
  srv=Proof.github_com.mit_pdos.etcd_grove.examples.$root
  lake build +Proof.runtime.InitEmpty +$srv.InitLinked +$srv.PkgTable || exit 1
  python3 notes/axiom-review/probe-worker/server_boot.py "$root" > .lake/JsonBootServer.lean || exit 1
  lake env lean .lake/JsonBootServer.lean || exit 1
done
```

The script defaults to the distributed server. For each root it generates
a scratch Lean proof using the existing initializer proofs and that root's
package table. It leaves the source files alone.
The last three axiom lists compare `wp_server_direct`, `wp_server_fresh`
and `wp_initialize'`.

The key step is to strengthen the package table only for this program.
For each package on the first import path from the root to JSON, the entry
records `codecDirect` alongside the usual package fact. On first use the
initializer establishes both. A repeated call gets both from the table.
`wp_server_fresh` uses `ownInitializing_of_empty` to start from the empty Go
package state and the usual metric registration rights. It returns the
ordinary initialized package fact and the persistent registry observation.

For each import preceding the call on the path, Lean checks the package
table equations for that import and its dependencies. After the call, the
caller has persistent evidence that the registry is empty. It can forget
the extra table facts, run the remaining imports with their ordinary
proofs, and restore the stronger table with the same evidence. Both
conversions preserve the list of pending registration rights.

## Checking a member across crashes

From the repository root on the VM, run

```
bash notes/axiom-review/probe-worker/check_member.sh
```

This builds the imports, checks the initializer and server links in
parallel, then uses both in the general member proof from `ThmA.lean`.
The Lean sources and outputs are in `.lake/MemberReview/`. The script
also builds the ordinary distributed `MainDeployment`,
`MainDeploymentLogger`, `MainLogger` and `NewServerDist` proofs with the
registry fact as a startup resource.

In the crash proof, `wp_server_fresh` obtains the fact from each process's
own empty package state. The run passes it in `Rg` to MainLogger and
supplies it with the package fact to `hLaws.newServer`. The scratch
module reuses the original crash handler verbatim. The disk predicate,
generation slot and next process's starting resources are unchanged.

The result is conditional. `member_boot.py` adds the three probe contracts
for each local execution and gives the implementation of the NewServer
law the extra read-only evidence. The ordinary and lent start proofs use
those contracts. The next check exercises the concrete constructors and
their callers separately.

For the comparison on `244a2f5791a`, import
`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA`
in a built checkout and run

```lean
#print axioms Perennial.EtcdGrove.etcd_dist.member_crash_boot_R_any_at_input
```

The printed set falls from 92 to 91. Only
`rafthttp.addPeerToProber.implOk` disappears. The separate responder
assumption `probing.NewHandler.implOk` remains. The count excludes the
method premises and the disk interface laws. This check stops at one
member. Production integration still requires the reviewed contracts,
integration of the concrete laws, the generated initialization and link changes, and
the cluster theorem checks.

## Checking guarded first boot and restart

After `check_member.sh`, use a second built checkout of `244a2f5791a`.
In that checkout build the original guarded proof if needed.

```bash
lake build +Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
```

From the review checkout run

```bash
bash notes/axiom-review/probe-worker/check_guarded.sh /path/to/built-base
```

The script checks the base tree and writes scratch modules under
`.lake/GuardReview/` in the review checkout. The two checkouts are needed
because the guarded constructors indirectly import the production server
link, which still uses the old unconditional registration proof.

* On the base, `GuardInterface` copies the review's registry predicate,
  its persistence proof and the new Start specification. `GuardFresh`
  and `GuardRestart` replay the full constructor proofs. Both accept
  `#Hcodec` next to `#Hnet` and use it at the call to `Transport.Start`.
* `GuardLaws` passes that evidence through the guarded first-start and
  image laws. `Stage1.guardNewServer` combines them at the live deployment's
  inputs with Raft enabled. It takes Start and AddPeer for each process
  as explicit hypotheses. The base's other callees are unchanged.
* On the review tree, `GuardReview` checks by reflexivity that the copied
  Start specification agrees with the updated specification. It proves
  the two method contracts for each process from `ProbeLink` given the
  same literal GET, RoundTrip and time parser hypotheses as the member
  crash proof.

The baseline `GuardBefore` combines the original two laws at the same
inputs. Its 50 printed axiom names compare with 43 for the guarded laws
and 26 for the transport proof. Their union has 49 names. Only
`rafthttp.addPeerToProber.implOk` drops out. The union is a diagnostic
across two builds. Hypotheses do not appear in the counts. The cluster check below consumes the guarded laws and checks the
running writer as well.

## Checking the cluster and the top-level crash theorem

Use the same two checkouts as above. Build the original results in
`244a2f5791a` if needed.

```bash
m1=Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1
lake build "+$m1.Results" "+$m1.MaintRobustLinked"
```

In the review checkout after `check_member.sh` and `check_guarded.sh`, run

```bash
bash notes/axiom-review/probe-worker/check_cluster.sh /path/to/built-base
```

**Why startup alone misses a dependency.** The guarded `start_guarded`
proof accepts generic start proofs but builds the running server from
the pinned writer instead. That writer can add peers after startup via
conf changes and snapshot installation. Changing only the constructors
and the generic start proofs left `addPeerToProber.implOk` in the cluster
theorem.

The check writes its generated sources and Lean logs to
`.lake/GuardReview/`. It uses the following proof steps.

1. `GuardWriter` replays the running apply, batch, snapshot and start
   proofs with explicit AddPeer, applyEntries, applySnapshot and
   applyConfChange premises. Both pinned starts consume these premises.
2. `GuardDisk` supplies the guarded starts and the joint NewServer proof
   to the image laws. `GuardBoot` rechecks initialization against the
   base checkout's import order and package table.
3. `GuardCluster` instantiates the member crash proof with these laws
   and checks the Maintenance cluster. `GuardSafe` checks the ordinary
   deployment modes, malformed deployment branch, Maintenance clients
   and direct client programs. Its main result is
   `guardSafe (hAPI : guardAvailable) : etcd_robust.spec`.
4. `GuardMethods` checks the same `guardAvailable` formula on the review
   tree using `ProbeLink`. This proof needs literal GET construction,
   RoundTrip and the time parser for each process. These remain hypotheses.

The script compares fully qualified names printed by Lean. The methods
proof prints 41 names. The last column takes the union of those names
and the corresponding conditional proof's names.

| Original theorem | Base | Conditional proof | Union with methods |
| --- | ---: | ---: | ---: |
| `clusterStartDCC_maint` | 155 | 151 | 154 |
| `etcd_safe` | 198 | 194 | 197 |
| `etcd_robust_clientList` | 160 | 156 | 159 |
| `etcd_robust_mixed` | 160 | 156 | 159 |

Each union loses only `rafthttp.addPeerToProber.implOk`. The responder
`probing.NewHandler.implOk` remains. The comparison excludes hypotheses.
The two builds share the source of the method contracts but their
imported predicates and package tables can differ. Production still
needs a single build with the approved HTTP, time and JSON behavior,
generated initializers and server links, and a fresh trust audit.

## Checking the probe and crash theorem together

Use this check for the complete conditional proof. The earlier split
checks help isolate failures. From the review checkout on the build VM, run

```bash
p=notes/axiom-review/probe-worker
bash "$p/check_joint.sh"
```

The script builds the member link and initializer, prints a fresh
`.lake/JointReview.*` directory and checks 251 modules under it. Set
`JOBS` to control concurrent Lean processes (default 8). To repeat the
name comparison, pass the earlier `.lake/GuardReview/GuardBase.out` to
the script as its optional argument. No baseline module is imported.

The production links still call unconditional methods. `joint.py` gives
each affected module a fresh import name, keeps the definitions and
helper proofs needed here, and omits unrelated corollaries and superseded
startup and writer proofs. It imports `ProbeLink` and `ProbeBoot` from
the review checkout. Both constructors, the running writer, the disk
laws, and the cluster therefore use the same package table, JSON registry
and transport predicates. The replay checks these selected paths only.
It does not build every original caller of a changed method.

In `GuardSafe.lean`, `probeSafe` proves the existing `etcd_robust.spec`
by applying `guardSafe (guardMethods hAll)`. The premise `hAll` requires
the literal GET, RoundTrip and time parsing contracts for each process.
`probeClientList` and `probeMixed` use the same construction. These
premises are outside the printed axiom lists. The responder still uses
`probing.NewHandler.implOk`.

### Trust comparison on the previous review at `3c72df12348`

To compare the proof dependencies, supply the printed directory and a
built checkout of `244a2f5791a` with the two baseline modules from the
previous section. The check reads the baseline in a separate Lean process.

```bash
python3 "$p/joint_audit.py" .lake/JointReview.EXAMPLE /path/to/built-base
```

The repository's TCB walker counts the scratch modules as project code.
For each changed deep fingerprint, the script prints the old and new
values and the common definitions whose own hashes changed and which
the new axiom depends on.

| Original | Review | Printed axioms | Tracked opaques |
| --- | --- | ---: | ---: |
| `etcd_safe` | `probeSafe` | 198 → 197 | 169 → 168 |
| `etcd_robust_clientList` | `probeClientList` | 160 → 159 | 169 → 168 |
| `etcd_robust_mixed` | `probeMixed` | 160 → 159 | 169 → 168 |

All three lose only `rafthttp.addPeerToProber.implOk` and the opaque
`rafthttp.addPeerToProber.impl`. No `sorry` occurs in their proof
closures. The retained axioms have unchanged shallow fingerprints.
**34 deep fingerprints change** in each comparison. Grouped by the
packages of changed definitions reached from the retained axioms, these are

| Changed definitions | Axioms |
| --- | ---: |
| HTTP `readWriteCloserBody` and its generated type definitions | 25 |
| JSON decoder and package assumptions | 3 |
| Both HTTP and JSON | 1 |
| HTTP, JSON and probing | 1 |
| HTTP, JSON, probing and Raft HTTP | 4 |

This is a comparison of the conditional proof against its base. It
grants no approval for the changed definitions. The production links
still need the three contracts, reviewed initialization and generated
code, and a new audit against the landing branch.
