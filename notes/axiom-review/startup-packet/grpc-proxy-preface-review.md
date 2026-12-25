# Review of `grpcCliPI_first` and the direct-dial condition

Target: `p2-su-preface/2026-12-24`, ae5802da320. "Run" = a Go test or a Lean check I ran; "read" = by reading.

## Verdict: SOUND WITH FIXES

The law is true of the intended reading and grpc-go obeys it under any one of the three conditions. Two gaps make
it false of some provable program and must close before it lands: F1 (`noProxyEnv` can hold for free) and F2 (the
prober). F3-F5 are smaller. I found no counterexample among the repository's existing programs.

## What the law says

Whatever `grpcCliPI Svc` allows a dialer to write on a connection to a gRPC address is a prefix of the 24-byte
HTTP/2 client preface, or starts with it.

## Findings

### F1 (blocking). `http.noProxyEnv` can be had for free

`noProxyEnv` is `Fs.EnvAll P`: "for every registration of `fsExt` **at the interpretation `fs_interp`**, P".
With no such registration it holds of any environment. Two cases:

(a) **No extension named `os`** (the question put to me). Vacuous there, but not reachable for a gRPC program.
- Importing grpc runs `internal/binarylog`'s `init`, which calls `os.Getenv("GRPC_BINARY_LOG_FILTER")`; that is
  `ExternalOp "os" "Getenv"` (Perennial `TrustedCode/syscall.lean:49`). Without an extension of that name it has no step
  (run: `getenv_stuck`), so the program is stuck in its initializer and adequacy gives nothing.
- The repository's other extension named `os`, `osFsExt` (`GooseLang/Ext/OsFs/Impl.lean:162`), has no `Getenv`
  (`IsOsStep`'s last case is `False`; read), so it is stuck too.
- The linked initializer proofs of grpc and binarylog take `[HasExt Fs.fsExt]`. `NewClient.spec` and the `Invoke` and
  `NewStream` axioms do **not**: only the initializer protects them.

(b) **`fsExt` registered with its trusted semantics, but another `ExtInterp`.** This one is a hole.
`GooseInterp` is chosen by the proof, not by the semantics or the theorem's statement; adequacy is generic in it.
Run, `RevEnv.lean`, standard axioms only:
- `interp2`: `fs_interp` with the unused global ghost type `Bool` in place of `Unit`; its two allocation laws are proved.
- `noProxyEnv_free2`: with it, `noProxyEnv`'s body holds for every environment.
- `interp2_has`: `fsExt` is registered there with `fs_semantics`.
- `wp_getenv2`: `Getenv` still has its spec there, so the argument of (a) does not apply.

So a program with `HTTPS_PROXY` set can take the third case of `grpcDialDirect`, dial through a proxy whose address is
another gRPC port, and send it `CONNECT`. I did not build that whole program proof: grpc's initializer proofs would
have to be redone at `interp2`. I see no obstacle, since `interp2` keeps all of `fs_interp`'s resources. The same
hole is in `http.proxyOk` on `lean` today, hence in the net/http axioms; it is not new with this branch.

**Fix** (positive form; `ProxyEnv.lean`, or `World.lean` beside `EnvAll`):

    /-- **The environment of the generation `L` satisfies `P`, and the program's semantics has the Linux
    extension** (at its interpretation `fs_interp`): the positive form of `EnvAll`, which holds of any `P` in a
    program that does not register the extension so. For a fact a trust-boundary spec or law relies on. -/
    def EnvIs [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors} [L : GooseLocalGS GF]
        (P : (GoString → GoString) → Prop) : Prop :=
      ∃ (S : ExtSemantics fsExt) (hX : @HasExt _ _ _ fsExt S fs_interp),
        P (fun k => @fsEnv _ _ _ S hX GF L k)
    theorem envIs_of ... (h : P (fun k => fsEnv (L := L) k)) : EnvIs (L := L) P := ⟨S, hX, h⟩

and `noProxyEnv := iprop(⌜Fs.EnvIs (L := hG.goose_localGS) (fun e => ∀ k ∈ proxyEnvKeys, e k = go!"")⌝)`, the same in
`etcd_dist.noProxyEnv` (`S5Interim.lean`).

**Users**: every place that introduces it has the extension in scope, and `envAll_of` becomes `envIs_of`: the three
`proxyEnvSet` proofs (dist server, dist client, QuePaxa), `backup/RunLinked`, `putget/AdequacyMember`. All others pass
it on. Run: with the change (`envis.patch`, 7 files, one or two words each outside `ProxyEnv.lean`) these build, and so do
`backup/ClientLinked`, `server/MainLogger`, and the top-level theorems of `dist/putget`, QuePaxa and `grpcdriver`
(`vm4.log`). Not built: `bootonly`, `crash/robust`, `putgetk`, `kvremote`, k8s and the other importers.
`EtcdVerifyOff` (`verify/Env.lean`) uses `EnvAll` too; check whether an axiom relies on it.

### F2 (blocking, known). `rafthttp.addPeerToProber.implOk` lacks its condition

On this branch it asks only `plainPeerURL`, so `GET /raft/probing` may go to a gRPC address or to a proxy that is one.
With the text of df9841fbabe (`httpProtoAt a P` for every URL) this route is closed: the prober calls `RoundTrip`, not
`Client.Get`, so it follows no redirect (read, `probing/prober.go`), and it only uses the URLs given. The law must not
land before that repair, or must land with it.

### F3. A dial route the docstring does not list: `CheckClient`

`defaultFeatureSupportChecker.CheckClient.implOk` (k8s, an axiom) runs `c.Status(ctx, ep)` for each endpoint, which
makes a **new** gRPC connection through `Client.Dial`. Its premise `checkClientOk` (`storage/etcd3/Base.lean`) says
nothing about a proxy. Run (`gok8s/`), `HTTPS_PROXY` set:

| client | first bytes |
|---|---|
| non-loopback endpoint, no option | proxy gets `CONNECT`; server nothing |
| `WithNoProxy()` | server gets the preface |
| loopback first endpoint, then a non-loopback one | both get the preface |

No provable program reaches the bad row today: the only producer is `clientv3.New`'s client, whose `clientCfgOk` has
`clientDirect`, and its endpoints are read-only afterwards (`SetEndpoints` needs them writable). That is a fact about
producers; the axiom's text does not have it. Preferred: `checkClientOk` also takes, for its client `c'`,

    (∃ (cfg : go_etcd_io.etcd.client.v3.Config) (esl : GoSlice) (eps : List GoString) (n : Nat),
      clientF c' go!"cfg" ↦□ cfg ∗ noProxyOptsAt cfg.DialOptions' n ∗
      clientF c' go!"endpoints" ↦□ esl ∗ esl ↦*□ eps ∗ clientDirect n eps)

supplied through a new conjunct of `clientCheckFields` (I did not try this in Lean). At least add to the law's docstring:

> 2b. **k8s's `CheckClient`** (`defaultFeatureSupportChecker.CheckClient.implOk`) dials each endpoint anew through
> `Client.Dial`. Its premise does not speak of a proxy; the law rests on `clientv3.New` being the only producer of
> `checkClientOk`, with `clientDirect` and read-only endpoints.

### F4. Stale trusted text

- `InvGrpcWire.lean` says of `grpcCliPI` "Trusted text, with no law" (header line 31, docstring line 503) and that no program but grpc's
  transport writes such a connection. Replace by: "Trusted text, with two laws (`InvGrpcDialOk.lean`):
  `grpcCliPI_preface` (it admits the preface, so any program may write a prefix of it) and `grpcCliPI_first` (all it
  admits is a prefix of the preface or starts with it)." `grpcSrvPI`'s "no law" stays right.
- `grpcCliPI_first`, point 2: clientv3 dials through `NewClient` only, not `DialContext`.
- Point 5 should state the obligation: "A new spec that sends an HTTP request, or that makes a gRPC connection, must take
  `httpProtoAt`, or `grpcDialDirect`."

### F5. Evidence and bookkeeping

- Nothing in the tree proves the law of `grpcCliP`; the docstring asserts it. It is short: `RevFirst.lean` (run, standard axioms
  only). Add it beside `grpcCliP_preface` as `grpcCliP_first`; whoever replaces the opaque needs it.
- `etc/tcb-baseline.txt`, `etc/model-param-allow.txt` and the collections have no entry for the law. I did not run the gates.

## 1. Ways to write on a connection to a gRPC address

| route | Go writes the preface first? | forced by the specs? |
|---|---|---|
| `NewClient`/`DialContext`/`Dial`; `Invoke`, `NewStream`; reconnection | yes if direct (run) | yes: `grpcDialDirect`, kept in `grpcConnCore`; modulo F1 |
| `WithContextDialer`, TLS or bundle credentials, stats handlers | could differ | no descriptor or spec; `connDialFactsOk` has a nil dialer and insecure credentials |
| resolvers, balancers, service config, health checks | only choose addresses or make streams | addresses must be registered |
| clientv3 `New`, `Client.Dial`, `Maintenance` | as grpc | `clientDirect` |
| k8s `CheckClient` | as grpc | by its producer only (F3) |
| raw `net` code | the program's choice | only a prefix of the preface is provable |
| `third_party/bridge` | copies its client's bytes, dials with `net.Dial` | same table on both addresses |
| net/http clients in etcd (`RoundTrip`, `Client.Get`, leasehttp, bootstrap, version monitor) | no, they send HTTP/1 | need `httpProtoAt`, which an address set for gRPC cannot have, and no proxy |
| rafthttp prober | no | **no** on this branch (F2) |
| cmux | writes nothing as a dialer | n/a |
| `crypto/tls` | `ClientHello` | this repository has no spec for it |
| grpc-gateway (`embed`), v3discovery, httpproxy | would dial | no spec, or excluded by the premises |

## 2. `grpcDialDirect`: each case is enough in grpc-go

Run (`gotest/preface_test.go`, a process per case, `HTTPS_PROXY` set unless said):

| case | result |
|---|---|
| control: non-loopback, no option | `CONNECT` to the proxy |
| `WithNoProxy()` first or last among the options | preface |
| loopback target, `Dial` (passthrough) and `NewClient` (dns) | preface |
| loopback target, manual resolver gives a non-loopback address, later another | preface both times |
| non-loopback target, same resolver | `CONNECT` |
| only `ALL_PROXY`, `all_proxy`, `GRPC_PROXY` set | preface |
| etcd client, loopback first endpoint and a non-loopback one | preface at both |
| etcd client after `SetEndpoints` to a non-loopback address | old connection: preface; `Client.Dial` afterwards: `CONNECT` |
| second connection to a server that closed the first | preface |
| `os.Setenv` before the first dial, or after only `WithNoProxy` dials | `CONNECT` |
| `os.Setenv` after a dial that read the environment (cached once) | preface |

- grpc decides from the target's endpoint when it builds the resolver, not per address (read, `delegatingresolver`).
- `SetEndpoints` then `Client.Dial` breaks it in Go, but the specs exclude it: `Client.Dial` takes the endpoints read-only.
- `Setenv` breaks it, but has no spec or model. In the example programs' dependencies only `verify` helpers call it, for other variables.
- `httpproxy` reads only the four variables; `NO_PROXY` and `REQUEST_METHOD` cannot turn a proxy on for these dials (read).

## 3. Consistency

`grpcCliPI := grpcCliP` meets both laws (run: `rev_first`; `grpcCliP_preface` is in the tree). An address's protocol is set
once, so an HTTP address cannot also be a gRPC one. The law does hide a demand: every spec that writes to an address must
exclude gRPC addresses and proxies. That is a premise of those specs, not of the law; F2 and F3 are where it is missing or implicit.

## 5. Users

- auth, auth3, authN, authlease: loopback literals, proved from the port formula. k8s/etcd3: loopback literals (the first bridge).
- dist clients, `newKubeClient`, `RunKube`, `etcdstart.NewClient`: the Go code passes `WithNoProxy()`. `grpcdriver`: loopback literal.
- etcdutl snapshot and dist backup: no option in Go; `wp_backupRun` gains the hypothesis `henvp`, and the closed theorem
  (`ClientLinked`) discharges it because its fixed initial state has an empty environment. Its statement is unchanged.
- clientv3: `clientCfgOk` is stronger, so exported (not top-level) results that take it ask more.
- Only QuePaxa's `TopLevelRobustness` file changed, and only its description. No other top-level statement gains a hypothesis or loses
  instances. QuePaxa's theorem now says nothing about a replica behind a proxy, as its text states.

## 6. QuePaxa's check

Complete: the four variables are all that `httpproxy` reads a proxy from. Early enough: it is `Server`'s first statement, the only
`grpc.Dial` in non-test code is in `StartProposers`, reached after it, no package initializer dials or sets variables, and `Client` and `Orch` make no
gRPC connection (read). `TestServerProxyRefused` passes (run).

## Not checked

The other reviewer's text beyond this law's need; the gates; a full proof of F1(b)'s program; F3's change in Lean.
Of `PRINCIPLES.md` I read only the rule headings.

# Recheck (2026-12-25)

Targets: `p2-su-envis/2026-12-24` at 4d1359381d3 and `p2-su-preface/2026-12-24` at 5dfe8d6b518 (which contains the former).
Lean runs were on the VM in my own worktree at 5dfe8d6b518, removed since. The scans cover the 309 axioms loaded by importing every
module of `Proof`, `Spec`, `TrustedCode` and `GooseLang` that declares an axiom, plus their imports. The parts (`RaftNoAx/`,
`RaftWitness/`, `Bbolt/`, ...) were not scanned.

| Finding | Verdict |
|---|---|
| F1, premise about the environment true for free | closed |
| F2, prober | open on this branch, closed by `p2-su-httpproxy` (not in `lean` yet) |
| F3, `CheckClient` | closed for the proxy; one unstated condition left (R1, not blocking) |
| F4, stale texts | closed, but for two sentences (R2) |
| F5, proof of the law and trust-base entries | proof: closed; entries: still missing (R3) |
| `lease.xS3`, `machineClockLbAny` | harmless, no change needed |

## 1. F1: closed

- **`EnvIs` is right** in `http.noProxyEnv`, `etcd_dist.noProxyEnv` and `EtcdVerifyOff`. No axiom reaches `EnvAll` any more
  (`RevClosure4.lean`, `vm10.log`). 14 axioms reach `EnvIs`: the eleven the ledger counts, plus `Invoke`, `NewStream` and `CheckClient`.
- **It cannot be had falsely** (by reading).
  - Two registrations: `HasExt` takes the first extension with the name, and so does the step relation; a second one is dead for both.
    `HasExt.sem_eq` and `interp_eq` fix semantics and interpretation, so all witnesses give one environment (`fsEnv_indep`).
  - An environment other than the one `Getenv` reads: at `fs_interp` the state interpretation (`osLocalCtx`) equates the ghost
    environment with the state's, which is what `Getenv` steps on. A proof that picks another `GooseLocalGS` has no state interpretation for it.
  - The other extension named `os` (`osFsExt`), if first, makes `EnvIs` false, not true.
- **`EnvAllFree.lean` is honest.** Its lemmas are the ones I ran, `not_noProxyEnv2` is new and shows the repaired premise fails there, and it
  builds. Its header says that no whole-program proof was written, which is so.

## 2. The two facts left: harmless

**`lease.xS3`.** Four axioms reach it: `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto`, `monitorStorageVersion.implOk`,
`monitorClusterVersions.implOk` (`RevClosure.lean`, `vm7.log`).
- Position: only in preconditions, inside the server's predicates. The posts' own predicates (`leaseTTLAt`, `leaseAbsentFrom`,
  `leaseTTLRow`, `applyErrIs`) do not reach it (`RevClosure2.lean`, `vm8.log`).
- There it is a guard: `xS3 -> fact` (`confPtrOk`, `expiryEvK`, `revokeEvOwn`, the lessor's lock invariant). If it holds for free, the prover owes
  the fact without condition, so the axiom claims less. This is the opposite direction from F1.
- The one thing that could go wrong is an invariant the axiom's Go code must restore with the stronger fact. By reading, none of the functions writes
  such state: the only later writer of `leaseConf` is `confirmLeaseClaim`, called from the primary loop only; `leaseTimeToLive` reads the lessor;
  the monitors propose `ClusterVersionSet` or update the storage version, and `revokeEvOwn` is `True` for those.

**`machineClockLbAny`.** 60 of the axioms I loaded reach it, and every one only through `time`'s package fact: with `time.isInit` and its
`IsPkgInit` instance cut out, no axiom reaches it (`vm7.log`). So the argument is about that one place, not about a sample.
- As a premise (`isPkgInit`), read for free, it drops one thing: "this boot's clock has read at least `mono`". The rest of the conjunct is outside
  the quantifier: `startNano` holds `v`, and `v + 1 = nanoOf mono`. No axiom can turn the missing bound into a false claim:
  - an axiom that takes `HasExt clockExt` has the registration, so there the fact is the real bound (`machineClockLbAny_elim`);
  - of the axioms that do not take it, only the four above reach `machineClockLb`, `machineHist` or `realTimeLb` by another way, and that way starts
    in a server predicate of the precondition (`RevClosure3.lean`, `vm9.log`); their posts state no clock reading.
  What the Go code does cannot depend on it either: `startNano` is a real global, whose points-to comes from the initializer's store of a real reading.
- As a conclusion, a weaker reading claims less.

**Others of the shape.** I searched every definition the axioms reach for a quantifier over `HasExt` or `ExtSemantics`. Besides these two there are
`clockTieX` (an existential; its universal part is a uniqueness fact that is true) and `backend.onFs` (`False` where the extension is
not registered). Both are the safe direction.

## 3. F3: closed for the proxy

- **Enough for every connection.** `CheckClient` calls `Status` per endpoint, again on each retry; `Status` calls `m.dial`, which is `Client.Dial`,
  which is `Client.dial` with `c.cfg.DialOptions` last and a target made from `c.endpoints[0]`. `clientDialsDirect` fixes exactly those fields, read-only. grpc-go
  decides on the proxy from the target, so the first endpoint is the right one to ask about. My earlier Go runs agree (`gok8s/`, `gotest/`).
- **`clientv3.New` has it** for every configuration its spec accepts: it follows from `clientCfgOk`, which already asks `clientDirect`. `newClient`,
  k8s's `New` and `ImplOkWitness` build (`vm6.log`). So neither `checkClientOk` nor the axiom is vacuous.
- **Any `hlc`: no axiom changes meaning.** I put the old definitions of `dialOptFnOk`, `grpcDialOptIs`, `dialOptsAt` and `noProxyOptsAt` beside the
  new ones at `HasLC.hasLC` and proved each pair equal, with standard axioms only (`RevHlc.lean`, `vm6.log`). `WithKeepaliveParams.spec`'s text is unchanged and
  still fixes `HasLC.hasLC`; only its hash moves.

**R1 (new, not blocking): `clientDialsDirect` does not exclude TLS.** For an `https://` or `unixs:` endpoint, or a client with `creds` set,
`Client.Dial` uses TLS, and the first bytes are a ClientHello, not the preface (by reading `credentialsForEndpoint`; not run). The three
cases of the predicate say nothing of this, so `checkClientOk` alone does not give the law's claim. No program reaches it: the fields are unexported, `New` is
the only producer, and `clientCfgOk` asks for plain endpoints and no TLS. Proposed, inside `clientDialsDirect`:

    clientF cl go!"creds" ↦□ GoInterface.nil ∗ ⌜plainEndpoints eps⌝ ∗

with the docstring "Every connection the client `cl` dials uses no proxy and no TLS". I did not try this in Lean.

## 4. F4 and F5

`InvGrpcWire.lean`: the header and both docstrings are now true. The law's docstring, sentence by sentence: the statement, points 1, 2, 3 and 5, the
environment and the consistency sentence are true. **R2**, two sentences to fix:
- Point 4, "that client is a grpc connection", is too strong: a raw dialer holding `ccDialOk` may use the bridge too. Proposed: "that client is a grpc
  connection, or raw net code (point 3), which writes a prefix of the preface."
- "It needs two repairs, and must not land before them": one of them, `p2-su-envis`, is already merged into this branch, so the text describes a state
  that is past. Proposed now: "It needs the prober's repair (`p2-su-httpproxy`, point 5) and must not land before it." When that lands, delete this paragraph and
  point 5's "but for one known gap ... with that gap closed".

F5: `grpcCliP_first` is in the tree, proved. **R3**: `grpcCliPI_first` still has no line in `etc/tcb-baseline.txt`, `etc/model-param-allow.txt` or the
collections that list `grpcCliPI_preface` (`quepaxa.txt`, `grpc.txt`). The changed axioms' hashes there also need an update. I did not run the gates.

## Overall

SOUND WITH FIXES. The law must land with or after `p2-su-httpproxy`. R1 to R3 are small; only R3 should stop a landing, since the trust-base check compares that list.
