**Request for a decision: a law that gives the right to listen at an address that serves gRPC, with grpc's protocols named.**

It is a theorem, proved with no `sorry` and no axiom of ours. We ask because it changes two arguments on which an earlier review relied (section 4, conditions 1 and 4). It is on the branch `p2-su-listenrev/2026-12-25`, off `cb3c3a8eafc`, as two commits marked "proposal, not approved": `265e085c759` (the law, the corrected comments and notes) and `9f75ab82e12` (the use).

**Reviewed** by another agent of the same team, who did not write it: sound, no counterexample; approve after the corrections, which are made here (`/shared/tmp/ps2/p2-su-audit/review-listen-law.md`). It is not a review from outside the team.

## 1. The statement
New file `Proof/google_golang_org/grpc/InvGrpcListenOk.lean`:
```lean
theorem grpcAddrAt_lisAddrProto (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := hG.goose_globalGS) a Svc ⊢ lisAddrProto a (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)
```
Its definitions, all unchanged:
```lean
-- Proof/net/ListenerOk.lean: the right to listen at `la`, whose connections follow `P` (clients) and `Q` (servers)
def lisAddrProto (la : GoString) (P Q : GoString → Proto GF) : IProp GF :=
  iprop(⌜listenOk la = true⌝ ∗
    □ (|={⊤,∅}=> lisToks NG la ∗ (lisToks NG la ={∅,⊤}=∗ True)) ∗
    □ (∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → addrProto a (P a) (Q a)))
-- Proof/google_golang_org/grpc/InvGrpcWire.lean: sealed; opaque
@[no_expose] def grpcAddrAt a Svc := iprop(addrProto a (grpcCliPI Svc) (grpcSrvPI Svc) ∗ depSlotsCtx)
opaque grpcCliPI (Svc) : Net.Proto GF        -- opaque grpcSrvPI likewise
-- GooseLang/Ext/Net/Proto.lean: the two protocols of address `a`, set once
def addrProto a P Q := ∃ γa, inv (addrN a) (addrInvP a γa P Q) ∗ lisTokInv a ∗ addrTok a ∗ regCtx
```
**What it says.** An address that serves the table `Svc` may be listened at, and its connections follow grpc's own protocols. At a valid address the right side gives back `addrProto a (grpcCliPI Svc) (grpcSrvPI Svc)` (check 1). So the content of the law is that **the two protocols are named**. That holds for dialing as well as for listening.

**No spec, axiom or definition changes.** One line is added to `etc/api/grpc.txt`: `importable Proof.google_golang_org.grpc.InvGrpcListenOk`.

**Some comments and notes would become wrong, or are already.** The first commit corrects them. Section 8 has each one, old and new. No statement of an axiom or a spec changes.

## 2. The proof
The proof unfolds the sealed `grpcAddrAt` and applies `lisAddrProto_of_addrProto`, which is already proved:
```lean
  unfold grpcAddrAt
  iintro ⟨#Hp, -⟩
  iapply lisAddrProto_of_addrProto
  iexact Hp
```
Files in `/shared/tmp/ps2/p2-su-peers/listen-law/`:
- `ListenChecks.lean`: the checks below. It opens no sealed definition, so it shows what any client sees.
- `ListenUse-reproved.lean`: the use, proved through the law. It replaces `ListenUse.lean`, which opened the sealed `grpcAddrAt` itself and so did not show that the law is enough.
- `Narrow.lean`: two narrower laws (section 6).

All were compiled on `cb3c3a8eafc` with the law in the tree. Axioms printed: `propext`, `Classical.choice`, `Quot.sound`. Check 4 and the second narrower law also use `grpcCliPI_first`.

## 3. Who uses it
- **The use:** `Stage1.etcdMain_run` (`Proof/…/etcd/dist/crash/m1/EtcdMainLinked.lean`), etcd's own `main` at a deployed member. It took `lisAddrProto cv.Client' grpcCliPI grpcSrvPI` as a separate row beside `grpcAddrAt cv.Client' Svc`. In the second commit the row is gone, from there and from `Stage1.mainNamed` (the rows our check of the preconditions does not derive). No top-level statement has this row.
- **Why the names are needed:** etcd listens through `transport.NewListenerWithOpts`, and cmux sits between that listener and grpc. So grpc's `Serve` gets a listener that is not `net.Listen`'s own. For such a listener, its approved contract (`grpcServeTokLis`) asks that the connections follow `grpcCliPI Svc` and `grpcSrvPI Svc`. Unnamed protocols cannot meet that.
- **A weaker law does not suffice.** "Some protocols, whose client side obeys `grpcCliPI_first`" would do for cmux, but not for `Serve`.

## 4. Why it exposes no more than the reviews allowed
**Condition 1: the protocols are unnamed outside grpc. This law changes it.**
Set in `notes/axiom-review/grpc-clipi-preface.md`:
> There is no `addrProto` agreement law, and `grpcAddrAt` stays sealed. So the existentials cannot be identified with `grpcCliPI`/`grpcSrvPI`, and no other law can be applied to them.

With the names, a client can apply every law of `grpcCliPI` and `grpcSrvPI`. `grpcCliPI` has two, both approved: `grpcCliPI_preface` and `grpcCliPI_first`. `grpcSrvPI` has none. Conditions 2 to 5 say what that gives.

The names were not secret before. Whoever sets a fresh address may already set grpc's protocols and hold them by name (check 2). This law extends that to a holder of `grpcAddrAt`.

**Condition 2: a raw dialer writes a prefix of the preface and no more.**
Same review, caveat 1: "the axiom actually permits every prefix of the preface, including the empty write".
- *Still so.* `grpcCliPI_preface` is the only law that permits a write. `grpcCliPI_first` only yields a fact.
- *Check 5.* The protocol "a prefix of the preface" meets both laws, and with it a dialer can write nothing longer.

**Condition 3: a raw program that accepts there writes nothing.**
Same review: "Nothing gives `□ Ps cn _` […] it writes no byte […] So it is a silent acceptor: it can read, close or hold the connection, and that is all."
- *Still so.* `grpcSrvPI` has no law.
- *Check 5.* The server protocol "nothing" is allowed by what is known, and with it an acceptor writes nothing.
- So a raw listener cannot answer a grpc client.

**Condition 4: a raw reader learns nothing false. The reason for it changes.**
Same review, attack C:
> Every read gives only `protoPrefix` of an existential protocol, plus true pure facts about the read's outcome (`ReadOutcome`). A Go check such as `if got != X { panic }` on the bytes read cannot be discharged, so no proved program panics on a false belief about the wire.

- *That reason goes.* An acceptor now learns that what it has read is a prefix of the preface or starts with it (check 4). A Go program that accepts at a gRPC address and panics on any other first bytes now has a proof.
- *What replaces it.* The one belief about the wire that a proof can have there is the axiom `grpcCliPI_first`'s, which is trusted and argued true of Go. If it is, no proved program panics on a **false** belief. The law adds no new trust, but it lets more programs rely on that axiom; until now only cmux's use did.
- A dialer still learns nothing from what it reads: `grpcSrvPI` has no law.

**The attacks on it.** The reviewer looked for anybody who can write other first bytes to a gRPC address, and found none: grpc clients with and without a proxy, `clientv3`, k8s's `CheckClient`, raw dialers, HTTP clients, the bridge, forwarders, crash and restart, clients on other machines. A raw acceptor run against grpc-go v1.84.0 and `clientv3`, with split reads and early closes, saw only agreeing bytes.

**The best attack was a redirect.** A verified HTTP handler answers 3xx with `Location: http://<gRPC address>/`, and an HTTP client follows it and writes `GET /` there. It fails today, because no HTTP sender with a spec follows redirects (they answer `ErrUseLastResponse`, or call `RoundTrip`). It leaves a condition:
> **No HTTP sender that follows redirects may get a spec without a check of its target** (`http.httpProtoAt` of every target it follows).

etcd has one such client, `server/etcdmain/grpc_proxy.go:630` (`etcd grpc-proxy`). It has no spec. The condition is not new with this law: `grpcCliPI_first` needs it already, and did not say so. The first commit writes it where somebody adding such a spec will look: the comment of `grpcCliPI_first`, the header of net/http's specs (`Proof/net/http/Boundary.lean`), and the list of senders (`notes/axiom-review/http-reqat-no-query.md`), which had the same rule for another reason (a redirect can carry a query).

**Condition 5: every gRPC connection dials directly. This is what makes `grpcCliPI_first` true.**
Set in 8066226199: "`grpcConnCore` (`Dial`/`NewClient`) requires one of your three Go facts, with no escape […] The preface law then holds of the whole network with no ghost choice". Approved in 8069835182.
- *Untouched, and not bypassed.* The condition is a premise of whoever connects: `grpcDialDirect` for grpc, `httpProtoAt` for HTTP.
- This law concerns the address. It gives neither premise, and no spec loses one.
- An HTTP client still cannot be sent to a gRPC address: `httpProtoAt` needs HTTP's protocols, and nothing equates them with grpc's.

**Condition 6: one address has one protocol.**
Set in `notes/axiom-review/s2-interface.md`: "`grpcAddrAt` is set once (`addrUnset` is exclusive); one open listener at a time".
- *Still so.* Once an address has protocols, nobody can set others (check 3), also not with what `net.Listen` leaves behind (check 3b).
- `lisAddrProto` lends the listening token only for one step, as `grpc_listen_au` already does. So there is still one open listener at a time.
- So nobody can listen at a gRPC address with another protocol.

**The checks** (`ListenChecks.lean`, all proved):

| | Says |
|---|---|
| 1 `chk_content` | at a valid address, `lisAddrProto a P Q ⊢ addrProto a P Q` |
| 2 `chk_named_before` | without the new law: `regCtx ∗ addrUnset a ⊢ \|={⊤}=> lisAddrProto a grpcCliPI grpcSrvPI` |
| 3 `chk_set_once` | `addrProto a P Q ∗ addrUnset a ⊢ \|={⊤}=> False` |
| 3b `chk_set_once_left` | the same with `netAddrLeft a` |
| 4 `chk_reader` | `protoPrefix (grpcCliPI Svc) cn R ⊢ ⌜R <+: preface ∨ preface <+: R⌝` |
| 5 `chk_narrow_*` | the protocols "a prefix of the preface" and "nothing" meet both laws; with them a dialer writes only a prefix, an acceptor nothing |

## 5. Rows, measured
**No row moves**, against `cb3c3a8eafc`: not with the law alone (measured with the law's file and its line in `etc/api/grpc.txt`), and not with both commits.
- **Build:** the full build passes after each commit.
- **Gates, with both commits:** the same trust rows and the same collection results as at the base. They fail at the base too, on the same lines, since the baseline does not have the branch's earlier approved changes yet.

## 6. Two narrower laws, not recommended
Both are proved (`Narrow.lean`).
- **Name the protocols only when the address is set.** Whoever turns `addrUnset a` into `grpcAddrAt a Svc` gets `lisAddrProto` too; a holder of `grpcAddrAt` alone does not. Then the row must travel from the deployment's start to the member, whose address facts (`etcdAddrAtW`, `maintAddrAt`, `snapshotAddrAt`) hold only `grpcAddrAt`: they would change, or a second fact would be carried beside them.
- **Hide the names.** Some `P` and `Q`, with the preface fact and a conversion to what `Serve` asks. It tells a raw reader the same thing, so condition 4 is no better, and the specs of `StartEtcd` and `serveClients` would be restated.

We recommend neither. What the law tells a holder is true for every holder, and whoever sets an address can already name the protocols (check 2).

## 7. Not checked
- No Lean proof of a whole raw program that listens, reads and panics. Check 4 is the step that matters.
- That no proof can write more than a prefix of the preface is an argument about the logic. Check 5 shows only that the known laws allow the narrow protocols.
- That condition 4's new fact is true of Go rests on `grpcCliPI_first`, which is trusted.
- The senders were found by searching the trust baseline, the specs and the Go code. No gate enforces the condition on them.
- The raw dialers of `examples/dsverify` and bbolt were listed, and their proofs not read.
- Later: when the defined `grpcCliP` and `grpcSrvP` replace the two opaques, every holder of `grpcAddrAt` will have them by name. Their bodies are sealed today and must stay so, or attacks C1, C2 and C2' of `s2-interface.md` come back. The law's comment says it.

**Asked of you:** approve the law and the corrections of section 8.

## 8. Corrections, old and new
The first commit has all but the last two, which are in the second. Each "old" is the text replaced.

### `Proof/google_golang_org/grpc/InvGrpcWire.lean`
**1. Old:**
> Existential so that grpc's opaque `grpcCliPI`/`grpcSrvPI` stay unnamed outside this module: what a holder can do
> with the protocols is only what `addrProto` at unknown protocols allows (listen, with the token lent and
> returned). -/

**New:**
> Existential: a server that listens by `net.Listen` needs no more. `grpcAddrAt_lisAddrProto` (`InvGrpcListenOk.lean`)
> names them. -/

### `Proof/google_golang_org/grpc/InvGrpcDialOk.lean`
**2. Old:**
> (trust boundary, PROPOSAL, not approved: #102,
> 2026-12-25; design (c)).

**New:**
> (trust boundary; #102, 2026-12-25, design (c);
> approved by coordinator-E, #102 8069835182: "yes to 1–3 and the 78 rows", where 1 is "The `grpcConnCore` no-proxy condition,
> with no escape, and `grpcCliPI_first`: this closes the model gap rather than parking it").

**3. Old:**
> `grpcAddrAt a Svc` through `grpcAddrAt_dialOk`: the protocols are existential there, and
> the one thing known of them is `grpcCliPI_preface`, so it can write only a prefix of the preface.

**New:**
> `grpcAddrAt a Svc` through `grpcAddrAt_dialOk` or `grpcAddrAt_lisAddrProto`
> (which names the protocols): the only law that permits a write is `grpcCliPI_preface`, so it can write only a prefix of the preface.

**4. Old:**
> A new spec that sends an HTTP request must take `httpProtoAt`, and one that makes a gRPC connection `grpcDialDirect`.

**New:**
> And none follows a redirect: a followed `Location` can name a gRPC address, where the client would write `GET /…`, with no `httpProtoAt` of it.
> So **a new spec that sends an HTTP request must take `httpProtoAt` and must not follow redirects** (`http.redirLastOk`, or `RoundTrip`), unless
> it has `httpProtoAt` of every target it follows; the senders are listed in `notes/axiom-review/http-reqat-no-query.md`. etcd has one client that
> follows them, `server/etcdmain/grpc_proxy.go:630`; it has no spec. One that makes a gRPC connection must take `grpcDialDirect`.

**5. Old:**
> So it rests on two things: `Fs.EnvIs` in `http.noProxyEnv` (the environment is there and names no proxy; it cannot be had for free), and
> `httpProtoAt`, or its parts, in every spec that sends an HTTP request, the prober's included (`rafthttp.addPeerToProber`).

**New:**
> So it rests on three things: `Fs.EnvIs` in `http.noProxyEnv` (the environment is there and names no proxy; it cannot be had for free);
> `httpProtoAt`, or its parts, in every spec that sends an HTTP request, the prober's included (`rafthttp.addPeerToProber`); and no such spec
> following a redirect.

**6. Old:**
> from it (learning nothing of the bytes: `Ps` is existential) and **accept** connections there as an acceptor
> that can write nothing (no fact about `grpcSrvPI`), as well as write a prefix of the preface. Sound for the
> same reason as the HTTP exposure reviewed in `notes/axiom-review/http-reserve-addrproto.md`
> (`httpAddrNet`): the existential protocols cannot be identified with grpc's (no `addrProto` agreement law,
> `grpcAddrAt` stays sealed), so a raw dialer is grpc's client cut short and a silent acceptor a server that
> stopped. -/

**New:**
> from it (learning nothing of the bytes: `grpcSrvPI` has no law) and **accept** connections there as an acceptor
> that can write nothing (the same reason), as well as write a prefix of the preface. `grpcAddrAt_lisAddrProto`
> (`InvGrpcListenOk.lean`) names the protocols. No law of `grpcCliPI` permits more than a prefix of the preface, so a
> raw dialer is grpc's client cut short and a silent acceptor a server that stopped. An acceptor learns of the bytes
> it reads what `grpcCliPI_first` says. -/

### `Proof/google_golang_org/grpc/Server__Serve.lean`
**7. Old:**
> entry. Both protocols are opaque: no program but grpc's transport reads or writes a connection to `a`
> meaningfully, which is the model's claim

**New:**
> entry. Both protocols are opaque: no program but grpc's transport writes more on a connection to `a` than a prefix
> of the client preface, or learns more of what it reads than `grpcCliPI_first` says, which is the model's claim

### `Proof/google_golang_org/grpc/InvGrpcRun.lean`
**8. Old:**
> state it: no program but grpc's
> transport writes or reads such a connection meaningfully (`notes

**New:**
> state it: no program but grpc's
> transport writes more there than a prefix of the client preface, or learns more of what it reads than `grpcCliPI_first` says (`notes

### `Proof/net/http/AddrNet.lean`
**9. Old:**
> opaque protocols with no law, as grpc's
> `grpcCliPI`/`grpcSrvPI`), set once

**New:**
> opaque protocols with no law, as grpc's
> `grpcSrvPI`; `grpcCliPI` has two), set once

### `Proof/net/http/Boundary.lean`
**10. New point in the file's header:**
> * **A new spec that sends a request** (2026-12-25) takes `httpProtoAt` of the address it sends to, and must not follow a redirect
> (`redirLastOk`, or `RoundTrip` called directly) unless it has `httpProtoAt` of every target it follows. A followed `Location` can name
> a gRPC address, and `GET /…` there makes the axiom `grpcCliPI_first` false (`Proof/google_golang_org/grpc/InvGrpcDialOk.lean`); it can also
> carry a query (`reqAt`). Add the sender to the list in `notes/axiom-review/http-reqat-no-query.md`.

### `notes/axiom-review/http-reqat-no-query.md`
**11. New paragraph after "the rule for later changes":**
> **A second claim rests on this list** (2026-12-25): the axiom `grpcCliPI_first` (`InvGrpcDialOk.lean`) says that whatever is written to a gRPC
> address starts with the client preface. A client that follows a redirect to such an address writes `GET /…` there. So a sender that follows
> redirects needs, besides the query's record, `http.httpProtoAt` of every target it follows.

### `notes/audit.md`
**12. Old:**
> `grpcCliPI_first`, proposed 2026-12-25), `grpcSrvPI` none

**New:**
> `grpcCliPI_first`), `grpcSrvPI` none

**13. Old:**
> any program may write a prefix of the client preface (`grpcCliPI_preface`); `grpc_addr_set` only passes them

**New:**
> any program may write a prefix of the client preface (`grpcCliPI_preface`), and one that accepts there learns of what it reads what `grpcCliPI_first` says (`grpcAddrAt_lisAddrProto` names the protocols; proposed, 2026-12-25); `grpc_addr_set` only passes them

**14. Old:**
> `grpcAddrAt_dialOk` exposes `addrProto` with existential protocols: a raw program may dial and read (learning nothing) and accept as a silent acceptor,

**New:**
> `grpcAddrAt_dialOk` exposes `addrProto` with existential protocols, and `grpcAddrAt_lisAddrProto` (proposed, 2026-12-25) names them: a raw program may dial and read (learning nothing: `grpcSrvPI` has no law) and accept as a silent acceptor, which learns what `grpcCliPI_first` says,

**15. Old:**
> but no proof establishes the opaque `grpcCliPI`/`grpcSrvPI` of any bytes (the S2

**New:**
> but no proof establishes the opaque `grpcSrvPI` of any bytes, nor `grpcCliPI` of more than a prefix of the preface (`grpcCliPI_preface`) (the S2

**16. Old:**
> | `grpcCliPI_first` (`InvGrpcDialOk.lean`; 2026-12-25, `p2-su-preface`, **proposed, not approved**)

**New:**
> | `grpcCliPI_first` (`InvGrpcDialOk.lean`; 2026-12-25, `p2-su-preface`; approved by coordinator-E, #102 8069835182)

**17. Old:**
> **true only if no client reaches a gRPC address through a proxy or by HTTP**

**New:**
> **true only if no client reaches a gRPC address through a proxy or by HTTP, a followed redirect included**

**18. Old:**
> now the prober's too (`rafthttp.addPeerToProber.implOk`). |

**New:**
> now the prober's too (`rafthttp.addPeerToProber.implOk`), and none of which follows a redirect (`notes/axiom-review/http-reqat-no-query.md`). |

### `notes/axiom-review/grpc-clipi-preface.md`
**19. New last section:**
> ## After the listening law (2026-12-25; proposed, not approved)
>
> `grpcAddrAt_lisAddrProto` (`Proof/google_golang_org/grpc/InvGrpcListenOk.lean`, a theorem) names the protocols of an address that serves gRPC, and
> `grpcCliPI` has a second law, the axiom `grpcCliPI_first`: what it admits is a prefix of the preface or starts with it. This changes three passages above.
>
> - "It is the only law about the opaque `grpcCliPI`" and "the existentials cannot be identified with `grpcCliPI`/`grpcSrvPI`" no longer hold.
> - **Attack C.** "A Go check such as `if got != X { panic }` on the bytes read cannot be discharged, so no proved program panics on a false belief
> about the wire" no longer holds for an acceptor and `X` "agrees with the preface". The reason is now: the one belief about the wire that a proof can
> have there is `grpcCliPI_first`'s, and it is true. A dialer still learns nothing (`grpcSrvPI` has no law).
> - **Attack D.** An acceptor sees a named protocol. What it learns is again `grpcCliPI_first`'s.
>
> What a raw program can write is unchanged: a dialer a prefix of the preface, an acceptor nothing.
> Attacks on the law, by another agent of the same team: no counterexample. The best was a client that follows a redirect to a gRPC address. No
> sender with a spec does (`notes/axiom-review/http-reqat-no-query.md`), and none may without `httpProtoAt` of the target.

### `notes/axiom-review/s2-interface.md`
**20. Old:**
> - **`grpcCliPI`, `grpcSrvPI`, `protoEncodes`**: trusted text with no law; nothing can produce or eliminate an
> opaque protocol's assertion,

**New:**
> - **`grpcCliPI`, `grpcSrvPI`, `protoEncodes`**: trusted text with no law (2026-12-25: `grpcCliPI` has two since,
> `grpcCliPI_preface` and `grpcCliPI_first`, `grpc-clipi-preface.md`); nothing can produce or eliminate an
> opaque protocol's assertion,

### `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/m1/EtcdMainLinked.lean`, `Stage1.mainRows` (second commit)
**21. Old:**
> the right to listen on its client address (`memberDistFacts` has the peer address's protocol). The next row implies it, but only grpc's own modules can prove that: `grpcAddrAt` is sealed, and its law `grpcAddrAt_proto` does not name the protocols
> […] its client address is the one its clients call

**New:**
> its client address is the one its clients call; it gives the right to listen there (`grpcAddrAt_lisAddrProto`). `memberDistFacts` has the peer address's protocol

### `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/m1/EtcdMainStartLinked.lean`, `Stage1.mainNamed` (second commit)
**22. Old, removed with the row:**
> the right to listen with grpc's protocols: it follows from the client address in `Addr` (`grpcAddrAt`), but `grpcAddrAt` is sealed and exports no such law.
