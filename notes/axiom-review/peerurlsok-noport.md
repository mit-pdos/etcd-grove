# `membership.peerURLsOk` in the interim `bootstrap` axioms' posts (rows (C), 2026-12-11)

Found by the M1 boundary packet (etcd-grove-d4, `/shared/tmp/zeldovich-proving-3/m1/BOUNDARY-PACKET.md`, section (C)),
while trying to prove the open law `bootClusterRows.spec`; approved by coordinator-E (#92, reply to 7636887846). Fixed on
branch `m1-rowsc/2026-12-11` by deleting the predicate (ledger, "`membership.peerURLsOk` …").

## Target

- **The opaque.** `membership.peerURLsOk us` (`Proof/.../etcdserver/api/membership/Defs.lean`, unit N4, D14e,
  2026-10-17). Its docstring gave the meaning: "`types.NewURLs(us)` returns no error". It had no law and no definition.
- **Where the axioms assert it.** The four interim `bootstrap` axioms. In each, the success arm's post is `bootOk` (or,
  for the restart, the restart contract's `bootOkR`):
  - `bootstrap.wp_proofOne` (`Proof/.../etcdserver/bootstrapOne.lean`);
  - `bootstrap.wp_proof_dist` (`bootstrapDist.lean`);
  - `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean`);
  - `bootstrap.wp_proofRestart` (`bootstrapRestart.lean`).

  Those posts asserted `peerURLsOk` in two places:
  - `"#Hmembers"`, through `membersDirOk` (`MembersDir.lean`), for `dir k` of every member;
  - `"#Hrmsi"`, through `memberRO` (`InvBoot.lean`), for every remote.

## Finding: false in meaning

- **What `NewURLs` requires.** `NewURLs` (`client/pkg/types/urls.go:28-58`, at the etcd fork `8b012706e4ed`) requires
  `net.SplitHostPort(u.Host)` to succeed (`:41-44`). A host with no port fails that check.
- **What the axioms admit.** The axioms' URL premise is `bootGo.bootURLsPlain U` (`http.urlRootPlain`: scheme `http`,
  host bytes letters, digits, `.`, `-`, `:`). It admits the host `a`.
  - No other premise of the four puts a port on this member's own entry.
  - `wp_proofUnserved` restricts only the other members' hosts (`addrs`, `netAddrLit`).
  - `wp_proof_dist` restricts them through its round-tripper contract.
- **The counterexample.** Take `U.initURLs k = [http://a]`. The four posts assert `peerURLsOk [http://a]`. Read as
  documented, that is false.
- **Measured.** Under go1.27.3 (`GOTOOLCHAIN=go1.27.3`), at the etcd fork `8b012706e4ed`:
  - the program `/shared/tmp/zeldovich-proving-3/m1/goev/t/urls/main.go` (output `urls.out`; `-tags netgo` the same)
    prints
    `NewURLs(["http://a"]) -> , err=URL address does not have the form "host:port": http://a`;
  - `NewURLs` replaces `SplitHostPort`'s own `missing port in address` with this message.
- **Why nothing caught it.** The predicate was opaque and had no law, so no Lean proof could derive anything from it.
  The statements were consistent only because nothing could unfold it. A Lean refutation is therefore impossible: the
  falsity is in the meaning the trust base claims, not derivable.
- **No consumer.** No proof eliminated `peerURLsOk`, and no axiom took it as a premise.
  - `NewServer`'s `AddPeer` loop takes the separate `netDirOk dir` (`types.plainPeerURL`: `http://host:port`).
    `rafthttp.Transport.AddPeer.spec` requires that.
  - rafthttp's own `peerURLsOk Rh` (`api/rafthttp/Pipe.lean`) is a different predicate: a definition, not this one.
- **Not an etcd bug.** `bootstrap` never calls `NewURLs` on these strings (`server.go:149,160`: a `types.URLs`
  literal). etcd's configuration parsing (`types.NewURLsMap`) rejects a port-less peer URL before `bootstrap` runs.

## Fix (weakening)

- **The edit.** The opaque is deleted, together with its conjunct in `membersDirOk`, `memberDirIs` and `memberRO`.
- **The axioms claim less.** Each of the four claims one conjunct less in its post. They are otherwise unchanged:
  same premises, same pre. Their TCB fingerprints move.
- **The trust base shrinks.** The row `opaque membership.peerURLsOk` leaves `etc/tcb-baseline.txt` and the
  collections.
- **A law is now proved.** `bootClusterRows.spec` follows from `bootGo.membersOk` (`bootClusterRows.wp_proof`).
- **What it costs.** The four axioms now say nothing about whether the URLs parse. No proof needed that.

## Verdict

**False in meaning (unrefutable in Lean: opaque, no law); fixed by weakening** (2026-12-11, branch
`m1-rowsc/2026-12-11`).
