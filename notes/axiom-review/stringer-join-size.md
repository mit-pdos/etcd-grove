# The redacting stringers and `strings.Join`'s size panic (2026-12-28)

**Status: reasoned, not proved.** Nobody has a Lean derivation of the panic below. The two axioms concerned are gone (they
are proofs now, over a premise that excludes the case), so nothing in the trust base depends on the argument.

## The finding

Until 2026-12-28 two axioms said that etcd's redacting stringers return on any well-formed request:

- `txnRequestStringer.String.implOk` (what `txn.WarnOfExpensiveReadOnlyTxnRequest` logs), for a transaction request with
  `EtcdPb.txnReqRoC r rc`;
- `InternalRaftStringer.String.implOk` (what `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` log), with
  `apply.internalRaftRequestFullIs` and `apply.irrUfIs`.

Neither said how large the request is. `txnRequestStringer.String` (`raft_internal_stringer.go:85-121`) joins the texts of
the comparisons and of the operations with `strings.Join`, which adds up the lengths and panics
(`"strings: Join output length overflow"`) when the sum overflows an `int`.

**Real Go cannot reach it.** The texts joined are strings in memory, so a sum of `2 ^ 63` needs that many bytes allocated.
This holds for shared parts too: a request may use one nested transaction in both branches, so that its size is exponential
in its depth while the request is small, but each level's text is built before the next level's `Join`.

**The Goose semantics can (reasoned).** Its memory has no bound, so nothing stops a program from building a request whose
nested transactions are shared 62 levels deep, each level's text at least twice as long as the one below. `txnReqRoC` holds of it
(the points-tos are read-only, hence shareable), so the axiom applied, while a run of the translated body would reach `Join`'s
panic. An axiom that claims a return where the semantics panics is false in the semantics, though not of Go.

## What changed

- `irrUfIs` says that the decoded request's encoded size is at most `auth.reqFieldMax` (`2 ^ 32`, gRPC's message bound), and
  `NewLoggableTxnRequest.spec` takes `EtcdPb.txnReqSize rc < EtcdPb.reqSizeMax`, which `EtcdServer.Txn`'s premise already had
  (`txnReqFrozen`, for `proto.Marshal`).
- The redacted text's length is linear in the encoded size: `txnReqRoC_redact`, at most `redactCost n = 256 * (n + 1)` for a
  request of size `n`, below `2 ^ 61` (`redactCost_lt`).
- `InternalRaftStringer.String` and `txnRequestStringer.String` are proved over their translated bodies with those bounds. No axiom's
  premise was weakened.
