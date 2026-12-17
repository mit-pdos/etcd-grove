# #94 pin32: the last fixable `dyn` rows (2026-12-17, zeldovich-proving-2)

Branch `p2-pin32/2026-12-17` off lean `baea219d4d0` (32 `dyn`/`dyn-cb` rows). Design #94 7793726801, approved by
coordinator-E 7793765791. Ledger: `notes/specs-only/ledger.md`, 2026-12-17 "#94 pin32". Out of scope (E): the 7 rows of
`etcd_noRefusal` and the 3 of `leasehttp.RenewHTTP` (retired by proofs, #90/#89). Two bootstrap rows (`.?`, `.Error`)
have a second cause in bbolt's logger (`bbolt.boltLogger`, `logArgOk > fmtErrorOk`), restated on branch `p2-logarg`.

## The `cs` class, widened (G3; coordinator-E 7793765791)

`Perennial.callerSupplied P` marks **a value or fact the caller supplies, including one an axiom's own hypothesis gives
and the axiom passes through unchanged**. A claim under it is not the axiom's own: falsifying it falsifies the
hypothesis it came from, which is reviewed (and, here, witnessed) as its own axiom. Perennial's `callerSupplied` is
unchanged; the reading is recorded here and in `etc/pin-check.py`'s description of G-8.

First use: the `Prt` slot of `bootstrap.spec{One,Restart,Unserved,Dist}Q`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrap*.lean`), now `fun rt => callerSupplied (transport.peerRtOkP Q rt)`.
`transport.peerRtOkP Q` of the bootstrapped round tripper is the hypothesis `bootstrap.rtQ Q`'s fact
(`transport.NewTimeoutTransport.implOk`'s statement at `Q`, witnessed in `Proof/net/http/WitTransport.lean`) about the
transport `rafthttp.NewRoundTripper` returns (etcd `319645612` `bootstrap.go:71-72`), stored unchanged in
`bootstrappedServer.prt`. Its error claims (`errStrOk`: `Error`, `Is`, `Unwrap` through `errTreeOk`) were rows
`dyn bootstrap.* .Error/.Is/.Unwrap`; they are now `cs ... via bootstrap.specXQ`. The `Lit` theorems
(`BootstrapLitLinked.lean`) still hold by definitional unfolding.

## G1: raft's `isLogger` by literal method names, the logger's type pinned

See the ledger entry; helper report below.

## G2: otelgrpc's provider option (route (a))

See the ledger entry; helper report below.
