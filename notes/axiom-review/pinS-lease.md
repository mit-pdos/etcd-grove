# #94 batch S, helper "lease": `EtcdServer.leaseTimeToLive.implOk` (2026-12-16, zeldovich-proving-2)

One axiom, 82 rows of `etc/pin-baseline.txt` (dyn: the backend's, the contexts' and the errors'
methods; dyn-cb: the server rep's callbacks), class Dc of `/shared/tmp/ps2/dyn/PROPOSAL.md`. Left by N3
(`pinN3-etcdserver.md`) for want of a shared model of the lessor facts or of the errors' `Is`.

| axiom | rows | Go (etcd fork `319645612730`, `server/etcdserver/v3_server.go`) | outcome |
|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 82 (29 dyn, 53 dyn-cb) | `637-667`: leader: `s.leaseTimeToLiveAsPrimary(ctx, r)`; follower: `context.WithTimeout`, loop `waitLeader` / `leasehttp.TimeToLiveHTTP` per peer URL, `errors.Is(err, lease.ErrLeaseNotFound)`; at the timeout `ErrTimeout` or `ErrCanceled` | witness `EtcdServer.leaseTimeToLive.implOk_witness` (`ImplOkWitness.lean`) |

## Why not a proof over the real body (first choice, E 7742502006)

The function translates (the goose `trusted` entry could go), and every callee has a spec
(`isLeader`, `leaseTimeToLiveAsPrimary`, `waitLeader`, `leasehttp.TimeToLiveHTTP`, `errors.Is`,
`context.WithTimeout`, `Cfg.ReqTimeout`), but the spec's lessor clauses are not provable from them:

- the success arm's `□ (leaseTTLRow s γl -∗ (∃ i ≥ m, leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
  leaseAbsentFrom γl m v.ID')` and the error arm's `errIsTrue err ErrLeaseNotFound -∗ leaseTTLRow s γl -∗
  leaseAbsentFrom γl m v.ID'`. On the **follower path** (`isLeader()` false) both rest on the spec's
  protocol argument: under the row (sole voter, first start) the lessor holds no lease at any index
  before raft stores this member's leadership, and keeps it once it has it. `isLeader.spec` posts only
  `True`; `srvLeadInv` (the lead cell, `InvApplier.lean:427`) says nothing of the lessor's history, and
  no invariant ties the apply loop's lessor updates to the stored leader. The follower's 404
  (`TimeToLiveHTTP` answers `ErrLeaseNotFound`) and its successful forward must both yield
  `leaseAbsentFrom`, which only such an invariant (over raft's run loop, the apply loop and the lessor)
  can give: a new cross-component protocol proof, not a function proof.
- on the **leader path**, `leaseTimeToLiveAsPrimary.spec`'s post gives no lessor fact either (no
  `leaseTTLAt`/`leaseAbsentFrom` at `m`); strengthening it from its `Lookup`/`TTL` is feasible but moot
  while the follower path is not.
- `waitLeader.spec`'s errors are only `applyErrIs`, which does not exclude `ErrLeaseNotFound`: the error
  arm's clause would also need `waitLeader`'s errors told apart from it.

Shared model needed for a proof: "under `leaseTTLRow`, `isLeader()` read false ⇒ the lessor is empty
at that index" (a fact `isLeader`'s spec would post, from an invariant linking the lead cell to the
lessor's history), plus lessor facts in `leaseTimeToLiveAsPrimary`'s post.

## The witness

The model `EtcdServer.leaseTimeToLive.implModel` is `return nil, errors.ErrTimeout`: what the real
follower path returns when its request timeout expires (`v3_server.go:663-664`). It produces the axiom's
real post, the error arm:

- `resp = null`, `err = ErrTimeout`'s value, non-nil (`errorsInit`'s `errorsNewVars`: an `errors.New`
  error);
- `applyErrIs err` (`errVarLeaf_of_newVar`, `applyErrIs_leaf`);
- the not-found clause: `errors.Is(ErrTimeout, ErrLeaseNotFound)` is false: both are `errors.New` leaves
  of different messages (`"etcdserver: request timed out"`, `etcdserver/errors`' cell list;
  `"lease not found"`, `leaseInit`'s cell), so they hold different errors (`errVarApart_of`) and
  `errIsTrue_leaf_ne` refutes `errIsTrue`;
- `levelTok lease.lessorLvl` and `r ↦{dq} v` given back.

Hypotheses: the axiom's own class only (`etcdserver.Assumptions`, whose imports give `errors.Assumptions`);
Lean's three axioms. No class added to the axiom, no spec change (no ledger entry), no caller changed,
no new trusted entry (the goose `trusted` entry and the `opaque EtcdServer.leaseTimeToLive.impl` stay
as N3 left them).

Expected: the 82 rows clear (a valid `<axiom>_witness` clears every dyn/dyn-cb finding of the axiom).
