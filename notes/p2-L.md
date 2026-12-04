# #84 part 2, group L (the six lease-view axioms): stopped at two decisions (2026-12-04)

Branch `p2-grpc-client/2026-12-04`. **No trusted text changed.** `etcdSvc` and the six axioms are as on `lean`
`dd8c928a3f`. Checked in Lean: `notes/p2-spike/SpikeL2.lean`, the view specs and their member conversions
(below).

## What was done (untrusted, checked with `lean` on the VM)

| Method, mode | Member registration (`etcdstart/ServedLease.lean`) | View entry spec | Conversion (view caller ⊢ member spec) |
|---|---|---|---|
| `LeaseGrant`, mono | `etcdLeaseGrantSpec (EM := …) (mvccLeases E.γ)` | `etcdLeaseGrantSpecV γl`: the member's without `etcdReached` | `etcdLeaseGrantSpecV_M`, any `EM` |
| `LeaseGrant`, revocable | `etcdLeaseGrantSpecLive` | `etcdLeaseGrantSpecLiveV γl`: the same, keeping `req.2 = 0`, `leaseLiveFrom`, `leaseReqIs` | `etcdLeaseGrantSpecLiveV_M`, any `EM` |
| `LeaseLeases`, mono | `etcdLeaseLeasesSpec` = `etcdLeaseLeasesSpecW γl` | the same text: it names no `EtcdModel` and no heap | identity |
| `LeaseLeases`, revocable | `etcdLeaseLeasesSpecLive` = `…LiveW γl` | the same text | identity |
| `LeaseTimeToLive`, revocable | `etcdLeaseTTLSpecLive γl (leaseTTLRow s γl)` | `etcdLeaseTTLSpecV`: the reply's `id` is the asked one (all `Client_LeaseTimeToLive_dist` says) | `etcdLeaseTTLSpecV_M`, given the member's own `lessorLb γl n` (the server supplies it when serving) |

Each entry gives its axiom's success post. Checked for monotone Grant (`etcdLeaseGrantSpecV_post`, `SpikeL.lean`);
the others are the same shape.

## Why the axioms were not converted: two blockers, both trusted-statement decisions

**B1. Every one of the six statements quantifies over every `Γ`, auth on included.** The plan (and the directive)
defines lease entries only for `Γ.auth = false`. With auth on, `etcdSvc Γ mid = etcdSvcRest Γ mid`, so no theorem
reaches an entry. The options:
- (a) Stage B′'s precedent for `KV_Get_dist`/`KV_Compact_dist`: the specs gain `Γ.auth = false` when they become
  theorems, and the callers supply it. The users are `client/Results.lean`'s `wp_RunLeaseRead`/`Catchup`/`Expiry`,
  through `leaseList`, `leaseGrant` and `leaseReadCheck`, and so `DispatchLinked`. Not yet checked: that those
  runs' views are auth-off.
- (b) Define the lease entries for auth-on views too. That collides with group O (`Lease_*On_dist` call the same
  method names, nomode N4).

**B2. Mode `.none`, and `TimeToLive` in mode `.mono`, have no member registration.**
- `wp_RunLeaseRead` runs in lease mode `none`, with `Client_LeaseLeases_dist` and `Client_LeaseTimeToLive_dist`.
  An auth-off member in mode `none` registers only the KV calls (`etcdLeaseServedAt .none = etcdKVAt`), and in
  mode `mono` no `LeaseTimeToLive`.
- So entries for those (mode, method) pairs would grow `Serve_dist`'s claim past anything proved in process: the
  member's `LeaseLeases`/`LeaseTimeToLive` handlers in mode `none` (and `TimeToLive` in `mono`). `Serve_dist`'s
  retirement would then need new handler proofs.
- True of Go: etcd serves both methods in every mode. `Leases` of a lessor that never granted is empty, so `Nodup`
  holds. `TimeToLive` replies with the asked ID, or the error arm.
- The options:
  - (a) Define them, and add those handler proofs to `Serve_dist`'s retirement (the `.none` lessor's
    `Leases`/`TimeToLive` specs, in process).
  - (b) Keep `Client_LeaseLeases_dist`/`Client_LeaseTimeToLive_dist` as axioms for now, narrowed to the modes
    without an entry.
  - (c) Restate them per mode.

**Decision needed (coordinator-E / Upamanyu):** B1 (a) or (b), and B2 (a), (b) or (c). With B1 (a) and B2 (a),
the six become theorems as planned, and `etcdSvc`'s auth-off arm gains:
- mono: Grant (`etcdLeaseGrantSpecV`) and Leases (`etcdLeaseLeasesSpecW`);
- revocable: Grant (`etcdLeaseGrantSpecLiveV`), TTL (`etcdLeaseTTLSpecV`) and Leases (`etcdLeaseLeasesSpecLiveW`);
- the mode-`none` entries: Leases (`etcdLeaseLeasesSpecW`), TTL (`etcdLeaseTTLSpecV`);
- mono TTL: `etcdLeaseTTLSpecV`.

All at `Γ.ls mid`, `nr = false`.

## Note for the `none`-entry argument (plan §4)

The revocable TTL registration carries `leaseTTLRow s γl`, a one-member, first-start row. The view entry drops it
(`R` unused). So the cross-machine TTL claim is weaker than the in-process one, and needs nothing about `s`.
