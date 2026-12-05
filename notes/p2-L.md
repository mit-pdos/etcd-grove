# #84 part 2, group L: the six lease-view axioms become theorems (2026-12-04)

Branch `p2-grpc-client/2026-12-04`. Decisions (coordinator-E, 7396820619): **B1 (a)**, so the six lease specs
gain `Γ.auth = false`, as Stage B′ did for `KV_Get_dist`/`KV_Compact_dist`. **B2 (a)**: the `LeaseLeases` and
`LeaseTimeToLive` entries are defined in every mode. Every such entry has an in-process run contract
behind it (below; the first version of this note said otherwise, wrongly).

Two commits:
1. `etcdSvc`'s lease entries, and `Lease_Grant_dist`, `Lease_GrantLive_dist`, `Lease_LeasesGranted_dist` and
   `Lease_LeasesLive_dist` become theorems. Each of their modes has an in-process registration.
2. `Client_LeaseLeases_dist` and `Client_LeaseTimeToLive_dist` become theorems.

## Axiom delta

**−6 axioms** (`etc/tcb-baseline.txt`: 331 → 325). No `axiom`, `opaque` or `sorry` was added.
`etcdSvcRest` (opaque) is unchanged; the lease names no longer reach it in an auth-off view, except
`LeaseGrant` in mode `.none`, which still falls through.

Per collection, the in-process `lessor` proofs bring client v3's six existing registration axioms into the
etcd/k8s dist closures:
- they are `pb{LeaseGrant,LeaseLeases,LeaseTimeToLive}{Request,Response}T_reg` (`PerTypeLease.lean`, stage A),
  already in the global baseline;
- so `etcd-dist`, `etcd-dist-lease` and `k8s-dist` are −6 view axioms, +6 registrations;
- `etcd-safe-criterion` loses 12 `mention` failures (each of the six mentioned `etcdSvc` and `srvRaftLogInv`).

The allow lists drop the stale entries for the six:
- `axiom-tok-allow.txt`: 12 lines;
- `model-param-allow.txt`: 132 lines;
- `dist-axiom-diff-allow.txt`: 134 lines.

`etc/lease-order-check.py` now finds none of its six axioms, so it passes vacuously. The P-L1 tie it guarded
still holds where it is needed: `Serve_dist` serves `etcdSvc`, whose lease entries are at `Γ.ls mid`, with
`memberUpL … (Γ.ls mid)`.

## For Upamanyu: the trusted text that changed

### `etcdSvc` (`Proof/.../etcd/dist/S2Interim.lean`)

Before:
```lean
def etcdSvc (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if Γ.auth = false then (etcdKvSvc (GF := GF) Γ.kv name <|> etcdSvcRest Γ mid name)
  else etcdSvcRest Γ mid name
```
After:
```lean
def etcdSvc (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if Γ.auth = false then
    (etcdKvSvc (GF := GF) Γ.kv name <|> etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv.lm name <|>
      etcdSvcRest Γ mid name)
  else etcdSvcRest Γ mid name
```
New in the same file, read as part of the table:
```lean
def etcdLeaseSvc (γl : GName) (lm : lease.Mode) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Lease/LeaseGrant" then
    match lm with
    | .mono => some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire, leaseSpecMd (etcdLeaseGrantSpecV γl), false⟩)
    | .revocable => some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire, leaseSpecMd (etcdLeaseGrantSpecLiveV γl), false⟩)
    | .none => none
  else if name = go!"/etcdserverpb.Lease/LeaseLeases" then
    match lm with
    | .revocable => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire, leaseSpecMd (etcdLeaseLeasesSpecLiveV γl), false⟩)
    | .mono => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire, leaseSpecMd (etcdLeaseLeasesSpecW γl), false⟩)
    | .none => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire, leaseSpecMd etcdLeaseLeasesSpecAnyW, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseTimeToLive" then
    some (.unary ⟨leaseTTLReqWire, leaseTTLRespWire, leaseSpecMd etcdLeaseTTLSpecV, false⟩)
  else none
```
The view specs it uses (`leaseSpecMd S := fun _ m Φ Ψ => S m Φ ∗ □ ∀ d, Ψ d`, as `GrpcSpec.md`):

- `etcdLeaseGrantSpecV γl m Φ := ∀ r, ⌜r.id ≠ 0⌝ -∗ (∃ i, leaseGrantedAt γl i r.id) -∗ Φ r`. This is the member's
  `etcdLeaseGrantSpec` without `etcdReached`, so it names no `EtcdModel`.
- `etcdLeaseGrantSpecLiveV γl req Φ := ⌜req.2 = 0⌝ ∗ ∀ r, ⌜r.id ≠ 0⌝ -∗ (∃ i l, leaseLiveFrom γl i r.id l ∗
  leaseReqIs γl r.id req.1) -∗ Φ r`.
- `etcdLeaseLeasesSpecLiveV γl u Φ := etcdLeaseLeasesSpecLiveW γl u Φ ∨ ∀ r, ⌜r.ids.Nodup⌝ -∗ Φ r`.
  - The first arm is the member's text. The second lets a caller holding no `lessorLb` (`Client_LeaseLeases_dist`)
    ask.
- `etcdLeaseLeasesSpecW γl` (mono) is the member's text, unchanged.
- `etcdLeaseLeasesSpecAnyW` (mode `none`; T2, below) is `∀ r, ⌜r.ids.Nodup⌝ -∗ Φ r`, the mode-`none` member's
  `etcdLeaseLeasesSpecAny`, naming no lessor.
- `etcdLeaseTTLSpecV req Φ := ∀ r, ⌜r.id = req.1⌝ -∗ Φ r`. This is all `Client_LeaseTimeToLive_dist` says.
  - It is weaker than the revocable member's `etcdLeaseTTLSpecLive γl (leaseTTLRow s γl)`: the row is dropped.

The wire parts (`leaseGrantReqWire`, …) are the generated `ProtoWire`s of the six message types.

Conversions to the member registrations, all checked in `S2Interim.lean`:
- `etcdLeaseGrantSpecV_M` and `etcdLeaseGrantSpecLiveV_M`, at any `EtcdModel`;
- `etcdLeaseLeasesSpecLiveV_M` and `etcdLeaseTTLSpecV_M`, given the member's own `lessorLb γl n`.

### The six statements (`Spec/.../etcd/dist/`)

The only change in each is one premise, `Γ.auth = false →`, with a comment line:

| Spec | Inserted after |
|---|---|
| `Lease_Grant_dist` (`LeaseGrantDist.lean`) | `Γ.kv.lm = .mono →` |
| `Lease_GrantLive_dist` (`LeaseGrantLiveDist.lean`) | `Γ.kv.lm = .revocable →` |
| `Lease_LeasesGranted_dist` (`LeaseLeasesGrantedDist.lean`) | `Γ.kv.lm = .mono →` |
| `Lease_LeasesLive_dist` (`LeaseLeasesLiveDist.lean`) | `Γ.kv.lm = .revocable →` |
| `Client_LeaseLeases_dist` (`ClientLeaseLeasesDist.lean`) | the binders (first premise) |
| `Client_LeaseTimeToLive_dist` (`ClientLeaseTTLDist.lean`) | the binders (first premise) |

For example, `Lease_Grant_dist.spec`, before:
```lean
  Γ.kv.lm = .mono →
  -- (F2 axiom review, 2026-11-26) the members' lessor names distinct (see the docstring)
```
After:
```lean
  Γ.kv.lm = .mono →
  -- (#84 part 2, group L, 2026-12-04) an auth-off view: its lease entries are defined (`etcdLeaseSvc`)
  Γ.auth = false →
  -- (F2 axiom review, 2026-11-26) the members' lessor names distinct (see the docstring)
```
Each `axiom X.wp_proof : X.spec` became a theorem, `theorem X.wp_proof (wp_M : lessor.M.spec) : X.spec`, over
the in-process `lessor` spec. It is linked in `client/Results.lean` with `client.v3.lessor.wp_{Grant,Leases,
TimeToLive}`.

### Client-side specs that gained the same premise (after `errors.AsTarget … →`)

These are untrusted intermediate specs; no top-level statement changed:
- `client/leaseGrant` (`spec`, `specMono`);
- `client/leaseList` (`spec`, `specLive`, `specGranted`);
- `client/leaseReadCheck`, `client/gone`;
- `client/RunLeaseRead`, `RunLeaseCatchup`, `RunLeaseExpiry`.

Where the premise is discharged: `leaseShare` (`client/Shares.lean`) now carries `⌜Γ.auth = false ∧ P Γ⌝`.
`Start.lean`'s `lease_arm` takes `hauth`, and its caller passes `rfl`, since the boot's `c.view` has auth off.
`MainReady` hands the premise to the three runs.

## T2 (2026-12-04, after the `Serve_dist` survey, `notes/p2-serve.md`)

The mode-`none` `LeaseLeases` entry changed from `etcdLeaseLeasesSpecW γl` to `etcdLeaseLeasesSpecAnyW`.
Before (first L commits), the arm was `| _ => … (etcdLeaseLeasesSpecW γl) …` for modes `none` and `mono`. After,
it is split: `| .mono => … (etcdLeaseLeasesSpecW γl) …` and `| .none => … etcdLeaseLeasesSpecAnyW …`.

Why:
- the mode-`none` member's run contract is `etcdLeaseLeasesSpecAny` (`etcd_leaseReadMethodsOk`), Nodup only;
- the entry no longer reads `Γ.ls` at auth off and `.none`, which etcd-one-spec's Condition L asks of a
  `Serve_dist` restated with a free `γl`.

`Client_LeaseLeases_dist`'s proof gained a third case (mode `none`, `etcdSvc_leaseLeases_none`), and
`etcdSvc_leaseLeases_mono` now takes `Γ.kv.lm = .mono`. No statement changed.

## Serving the entries (corrected)

The first version of this note listed three "`Serve_dist` obligations" without an in-process registration. That
was wrong: it read the address registrations (`etcdLeaseServedAt`), not the handlers' run contracts, which is what
`grpcServesEnt` asks. Each entry is met by an in-process run contract:

| Entry | Run contract | Conversion |
|---|---|---|
| `LeaseTimeToLive`, none | `etcdLeaseTTLSpecW` (`etcdLeaseReadMethods`, `etcd_leaseReadMethodsOk`) | identity: it is `etcdLeaseTTLSpecV` |
| `LeaseTimeToLive`, mono | `etcdLeaseTTLSpecW` (`etcdLeaseGrantMethods`, `etcd_leaseGrantMethodsOk`) | identity |
| `LeaseTimeToLive`, revocable | `etcdLeaseTTLSpecLive γl (leaseTTLRow s γl)` | `etcdLeaseTTLSpecV_M` (`lessorLb`) |
| `LeaseLeases`, none | `etcdLeaseLeasesSpecAny` | identity (T2) |
| `LeaseLeases`, mono | `etcdLeaseLeasesSpec γl` | identity |
| `LeaseLeases`, revocable | `etcdLeaseLeasesSpecLive γl` | `etcdLeaseLeasesSpecLiveV_M` (`lessorLb`) |
| `LeaseGrant`, mono / revocable | `etcdLeaseGrantSpec{,Live}` | `etcdLeaseGrantSpec{,Live}V_M` |

The `lessorLb` lower bounds come from `srvLeaseRd`. `LeaseGrant` in mode `.none` has no entry and still falls
through to `etcdSvcRest`; the survey's T1 replaces that fallthrough with `none`.

## Checks

The VM build is clean (rc=0) for:
- etcd dist `TopLevelRobustness`, `TopLevelWitness`, `TopLevelDefs`;
- k8s dist `TopLevelRobustness`, `TopLevelWitness`, `BootBadLinked`;
- k8s `etcd3.Link`, `etcd3.SharedLand` and `compactor.DistLinked`.

The only `sorry` warnings are the pre-existing ones in `GeneratedProof/google_golang_org/grpc/balancer.lean`.

On the VM, with a full `lake build` (68789 jobs) succeeding, these all pass:
- `tcb-report --check` and every collection;
- `axiom-tok-check --check`;
- `dist-axiom-diff --check` and its selftest;
- `lease-order-check` and its selftest;
- `model-param-check`, `heapfree-check` and `auth-mediation-check --check`.

The whole `etc/gates.sh` was not run: no Go tests or k8s cluster.
