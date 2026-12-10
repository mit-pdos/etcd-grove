# S7, S8 and 5e of the promise ghost — design for coordinator-E (#90, lease-timing)

Branch `lease-promise-ghost/2026-12-10` @ `374b7a5130`. No Lean edited, nothing built. Inputs: `tmp/s23-plan.md` (S7-S9),
`notes/lease-stage-b.md` pg7-pg24 (pg22's texts 1-4 for 5e, approved in direction by coordinator-E #84 7595910631),
`notes/lease-promise-ghost-s6.md`, `notes/lease-promise-ghost-s5c.md`, `notes/lease-stage-b.md` §1.3/§2.3/§3 (the
original mint design). Go: the fork at the examples' pin (`examples/go.mod`: `upamanyus/etcd` `e1c6e849aa41`),
`server/lease/lessor.go`, `server/etcdserver/lease_primary.go`. Rows: the fixed `tmp/fpwalk.py` on `tmp/pg24/tcb.json`
(`tmp/s78-walk.sh`, outputs `tmp/s78-walk/`).

**STOP conditions checked.** S7 and S8 as designed here need **no new axiom and no axiom text change**, and touch **no
top-level statement**. Two things just outside them would: (1) the client's renewal promise over a *forwarded* renewal
(non-primary member → `leasehttp.RenewHTTP`, an axiom) needs `RenewHTTP.spec`'s text to carry the promise (§2.6): that
is `keepAliveOnce.law`'s proof (a later step), not S8, which stops at the primary's mint; (2) the lease top-level
statement (§4) is a new `TopLevelRobustness` text, by E's (B) order after `lease-s4lease` lands.

## 0. Three findings that shape S7/S8

1. **The record needs no hook in `Promote`** (S7). The plan put the record `c ↦ (τs, γl)` "at `Promote`'s first
   reading". That reading is inside the lessor (`lessor__Promote.lean:342-357`, `lessorTimeMuT_bump` at the first
   lease's `refresh`); a server update run there would need a new hook in `Promote.spec` and a case for the empty map
   (no reading: `lease.promote_finish0`, `lessor__Promote.lean:159`, records the start with `(0,0,0)`). Instead:
   - the record is made **at the spend** (`leasePromote`, before `Promote`), at `τp :=` the latest registered real time
     (`max` of `promoInvK`'s `G`, `0` if none). No clock read: every registration is a reached time
     (`[∗list] g ∈ G, realTimeLbK γk g.1`), so `realTimeLbK γk τp` holds, and `promoInvK`'s last clause (`g.1 ≤ r.1` for
     every registration not listing `c`) holds by `max`.
   - What S9 then needs, `τp ≤ τs` (the record no later than the epoch's start), comes from `Promote`'s post: its
     pre takes a **reading check** of `τp` (an update that, given the reading's `ownRealTime τ'`, proves `τp ≤ τ'`),
     and its post gives the epoch's start record `epochRec γl n τs ms D` with `τp ≤ τs`. The empty map records
     `(τp, 0, d)` instead of `(0, 0, 0)` (`promote_finish0` bumps at "any start", `lessorTimeMuQ_finish0`).
   - S9's `stampOkK_rec` gives `τ ≤ τp ≤ τs`, which is what `closeOkK_of_seal`'s older arm reads (`late_le_floor`
     needs `τ ≤ τs`): `closeOkK_of_seal`'s `promoRecK γk cε τs γl'` becomes `promoRecK γk cε τp γl' ∗ ⌜τp ≤ τs⌝`
     (S9's text, flagged here).
2. **The clock-reading server paths need the clock mirror without clock instances** (S7, S8). `clockTieInv`
   (`ClockMirror.lean:54`) needs `[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]`, which the server's sections
   do not take (the reason it is not in `kvInv`, #84 7586648442). The lessor's `xAnchor` (`InvLessor.lean:1009`)
   already solves this: it quantifies the instances existentially, pinned by `HasExt` (r44). Same here:
   `clockTieX γk := ∃ S _ hX, @clockTieInv … γk` (instance-free), in `leaseTimeInvK` under `⌜γk.lm = .revocable⌝`.
   The paths that relate a reading to a K-level bound (the registration, the reading check of finding 1, the renew
   ack's drift, S9's raise) use it with `HasExt`'s agreement.
3. **The grant's stamp, registration and promise are made at the grant's proposal, not at apply** (S8). `kvInv`'s log
   `L` is the requested log, extended at the proposer's `Propose` (pg9 rows): the "grant commit arm" of §2.3 runs in
   `LeaseGrant`'s thread, which holds the client's `realTimeLb τ0` (threaded from `grantPromise.law`'s `realTimeLbO oτ`).
   At that step every record in `promoInvK` has a prefix of `L`, so its claim is `≤ kvClaim γk L` (the grant's claim
   `c`), and registering `(τ0, dom R)` there gives `stampOkK γk c τ0` with no clock read (§1.3's `grantMint`). So the
   stamp `id ↪[γk.lt.gs]□ τ0`, its registration and the grant promise all come out of `LeaseGrant`'s commit step, and
   the stamp is in `kvInv`'s body for the apply thread (5e text 4's `srvGrantEv`). `oτ0 = none`: stamp at `τ0 := 0`
   (`realTimeLbK γk 0` from `monoNatLbOwn_0`).

## 1. S7: the record, the reading check, the registration

### 1.1 Changed definitions (defs tier)

**(a) `leaseTimeInvK`** (`LeaseTimeInv.lean:581`) — body; **ledger** (reached by the 24 axioms of `kvInv`):
```lean
-- before
def leaseTimeInvK (γk : KVNames) : IProp GF :=
  iprop(inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk))
-- after
def leaseTimeInvK (γk : KVNames) : IProp GF :=
  iprop(inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk) ∗ (⌜γk.lm = .revocable⌝ -∗ clockTieX γk))
```
with, new in `ClockMirror.lean` (moved below `LeaseTimeInv` in the import order, or `clockTieX` declared in
`LeaseTimeInv.lean` beside it):
```lean
/-- The clock mirror at the program's clock semantics, whichever it is (instance-free, as `xAnchor`). -/
def clockTieX (γk : KVNames) : IProp GF :=
  BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
    BIBase.exists fun (_ : HasExt clockExt) => @clockTieInv _ _ _ S _ _ GF _ γk
```
Why: findings 1-3 each compare a reading with a K-level bound. Producers: `leaseTimeInvK_alloc` takes the guarded
`clockTieX`; its callers (`kvInvOn_alloc_boot`'s three, `NewServerAlloc`, `NewServerAllocOn` ×2) take it from the
start, which in a revocable deployment is the dist start's mirror (`clusterStartDC_tie`, `ClusterStartClock.lean`,
pg6). **To check first (S7a)**: which other starts can allocate a revocable `kvInv` (`lmOf`); they must allocate a
mirror too (their programs run `etcdNetExts`, which has `clockExt`) or are not revocable.

**(b) Lemmas** (`LeaseTimeGhost.lean`, new, no statement change elsewhere):
- `promoRec_mint`: `inv promoN (promoInvK γk) ∗ uint.nat c ↪[eo]□ some γl ∗ monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = c⌝
  ∗ (∀ r, ⌜R.lookup c = some r⌝ → False)-free form, inside the spend` ⊢ `|={↑promoN}=> ∃ τp, promoRecK γk c τp γl ∗
  realTimeLbK γk τp ∗ □ (∀ g τ, ⌜g ∈ G⌝ … )` — stated exactly as the spend needs it in (c).
- `reachedBy_of_lbK`: `clockTieX γk ∗ realTimeLbK γk X ⊢ lease.reachedBy X` (`lease.reachedBy`: (e)).
- `register_mint` (finding 3 and (d)): `inv promoN (promoInvK γk) ∗ realTimeLbK γk τ ⊢ |={↑promoN}=> ∃ i S,
  monoListIdxOwn γk.lt.rg i (τ, S) ∗ ⌜S = dom R at the time⌝ ∗ (∀ c ∈ S, ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = c⌝)`.

**(c) The spend makes the record** (`KVAuthModel.lean`, `kvInv_claimSpend`'s sibling `kvInv_claimSpendRec`): the
spend (pg17's `eoInvK_spend`) and the record in one step, while the promote token is held, so `R.lookup c = none`
(a record of `c` carries `c ↪[eo]□ some _`, exclusive with the owned token). Mask `↑kvN ∪ ↑promoN`.

**(d) `confPtrOk`** (`InvLeasePrimary.lean:84`) — **ledger** (reached by the 4 axioms of `isServerReadM`):
```lean
-- before
def confPtrOk (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ (c : leaseConfirmation) (γt : GName),
    p ↦□ c ∗ lease.onceRecv c.done' γt ∗ token γt)
-- after
def confPtrOk (γk : KVNames) (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ (c : leaseConfirmation) (γt : GName),
    p ↦□ c ∗ lease.onceRecv c.done' γt ∗ token γt ∗
    (⌜γk.lm = .revocable⌝ -∗ ∃ τc : Rat, stampOkK γk c.claim' τc ∗ lease.xAnchorAt c.at' τc))
```
`lease.xAnchorAt t τ`: the confirmation's `at` is a reading of this boot at real time `τ` (`xAnchor (mono of t, τ)`
with `t`'s monotonic field, as `leaseAnchor`'s). `srvLeaseConfInv s` (`:171`) becomes `srvLeaseConfInv γk s`
(parameter ripple: `ReadOn.lean:88` `srvReadFieldsAtM` passes `γr.kv`, `EtcdServer__start.lean:302-330`,
`LeasePrimaryOps.lean:185-203`, `confirmLeaseClaim`, `leasePromote.spec`'s pre). Why: S8's ack needs `stampOkK γk claim
τc` and the reading of the confirmation it compares with (§2.3); `confirmLeaseClaim` stores it (§1.2).

**(e) The reading check** (`InvLessor.lean`, lease package, instance-free like `xAnchor`):
```lean
/-- **Real time has reached `X` at every later reading** (persistent): what `Promote`'s start is compared with. -/
def reachedBy (X : Rat) : IProp GF :=
  BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
    BIBase.exists fun (_ : HasExt clockExt) => iprop(∃ n : Nat, realTimeLb (G := hG.goose_globalGS) n ∗ ⌜X ≤ n⌝)
```

### 1.2 Changed specs

**`lease.lessor.Promote.spec`** (`Spec/go_etcd_io/etcd/server/v3/lease/lessor__Promote.lean:74`) — **ledger**:
```lean
-- pre:  … ∗ leaseLiveList γl q L ∗ ([∗list] id ∈ L, □ lessorWp γl id n) }}
-- after: … ∗ leaseLiveList γl q L ∗ ([∗list] id ∈ L, □ lessorWp γl id n) ∗ reachedBy X }}
-- post: {{ RET #(); levelTok lessorLvl ∗ epochHalf γl n ∗ leaseLiveList γl q L }}
-- after: {{ RET #(); levelTok lessorLvl ∗ epochHalf γl n ∗ leaseLiveList γl q L ∗
--           ∃ (τs : Rat) (ms D : Int), epochRec γl n τs ms D ∗ ⌜X ≤ τs⌝ }}
```
(binder `(X : Rat)` added). Proof: at the first reading, `realTimeLb n` with `ownRealTime τ'` gives `n ≤ τ'`
(`HasExt` pins the semantics, r44); the empty map records `(X, 0, sint.Z d)` (`promote_finish0` takes the start).
Polarity: the pre asks more (relies on more), the post claims more: true of Go because the start is a reading made
after the call began, at a real time past every bound that held at the call.

**`EtcdServer.leasePromote.spec`** (`…/EtcdServer__leasePromote.lean:46`) — **ledger**: pre `srvLeaseConfInv s` →
`srvLeaseConfInv γk s`; post's guarded arm gains the record:
```lean
      (⌜γk.lm = .revocable⌝ -∗ spRow γk mid γa (uint.nat index) ∗
        uint.nat index ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        ∃ (τp τs : Rat) (ms D : Int), promoRecK γk index τp γl ∗ lease.epochRec γl (uint.nat index) τs ms D ∗
          ⌜τp ≤ τs⌝) }}
```
`lessorOk`'s `Promote` triple (`InvApplier.lean:802`) takes the same `reachedBy X` / `epochRec` (pre and post).
`EtcdServer.ApplyLeasePrimary.spec`: unchanged text (it drops the record; `srvLessorEpoch`'s primary arm keeps it,
5e text 2 below, for S9).

**`EtcdServer.leaseFreshRead.spec`** (`…/EtcdServer__leaseFreshRead.lean:40`) — **ledger**: binder `γk := γr.kv`
(read names' KV names); post:
```lean
  {{ (t : time.Time) (err : GoInterface), RET (PairV #t #err); srvReadReader s γr ∗ (⌜err = GoInterface.nil⌝ ∨ applyErrIs err) ∗
      (⌜γr.kv.lm = .revocable⌝ -∗ ∃ (τc : Rat) (i : Nat) (S : List w64),
        monoListIdxOwn γr.kv.lt.rg i ((τc, S) : Rat × List w64) ∗ lease.xAnchorAt t τc ∗
        (⌜err = GoInterface.nil⌝ -∗ ∀ c ∈ S, ∃ P, monoListLbOwn γr.kv.rlog P ∗ ⌜kvClaim γr.kv P = c⌝ ∗
          appliedPrefixLb γr P)) }}
```
Proof: `time.Now.atomicSpec` (`Spec/time/NowAtomic.lean`) with `Q τ' _ := ∃ i S, monoListIdxOwn … (τ', S) ∗ …`; the
update registers `(τ', dom R)` (`register_mint` at `realTimeLbK γk τ'` from `clockTieX`'s raise inside the update,
where `ownRealTime τ'` gives the extension's `realTimeLb τ'`). Each listed record's prefix `P` was committed before the
read's request, so `LinearizableReadNotify`'s nil return has applied it (`appliedPrefixLb γr P`: the read's applied
lower bound over `P`; name to fix at S7b from `isReadNotify`'s spec). Go: `lease_primary.go:213-218` (`c := time.Now()`
before the read). Polarity: post claims more (ghost-only; the read's guarantee is the existing one).

**`confirmLeaseClaim`**: text unchanged except `srvLeaseConfInv γk s`; its proof stores the new conjunct: after
`leaseFreshRead` (nil) and `LeaseClaimCurrent(claim)` true (`lease_primary.go:196-198`), every `c ∈ S` has `c =
kvClaim γk P ≤ kvClaim γk A = claim` (`A` the applied prefix that `LeaseClaimCurrent` reads; `kvClaim_mono_prefix`),
so `stampOkK γk claim τc`.

### 1.3 Rows (S7)

| Name | Axioms reaching it (fpwalk) | Side | Classification |
|---|---|---|---|
| `leaseTimeInvK` (via `kvInv`) | 24: `EtcdServer.{leaseTimeToLive,monitorClusterVersions,monitorStorageVersion,rangeStream}.wp_proof`, `etcd_dist.{NewPeerHandler,RequestProgress,Serve,Watch}_dist.wp_proof`, the 15 `etcd_dist.authd.*_dist.wp_proof`, `etcd_noRefusal` | premise (an `inv` in the pre) | relies on more; the triples claim to keep it: the new conjunct is a persistent `inv` (the mirror), which only readings raise (ghost). `leaseTimeToLive.wp_proof` (its `AsPrimary` path calls `leaseFreshRead`) registers: ghost-only, keeps `promoInvK`. True of Go. |
| `confPtrOk`, `srvLeaseConfInv` | 4: `leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`, `Serve_dist` | premise (`isServerReadM`) | relies on more; claim to keep `leaseConf`'s invariant: only `confirmLeaseClaim` (`leasePrimaryLoop`, run by `start`) and `start` write `leaseConf` (`lease_primary.go:200`); none of the four paths does. True of Go. |
| `promoInvK`, `promiseInvK` | the 24 | — | text unchanged in S7 |
| `lease.lessor.Promote.spec`, `leasePromote.spec`, `leaseFreshRead.spec`, `lessorOk` | 0 (not in the deep-hash graph) | — | no axiom moves |

## 2. S8: the mints and the swap

### 2.1 The swap (`InvRequest.lean:1485`) — **ledger** (the 24 axioms of `kvInv`, through `depositAU` → `expiryEvK`)
```lean
-- before
def validUntilK (γk : KVNames) (id : w64) (X : Rat) : IProp GF :=
  iprop(∃ (γl : GName) (ts : List Rat), id ↪[γk.lp]□ γl ∗ monoListLbOwn γl ts ∗ ⌜X ∈ ts⌝)
-- after (validUntilKP's body; validUntilUnderK, promiseWitK, PEv, pevOk move down to InvRequest.lean, unchanged)
def validUntilK (γk : KVNames) (id : w64) (X : Rat) : IProp GF :=
  iprop(∃ c : w64, validUntilUnderK γk id c X)
```
`validUntilKP` becomes an `abbrev` of it (or is deleted, its users `rw`); `expiryEvKP_of_commit` then concludes
`expiryEvK`. `expiryEvK`'s text is unchanged (its meaning moves). The `List Rat` mono-lists at `lp` go: today nothing
allocates them (the client laws are hypotheses; s23 plan §2), so `lp`'s element type changes with no producer to fix.

### 2.2 `grantedOnce` (`dist/LeaseValidUntil.lean:69`) — **ledger, coordinator-E** (it was approved in this form)

The s23 risk: `grantedOnce Γ L := ∃ γl, L ↪[Γ.kv.lp]□ γl ∗ token γl` puts the token at the promise list's name, which
`pev_append` allocates fresh in the list's camera only; no Perennial lemma allocates one name fresh in two cameras (a
token at a name the token camera may already use cannot be made). **Proposal: re-point it at the grant stamp's own
token name**, minted with the stamp (finding 3):
```lean
-- LeaseTimeNames gains (defaulted, as `sp`): `go : GName := 0` -- the grant-once tokens' names, a ghost map id ↦ GName
def grantedOnce (Γ : DistView) (L : w64) : IProp GF :=
  iprop(∃ γt : GName, L ↪[Γ.kv.lt.go]□ γt ∗ token γt)
```
`grantedOnce_excl`'s proof is unchanged in shape (agreement at `go`, then `token_exclusive`). The grant's commit step
mints `L ↪[go]□ γt` (fresh key: the grant ids are distinct at `.revocable`, `kvGrantIds`) and `token γt` (fresh name),
and hands the token to `LeaseGrant`'s post. Alternative kept: `lp`'s values become pairs `(γp, γt)` (both allocated
fresh, independently): changes `validUntilUnderK`'s text again; rejected. Rows: `grantedOnce` is reached by no axiom
(fpwalk 0); its users are `ClientLaws.lean`'s `grantPromise.law` (a hypothesis, not an axiom).

### 2.3 The renewal mint

**`lease.lessor.Renew.spec`** (`Spec/…/lease/lessor__Renew.lean:63`) — **ledger** (§2.1 of stage B's `Renew` post,
never written): binders `(oτ0 : Option Nat) (c : Nat)`; pre `+ realTimeLbX oτ0 ∗ epochLb γl c` (`realTimeLbX`: the
instance-free optional bound, as `reachedBy`); the nil arm becomes
```lean
      (⌜err = GoInterface.nil⌝ ∗ (⌜xS3⌝ -∗ ∃ (ε n : Nat) (x : XEntry) (ids : List w64),
          renewTok γl id ε n x ∗ □ lessorW γl ids ε ∗ ⌜id ∈ ids ∧ c ≤ ε ∧ x.t = sint.Z ttl⌝ ∗
          (∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ⌜promiseUntilK τ0 ttl ≤ x.E⌝))) ∨ …
```
Source: `lessorTimeMuT_renewMint` (`LessorTimeTie.lean:1733`, its `∀ τ0 ≤ a.τ` with `τ0 ≤ a.τ` from the refresh's
reading against `realTimeLb τ0`), `W` from the lessor's live-set pin. Conditional on `xS3` as the lessor's mints are
(posts conditional, classical split; R4 is S9's).

**`EtcdServer.waitLeaseAckWindow.spec`** (`…/EtcdServer__waitLeaseAckWindow.lean`) — **ledger**: binder `oτ0`, pre
`+ realTimeLbX oτ0`, post `{{ (err), RET #err; leaseCtx w ctx cd ∗ (⌜err = GoInterface.nil⌝ -∗ ⌜E.γkv.lm = .revocable⌝ -∗
⌜xS3⌝ -∗ ∃ τc, stampOkK γk claim τc ∗ (∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ⌜τ0 ≤ τc + (γk.lt.D : Rat) / (1 + Clock.rho)⌝)) }}`.
Source: the confirmation's `confPtrOk` conjunct (§1.1 (d)); the check `time.Since(conf.at) <= delta`
(`lease_primary.go:235`) is a reading at `τ_ack ≥ τ0` within `δ` of `at`'s; the drift law (`Clock.readingDrift`, both
readings `xAnchor`s of this boot) and `bootCfgOk`'s `δ = ⌊D(1−ρ)/(1+ρ)⌋` give `τ_ack ≤ τc + D/(1+ρ)`.

**`EtcdServer.leaseRenewAsPrimary.spec`** (`…/EtcdServer__leaseRenewAsPrimary.lean`) — **ledger**: binder `oτ0`, pre
`+ realTimeLbX oτ0`, nil arm
`⌜err = GoInterface.nil⌝ ∗ (⌜γk.lm = .revocable⌝ -∗ ⌜xS3⌝ -∗ ∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ∃ e : w64,
validUntilUnderK γk id e (promiseUntilK τ0 ttl))`. Proof: `Renew`'s post, `waitLeaseAckWindow`'s, `srvW`'s witness
(`Renew`'s `□ lessorW` through the pins: `srvW` = `eo` record + prefix, `Nodup` from `kvInv_grantIds_nodup`), `ttlK`
from the prefix, `promiseOkK_renew` (`LeaseTimeGhost.lean:554`), `promiseK_mint` with a later credit. Go:
`lease_primary.go:255-274`.

**Callers.** `LeaseHandler` (leasehttp's server side, for forwarded renewals) passes `none` (it has no client bound;
the forwarding member's client's bound would cross `RenewHTTP`). `EtcdServer.LeaseRenew.spec` gains `oτ0` for its
local-primary path only. **Not in S8, flagged:** the client's promise over a forwarded renewal needs
`leasehttp.RenewHTTP.spec` (an axiom, fpwalk: `RenewHTTP.wp_proof` only) to carry `oτ0` and the promise; that is
`keepAliveOnce.law`'s proof, an axiom text change, for E/Upamanyu.

### 2.4 The grant mint (with 5e)

**`EtcdServer.LeaseGrant.spec`** (`…/EtcdServer__LeaseGrant.lean:79`) — **ledger**: binder `(oτ0 : Option Nat)`, pre
`+ realTimeLbKO ρ.kv oτ0` (the K-level bound; the dist layer raises the client's `realTimeLb` with the mirror), success
arm `+ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ ∃ (gid : w64) (t : w64), ⌜leaseGrantedResp's id = gid ∧ ttl answered = t⌝ ∗
grantedOnceK ρ.kv gid ∗ (∀ τ0, ⌜oτ0 = some τ0⌝ -∗ validUntilUnderK ρ.kv gid (kvClaim at the grant) (promiseUntilK τ0 t)))`
(`grantedOnceK γk L := ∃ γt, L ↪[γk.lt.go]□ γt ∗ token γt`; `grantedOnce Γ L := grantedOnceK Γ.kv L`).

**The commit step** (`KVAuthModel.lean`/`InvRequest.lean`'s commit lemmas, the grant arm): at `.revocable`, a grant
`g` of a fresh id appended after `L` (claim `c := kvClaim γk L`): `register_mint` at `τ0` (`oτ0`'s, else `0`), the
stamp `g.id ↪[gs]□ τ0`, `g.id ↪[go]□ γt` and `token γt`, and `promiseOkK_grant` → `promiseK_mint`
(`LeaseTimeGhost.lean:584,384`) with the witness `P := L ++ [e]` (the grant is live there; `Nodup` from
`kvGrantIds`). **`kvInv`'s body** (pg8's slot, `kvGrantDepM` or a new `kvGrantStampM`) gains
`[∗list] id ∈ logRevGrantIds γk.lm L, ∃ τ0, id ↪[γk.lt.gs]□ τ0` (persistent; for 5e text 4's producer), and the
authorities of `gs` and `go` (`eoInvK`'s pattern: domains = the log's revocable grant ids). Allocation: `kvInvOn_alloc_boot`
takes `ghost_map_auth gs ∅` and `go ∅` (the three callers, as pg8 did for `eo`/`sp`).

### 2.5 Rows (S8)

| Name | Axioms (fpwalk) | Side | Classification |
|---|---|---|---|
| `validUntilK`, `expiryEvK`, `depositAU` (and `kvInv`'s body: `gs`/`go` authorities, stamps) | the same 24 as `kvInv` | premise (`inv`) | relies on more; the triples claim to keep `kvInv`: the stamps/tokens change only at a grant's commit, on the `LeaseGrant` path, which `Serve_dist`'s Lease service runs: the commit is the proposer's step, ghost-only. `depositAU`'s update is told the new `expiryEvK` at a revocation's commit (apply-thread path, none of the 24). True of Go. |
| `revokeEvOwn` (S9's text; listed for completeness) | 1: `monitorClusterVersions.wp_proof` | premise (its proposals' `reqPropOk`) | its requests are cluster-version updates, `rqExpiryId = none`, arm `True`: unchanged meaning on its path. |
| `lease.lessor.Renew.spec`, `waitLeaseAckWindow.spec`, `leaseRenewAsPrimary.spec`, `LeaseGrant.spec`, `LeaseRenew.spec`, `grantedOnce` | 0 | — | no axiom moves |
| `leasehttp.RenewHTTP.spec` | `RenewHTTP.wp_proof` | — | **unchanged in S8** (see §2.3) |

## 3. 5e: pg22's texts 1-4, exact

**Text 1a. `lease.lessor.Grant.spec`** (`Spec/go_etcd_io/etcd/server/v3/lease/lessor__Grant.lean:61`) — **ledger**:
```lean
-- before
      lease.epochHalf γl ε ∗ (lease.epochEnded γl ε ∨ □ lease.lessorWg γl id ε) }}
-- after
      lease.epochHalf γl ε ∗
      (lease.epochEnded γl ε ∨ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ lease.lessorWg γl id ε)) }}
```
Why: Go's `Grant` fails without granting for `id == NoLease` (`lessor.go:301-302`, `ErrLeaseNotFound`), `ttl >
MaxLeaseTTL` (`:305-306`, `ErrLeaseTTLTooLarge`) and **an id already in the map** (`:316-317`, `ErrLeaseExists`;
reachable: a client's `LeaseGrantRequest.ID` names any live id, the fork's `tests/integration/v3_lease_test.go` `TestV3LeaseExists`; at
`.revocable` our server excludes it only by E3's premise, `LeaseGrant.spec`'s `id0 = 0`); `srvWg` holds `id ∈ (kvLeases
γk P).ids`, false of a failed grant. The lessor's proof reads the payload only on the success branch (`le.isPrimary()`
after `:317`, `:324`), where the guard holds. Polarity: the pre asks less (the triple is stronger, claims more of the
lessor): true of Go, the failure paths return before any entry is appended. Rows: 0 axioms.

**Text 1b. apply's `isApplyLessor` `Grant` triple** (`apply/Contracts.lean:454`) — **ledger**:
```lean
-- before
          (lease.epochEnded (mvccLeases γ) ε ∨ □ lease.lessorWg (mvccLeases γ) id ε) }}
-- after
          (lease.epochEnded (mvccLeases γ) ε ∨ □ (⌜grantIdsOk L id ttl⌝ -∗ lease.lessorWg (mvccLeases γ) id ε)) }}
```
(`grantIdsOk`, `apply/RestLease.lean:80`, is text 1a's guard.) Rows: `isApplyLessor` is reached by 4 axioms
(`EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`, `etcd_dist.NewPeerHandler_dist`, `etcd_dist.Serve_dist`,
`.wp_proof`), premise side (`isServerReadM`): the clause's triple is stronger, so they rely on more. None of their paths
calls `Grant` (the apply thread only). Producer: the server's lessor proof, from 1a.

**Text 2. `srvLessorEpoch`'s primary arm** (`InvApplier.lean:945-946`) — **ledger** (no axiom: fpwalk 0):
```lean
-- before
      (lease.epochEnded γl ε ∨ ⌜ε = uint.nat c⌝ ∗ ∃ Pc : List EntryModel, monoListLbOwn γk.rlog Pc ∗
        ⌜lastIsClaim γk Pc ε⌝) ∗
-- after
      (lease.epochEnded γl ε ∨ ⌜ε = uint.nat c⌝ ∗ ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        (∃ (τp τs : Rat) (ms D : Int), promoRecK γk c τp γl ∗ lease.epochRec γl ε τs ms D ∗ ⌜τp ≤ τs⌝) ∗
        ∃ Pc : List EntryModel, monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc ε⌝) ∗
```
Source: `leasePromote`'s post (§1.2), in `ApplyLeasePrimary`'s own branch. The record part is S7's (S9 reads it via
`claimMineTie`'s epoch); `eo` is what `srvWg`'s first conjunct needs.

**Text 3. The carrier of `GrantEv`** (apply package) — **ledger** (rows: `leLend`, `grantPre` reached by the same 4
as `isApplyLessor`, premise side; `lpEv`, `dispatch.spec`, `uberApplier.Apply.spec`, `srvLpFix`: 0):
```lean
-- AEnv (apply/Chain.lean:902, beside LPEv), new field:
  GrantEv : w64 → Nat → IProp GF := fun _ _ => iprop(True)
-- leLend (Chain.lean:2977), before:
def leLend (E : AEnv GF) : IProp GF :=
  iprop(□ (∀ c : w64, E.LE c -∗ ∃ ε : Nat, lease.epochHalf (mvccLeases E.γ) ε ∗
    (∀ id : w64, lease.lessorWg (mvccLeases E.γ) id ε) ∗
    (lease.epochHalf (mvccLeases E.γ) ε -∗ E.LE c)))
-- after:
def leLend (E : AEnv GF) : IProp GF :=
  iprop(□ (∀ c : w64, E.LE c -∗ ∃ ε : Nat, lease.epochHalf (mvccLeases E.γ) ε ∗
    (lease.epochEnded (mvccLeases E.γ) ε ∨
      ⌜ε = uint.nat c⌝ ∗ □ (∀ id : w64, E.GrantEv id ε -∗ lease.lessorWg (mvccLeases E.γ) id ε)) ∗
    (lease.epochHalf (mvccLeases E.γ) ε -∗ E.LE c)))
-- grantPre (Chain.lean:2836): `… ∗ E.LE cl` → `… ∗ E.LE cl ∗ (⌜grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl))`
-- new, beside lpEv (Chain.lean:2489):
def grantEv (E : AEnv GF) (rq : IRRModel) (cl : w64) (T : List w64) (v3 : Bool) : IProp GF :=
  if dispatchKind rq = .leaseGrant ∧ v3 = true then
    iprop(∀ g : LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ -∗ ⌜grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl))
  else iprop(True)
```
`dispatch.spec`, `uberApplier.Apply.spec`, `Apply.specRec` gain `apply.grantEv E rq cl T v3` beside `apply.lpEv` (pg19's
pattern); `dispatch`'s grant arm passes it into `grantPre`; the lend's two arms give text 1b's payload (`epochEnded`, or
the wand applied to the evidence). `srvLpFix` (`InvApplier.lean:956`) a 4-tuple `(E.LR, E.LE, E.LPEv, E.GrantEv) = (…,
srvGrantEv γk)`; the 40 literal environments gain `GrantEv := srvGrantEv ρ.rd.kv`. Why the claim `cl` and `ε = c`: the
producer knows the apply thread's claim, not the lessor's epoch; at the primary arm they are equal (text 2), at the
ended arm the payload is not needed.

**Text 4. The server's `GrantEv`** (`LeaseTimeGhost.lean`, beside `srvLPEv`) — new definition, **ledger**:
```lean
def srvGrantEv (γk : KVNames) (id : w64) (ε : Nat) : IProp GF :=
  if γk.lm = .revocable then
    iprop((∃ (P Pc : List EntryModel), monoListLbOwn γk.rlog P ∗
        ⌜uint.nat (kvClaim γk P) = ε ∧ Pc <+: P ∧ lastIsClaim γk Pc ε ∧ id ∉ (kvLeases γk Pc).ids ∧
          id ∈ (kvLeases γk P).ids ∧ (logRevGrantIds γk.lm P).Nodup⌝) ∗
      ∃ τ0 : Rat, id ↪[γk.lt.gs]□ τ0)
  else iprop(True)
```
(pg22's `∀ Pc, … → id ∉` is replaced by `srvWg`'s own existential form, so that `srvLeLend` builds `srvWg` from it and
the `eo` record by framing: `srvWg γk γl id ε = eo ∗ (this body)`.) Producer: `applyEntryNormal`'s grant arm: `P` the
requested prefix through the grant entry (`srvRLogLb`, L1's `kv_claimPfx_on` pattern), `Pc` the claim prefix (L1),
`id ∉` it by `kv_entry_grantFresh_on`, `id ∈ kvLeases γk P` (the grant applied, `grantIdsOk`), `Nodup` by
`kvInv_grantIds_nodup`, the stamp from `kvInv`'s body (§2.4). The pins: `srvWPins` (`InvApplier.lean`, pg23)
`lessorTimePins γl (srvWl γk) (srvWlp γk) (fun _ _ _ => True)` → `… (srvWlg γk)`, `srvWlg γk := if revocable then srvWg γk
else True`, and `srv_wvLawT` unchanged in proof. `srvLeLend`: the primary arm's `eo` record and `srvGrantEv` give `srvWg`.

## 4. The lease top-level statement (by E's (B) order: written on this branch after `lease-s4lease` lands)

**Where it is today.** The workload exists: `examples/etcd/dist/leasetiming` (kind `LeaseTiming = 11`,
`deployment.go:33`; `TopLevelDefs.lean`'s `Workload` already lists it), its proofs `Proof/…/dist/leasetiming/` with
`Node.spec`'s `sorry` and the client laws as hypotheses. `etcd_safe` (`Spec/…/examples/etcd/dist/TopLevelRobustness.lean`)
already quantifies over every deployment, so a leasetiming workload is nominally inside it; what is missing is its
proof, and the statement's `Hexp` premise is not needed for it (`needsNoExpiry` is `false` for kind 11:
`TopLevelDefs.lean:102`). `leaseexpiry` (kind 9) and `authlease` (kind 6, `needsNoExpiry`) are the other lease workloads.

**Sketch.** Either `etcd_safe` itself once the kind-11 arm is proved (no new statement), or, if E wants the lease
result visible on its own, `etcd_leasetiming_robust.spec` beside it: `etcd_robust.spec` with the deployment restricted
to `d.workloads.all (·.kind = 11)` and `d.cfg`'s lease mode revocable, same premises minus `Hexp`, same conclusion
`RobustWithAssumption etcdEnvAssumption (servers d σs) (clients d σc ++ nodeMachines d σn) g (threads := etcdThreads)
(bound := etcdSteps)`. What its checker panics on (the Go file's header): (1) porcupine finds the history of cached
reads, writers' guarded writes and linearizable reads not linearizable against the per-key register model; (2) the
cache sees, while `now < deadline` on its own clock, the server say its lease is gone (`KeepAliveOnce` TTL ≤ 0) or
`k/own` no longer carries its lease. Both are "a promise outlived real time": (2) directly, (1) through a write the
server applied while a cache still served.

**What it needs from S7-S9.** The workload's proof takes `grantPromise.law`, `keepAliveOnce.law`, `revoke.law` and
`commitLeased.law` as hypotheses (`ClientLaws.lean`); a statement needs them proved from the server:
- `grantPromise.law`: S8's grant mint (§2.4) and `grantedOnce`'s re-pointing (§2.2), the client's `realTimeLb τ0`
  carried over gRPC to `LeaseGrant.spec`'s `realTimeLbKO` (the dist layer);
- `keepAliveOnce.law`: S8's renewal mint (§2.3) on the primary, **and the forwarded path through `RenewHTTP` (an axiom
  text change, §2.3)**; its not-found arm (`grantEnded`) is S9's expiry evidence (`revokeEvOwn`'s
  `promisesPastUpTo`, the commit's `expiryEvKP_of_commit`), as is the `own/k` law's;
- the swap (§2.1) so that the laws' `validUntil` is the promise the server mints; S7's record/registration are what
  S9's close reads (`closeOkK_of_seal`); S9's `revokeExpiredLease` `sorry` and `R4` (`xS3` at the server) for a
  sorry-free close; the clock stall transfer for S3 at `NodeMain` (lease-timing-scw-proof's session 14 finding).

**Does `Wg` trivial (the grant-side promise not covered) limit it?** Yes, until 5e lands: with `Wg := True`,
`Expired`'s `.grant` arm gives no witness, so `closeOkK_of_seal` cannot rule out an older-epoch promise for a lease
granted in the sealed epoch (`hno`), and the expiry revocation of such a lease has no `promisesPastUpTo`: the close is
unprovable exactly for leases granted under the current claim and expired in it. The leasetiming workload does this
constantly (every acquisition grants, idles may let it expire), so `keepAliveOnce.law`'s not-found arm and the `own/k`
law are blocked by it. 5e (with S8) is therefore on the statement's critical path; it does not change the statement's
text.

## 5. Order, sizes, buildable steps, collisions

| Step | What | Size (lines) | Builds alone? | Ruling / ledger |
|---|---|---|---|---|
| S7a | `clockTieX`, `reachedBy`, `leaseTimeInvK`'s guarded mirror, allocation at the starts (check which starts are revocable first) | 150-300 | yes | ledger (`leaseTimeInvK`); E: the instance-existential form |
| S7b | `register_mint`, `leaseFreshRead.spec`'s registration (time.Now's AU), `confPtrOk γk`/`srvLeaseConfInv γk` ripple, `confirmLeaseClaim` stores `stampOkK` | 300-500 | yes | ledger (`leaseFreshRead.spec`, `confPtrOk`) |
| S7c | `Promote.spec`'s `reachedBy X`/`epochRec` (lessor proof: the first reading, `promote_finish0` at `(X,0,d)`), `lessorOk`, `kvInv_claimSpendRec`, `leasePromote.spec`'s record | 250-450 | yes (with the temporary `sorry` at `lessor__Promote.lean:895`, as pg21-24) | ledger (`Promote.spec`, `leasePromote.spec`) |
| S8a | the swap (`validUntilK`), `validUntilKP` folded, the `unfold` lists (s23 §2 table) | 100-250 | yes | ledger (2026-12-08's change, applied) |
| S8b | `Renew.spec`'s post, `waitLeaseAckWindow.spec`, `leaseRenewAsPrimary.spec`'s mint, `LeaseRenew`/`LeaseHandler` callers | 400-700 | yes | ledger (3 specs) |
| S8c+5e | `gs`/`go` names and authorities, the grant commit's stamp/registration/mint/token, `LeaseGrant.spec`, `grantedOnce` re-pointed; texts 1a, 1b, 2, 3, 4; `srvWPins`' `Wg` real | 700-1100 | **only together** (text 3's carrier and the producer need the stamp; pg19's lesson: the carrier's `Apply.specRec` pre fails without the producer) | ledger; E: `grantedOnce` (§2.2), texts 1-4 |

Total ~1900-3300. Each step's cone: `etc/importers.py --leaves` of the first edited module, by file on the VM (one
build at a time).

**Collisions** (`tmp/s78-coll.sh`, `git diff --name-only` from each branch's merge base):
- d4's watchdist (`robust-watchdist`, `-s1run`, `-s3`): `InvRequest.lean` (S8a's swap), `KVAuthModel.lean` (S7c's
  `kvInv_claimSpendRec`, S8c's body), `NewServerAlloc.lean`/`NewServerAllocOn.lean` (S7a/S8c allocation),
  `EtcdServer__applyEntryNormal.lean` (5e's producer), `ReadOn.lean` (S7b's `srvLeaseConfInv γk`), `NewServerR.lean`.
  The heaviest overlap: land watchdist first or rebase S7a/S8c on it.
- d4's nsspec (`robust-nsspec`) and `robust-watchdist-h1`/`-spike`: `NewServerR.lean` only (S7a/S8c touch it only if
  the allocation's arguments change; `NewServerR` is vacuous at `.revocable`).
- proving-2's S0 (`robust-s0-cc`, `-f9a`, `-fix`, `-lt`): `Spec/…/NewServer.lean` and `NewServerR.lean`. S7/S8 do not
  edit `NewServer.spec`; only if the allocation needs a new `NewServer` pre conjunct (not planned: the mirror comes in
  through `kvInv`'s allocation, below `NewServer`). F-1: no branch found by name; no file overlap known.
