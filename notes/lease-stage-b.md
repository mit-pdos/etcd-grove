# Lease timing, stage B: the lessor ghost, the promises' authority, and the floor (design, for review)

#90, item 1, choice (A) (coordinator-E 7510851262). This note is the design, written before any code. It
closes the `KV-DEP: §10` `sorry` of `EtcdServer.revokeExpiredLease.wp_proof` without a vacuous closure and
without an interim axiom. `renewMint.law` becomes a lemma that `leaseRenewAsPrimary.wp_proof` proves.

The approved statements (ledger 2026-12-08, "the expiry evidence is made in two halves", revisions 1-3) stay
as they are:
- `validUntilUnderK` (the witness folded in);
- `validUntilK := ∃ c, validUntilUnderK`;
- `promisesPastUpTo`;
- `promiseClaim` as a lemma;
- `expiryEvK_of_commit`;
- `revokeEvOwn`'s `some` arm carries `£ 1 ∗ promisesPastUpTo γk L c`.

This note adds the ghost state that proves them. Go line numbers are at the fork's `84bbc6b`:
- `ls` = `server/lease/lessor.go`;
- `lp` = `server/etcdserver/lease_primary.go`;
- `lg` = `server/lease/lease.go`.

## 0. Summary for the reviewer: two blockers and the size

**(B1) BLOCKER: the pile-up floor is unprovable over Perennial's float model.**
- `Promote`'s second loop computes `delay` with float64 arithmetic (`ls:562-566`). Perennial's
  `FloatOps` are uninterpreted.
- The conversion `time.Duration(rateDelay)` is translated to `ArbitraryInt`.
- `lessor__Promote.lean:298-306`: `wp_float64_div/mul/sub`, then `wp_ArbitraryInt as %x`.
- So in the model, the pile-up `refresh(delay + extend)` (`ls:568`) can set **any** expiry. The floor
  `e ≥ s + D + TTL` (the ledger's L1 and (iii), the pile-up row) cannot be proved, with or without `wp_gapLess`.
- The branch is reachable: 1000 or more live leases. That is revision 3, "(a)".

Options, for the coordinator:
- **(B1-a) A Perennial change:** IEEE-754 semantics for `float64` `div`/`mul`/`sub` and for the float→int
  conversion, or at least monotone and error-bounded specs of them. General, but large: Perennial's float model
  is deliberately uninterpreted today.
- **(B1-b) A trust-boundary axiom here, named and narrow:** the three float steps and the conversion at
  `ls:562-566` give `delay` within 1 ns of the real-number value `k/target − (rem − base)` (in ns). This is
  an axiom about Go's float semantics, not about etcd. It needs an axiom review and a Go evidence test
  (`examples/...`, many `k`, `target`, `rem`).
- **(B1-c) A fork change:** integer arithmetic for `rateDelay`, as
  `time.Second*time.Duration(expires)/time.Duration(target) − (remaining − baseWindow)`. This is the same
  behaviour up to rounding (CLAUDE.md, "The code under test": "a self-contained part uses Go semantics Perennial
  does not support"). It needs coordinator-E's OK and a re-run of the table's pile-up row. Upstream keeps its
  floats.

Recommended: (B1-c), the smallest trust base. The design below is written so that the floor lemma takes
"`delay ≥ k/target − (rem − base) − 1`" as the one fact about that step. Each option discharges it differently.

**(B2) Size: about 4,500 lines, well above the ~2k threshold** (§8). The server side above the lease package is
most of it: the promotion records, the confirmations' registration, the read's linearization fact, the
apply-thread epoch tie and the grant stamp. Upamanyu may prefer to land the server side with an open item.

**Specs above the lease package that change** (they need coordinator-E's OK before anything is built on them):
- `leaseRenewAsPrimary.spec`, `waitLeaseAckWindow.spec`, `leaseFreshRead.spec`, `leasePromote.spec`,
  `ApplyLeasePrimary.spec` (the threaded epoch half), `confirmLeaseClaim.spec` (unchanged text; its invariant
  changes);
- the defs `lessorOk`, `srvLeaseClaimInv`, `srvLeaseConfInv`, `KVNames` (new fields), `kvInv`'s grant arm (the
  grant stamp and the grant promise).

All are listed in §2.3 and drafted in §7.

## 1. The ghost

### 1.1 What each part is for (the closure, in one paragraph)

At `revokeExpiredLease`, claim `c` is read first (`lp:350`), then `Expired(L) = true` under `le.mu`'s read lock
(`lp:354`, `ls:498-503`). Let `ε ≥ c` be the lessor's epoch at the reading. Every promise `(k, X)` of `L` with
`k ≤ c` must be `≤` real time now (`realTimeLbK γk X`), including promises minted later. Three facts give this:
- **(S) same epoch** (`k = ε`, so `ε = c`): every promise tagged `ε` is `≤` some entry of L's expiry history in
  epoch `ε` on the lessor that owns `ε`. Within an epoch the entries only grow. A reader that finds L expired
  *seals* `(L, ε)` at the current entry, and no entry follows a seal. So every promise tagged `ε` is `≤` the
  sealed expiry `≤ τn`.
- **(F) older tags** (`k < ε`): every promise tagged `k` is `≤ τ_reg + (D + t)/(1+ρ)` for a registered real time
  `τ_reg` that every later promotion record exceeds (`stampOkK`). L's first entry in epoch `ε` decides the rest:
  - **promoted** (L was in the map at `Promote(ε)`): every entry of `(L, ε)` is `≥ τ_rec(ε) + (D + t)/(1+ρ)`
    (L1). With `τ_reg ≤ τ_rec(ε)`, this gives `X ≤ τn`;
  - **granted in ε**: no promise of L has a tag `< ε`. L's only grant is after `ε`'s entry, so L is live at no
    prefix whose claim is `< ε`, which contradicts the promise's folded witness.
- **(W) the witness** (`validUntilUnderK`'s second conjunct, from O1): `L` is live at a committed prefix whose
  latest claim is the tag.

### 1.2 Lessor-level ghost (package `lease`, generic: it names no KV state)

A new component of `LessorRdNames`, `lrnTime γr : LessorTimeNames`, pinned like the others:

```lean
structure LessorTimeNames where
  ep  : GName   -- the promotion epoch: monoNat (authority split: lessorMu's half, the apply thread's half)
  xh  : GName   -- ghost map: id ↦ GName of the lease's expiry history (monoList XEntry)
  sl  : GName   -- ghost map (id, ε) ↦ XEntry, persistent elements: the seals
  ee  : GName   -- ghost map ε ↦ (), persistent: epochs whose primacy has ended (Demote)
  es  : GName   -- ghost map ε ↦ (Rat × w64 × Duration), persistent: the epoch's start (first reading's τ, mono; D)
  wv  : GName   -- saved predicates fixed at NewLessor: W (live ids at an epoch), Wp (promotion), Wg (grant)

inductive XKind | promote | grant | renew   -- (step 2 as coded: no `pile` kind; see §5's pile-up row)

/-- One finite expiry write of a lease, in epoch `ep`: the expiry's monotonic value `m`, its real lower
bound `E` (`realExpiry e (some a) = some E`), the anchor's real time `τa`, the TTL `t`. -/
structure XEntry where
  ep : w64
  kind : XKind
  m : w64
  E : Rat
  τa : Nat
  t : w64
```

**The epoch** is `monoNatAuthOwn γt.ep q ε` (fractional, so a reader under `RLock` reads it).
- `lessorMu q` holds `q/2`. The apply thread holds `1/2` (`epochHalf γl ε`), passed to `Promote`, `Grant` and
  `Revoke`.
- `epochLb γl ε := monoNatLbOwn γt.ep ε`.
- `Promote(n)` raises it to `n` (a ghost argument, `ε < n`) under the write lock with both halves. `Demote`
  leaves it.

**The history** of lease `id` is `monoListAuthOwn γh q h` (`id ↪[γt.xh]□ γh`).
- `lessorMu q` holds `q/2`; the invariant `lessorTimeInv` holds `1/2`.
- Writers (write lock) append with both. Readers take `xhistLb γl id h := ∃ γh, id ↪[γt.xh]□ γh ∗
  monoListLbOwn γh h`.

**The invariant** (persistent `inv`, not under `le.mu`):

```lean
def lessorTimeInv (γl : GName) : IProp GF := iprop(∃ (H : GMap w64 (List XEntry))
    (Sl : GMap (w64 × w64) XEntry) (Ee : List w64) (Es : GMap w64 (Rat × w64 × Duration)),
  ([∗map] id ↦ h ∈ H, xhistHalf γl id h) ∗ ghost_map_auth γt.sl 1 Sl ∗ ghost_map_auth γt.ee 1 Ee' ∗
  ghost_map_auth γt.es 1 Es ∗
  -- (mono) within an epoch, the entries of a lease never go down
  ⌜∀ id h, H !! id = some h → epochMono h⌝ ∗
  -- (seal) a seal is the last entry of its epoch, and the clock has passed it
  ([∗map] (id, ε) ↦ x ∈ Sl, machineClockLb x.m ∗
     ⌜∃ h, H !! id = some h ∧ lastInEpoch h ε = some x⌝) ∗
  -- (L1) after a promote entry of epoch ε, every entry of ε is at least the epoch's floor
  ⌜∀ id h ε τs ms D, H !! id = some h → Es !! ε = some (τs, ms, D) → promotedIn h ε →
     ∀ x ∈ h, x.ep = ε → τs + (sint.Z D + sint.Z x.t * 10^9 : Rat) / (1 + rho) ≤ x.E⌝ ∗
  -- the entries' payloads: a grant entry of epoch ε carries the caller's `Wg id ε`, a promote entry `Wp id ε`
  ([∗map] id ↦ h ∈ H, [∗list] x ∈ h, xPayload γl id x))
```

where:
- `epochMono h := ∀ i j x y, i < j → h[i]? = some x → h[j]? = some y → x.ep = y.ep → x.E ≤ y.E`;
- `lastInEpoch` is the last entry with that epoch;
- `promotedIn h ε` holds when `h`'s first entry of epoch `ε` is `.promote`;
- the `(seal)` clause with `(mono)` gives that no `ε` entry follows a seal of `ε`. A writer that would append
  one has just read the clock below `x.m` (`Renew`'s re-check, `ls:470`), while the seal holds
  `machineClockLb x.m`. That contradicts the boot's monotonic clock. The needed lemma
  `machineClockLb_le_readAU` (a lower bound is at most the next reading) is S2's `machineHist` fact; to check.

**Persistent facts it hands out:**

```lean
def sealed (γl : GName) (id ε : w64) (x : XEntry) : IProp GF := (id, ε) ↪[γt.sl]□ x
def epochEnded (γl : GName) (ε : w64) : IProp GF := ε ↪[γt.ee]□ ()
def epochStart (γl : GName) (ε : w64) (τs : Rat) (ms : w64) (D : Duration) : IProp GF := ε ↪[γt.es]□ (τs, ms, D)
def renewTok (γl : GName) (id ε : w64) (x : XEntry) : IProp GF :=
  iprop(∃ h, xhistLb γl id h ∗ ⌜x ∈ h ∧ x.ep = ε⌝)
```

**`lessorMu q` gains:**
- `q/2` of the epoch;
- `q/2` of every live lease's history;
- the primacy tie: `demotec ≠ nil → □ W L ε ∗ (every live id has an entry of epoch ε, as its last)`;
- `demotec = nil → epochEnded γl ε`.

Here `W`, `Wp` and `Wg` are the saved predicates pinned at `γt.wv`:
- `W : List w64 → w64 → IProp GF` (the live ids at the epoch);
- `Wp : w64 → w64 → IProp GF` (an id was live when the epoch began);
- `Wg : w64 → w64 → IProp GF` (an id was granted after the epoch began).

They are fixed at `NewLessor`, as `lessorGuard`'s `GA` is. The server instantiates them in §1.3.

**`isLeaseObj`** is unchanged. The history is per id, not per `*Lease` (Recover makes new objects). **`lessorRdInv`**
gains `inv lessorTimeN (lessorTimeInv γl)` through `LessorRdNames`.

### 1.3 Server-level ghost (package `etcdserver`, defs tier)

**New `KVNames` fields.** (Or one field `lt` naming an agreement of the tuple, to keep `KVNames` stable; §6
weighs this.)
- `pr : GName`: the promotion records, a ghost map `c ↦ (τ, γl)`.
- `rg : GName`: the registrations, a mono-list of `(τ, S)` with `S : List w64`.
- `eo : GName`: the epoch owners, a ghost map `c ↦ γl`, persistent.
- `gs : GName`: the grant stamps, a ghost map `id ↦ τ0`, persistent.
- `D : Duration` and `minTTL : w64`: the cluster's promote extension and minimum TTL. One per cluster, as `cret`.
  `bootCfgOk` pins every member's to them (to confirm: §6, point 3).

**The promotion records' invariant** `promoInvK γk`:

```lean
def promoInvK (γk : KVNames) : IProp GF := iprop(∃ (R : GMap w64 (Rat × GName)) (G : List (Rat × List w64)),
  ghost_map_auth γk.pr 1 R ∗ monoListAuthOwn γk.rg 1 G ∗
  ([∗map] c ↦ r ∈ R, realTimeLb r.1 ∗ ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = c⌝) ∗
  ([∗list] g ∈ G, realTimeLb g.1 ∗ ([∗list] c ∈ g.2, ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = c⌝)) ∗
  ⌜∀ g ∈ G, ∀ c r, R !! c = some r → c ∉ g.2 → g.1 ≤ r.1⌝)

def promoRecK (γk : KVNames) (c : w64) (τ : Rat) (γl : GName) : IProp GF := c ↪[γk.pr]□ (τ, γl)

/-- A registered real time `τ`, validated for claim `k`: every record existing at registration is for a
claim `≤ k`, so every record of a claim `> k` was made later, at a real time `≥ τ`. -/
def stampOkK (γk : KVNames) (k : w64) (τ : Rat) : IProp GF :=
  iprop(∃ i S, monoListIdxOwn γk.rg i (τ, S) ∗ ⌜∀ c ∈ S, uint.Z c ≤ uint.Z k⌝)

theorem stampOkK_rec : inv promoN (promoInvK γk) ∗ stampOkK γk k τ ∗ promoRecK γk c τp γl ∗ ⌜k < c⌝
    ={↑promoN}=∗ ⌜τ ≤ τp⌝
theorem stampOkK_mono : k ≤ k' → stampOkK γk k τ ⊢ stampOkK γk k' τ
```

A record is created **inside a clock read's atomic update** (`readAU`'s `ownRealTime τ'` at `⊤`). At that point
every registered `g.1` has `realTimeLb g.1 ≤ τ'`, so the last clause holds for the new record. A registration is
made inside a clock read too, with `S := dom R`.

**The promises' invariant** `promiseInvK γk`. It owns `γk.lp`'s authority (O2's answer: neither the lessor's
invariant nor `kvInv`; a cluster-level invariant beside `kvDepInv`):

```lean
def promiseInvK (γk : KVNames) : IProp GF := iprop(∃ (Lm : GMap w64 GName),
  ghost_map_auth γk.lp 1 Lm ∗
  [∗map] id ↦ γl ∈ Lm, ∃ ps : List (w64 × Rat), monoListAuthOwn γl 1 ps ∗
    [∗list] p ∈ ps, promiseOkK γk id p.1 p.2)

def promiseOkK (γk : KVNames) (id c : w64) (X : Rat) : IProp GF := iprop(
  -- (F) older tags: below every later promotion's floor
  (∃ τ t, stampOkK γk c τ ∗ ttlK γk id t ∗ ⌜X ≤ τ + (sint.Z γk.D + sint.Z t * 10^9 : Rat) / (1 + rho)⌝) ∗
  -- (S) the same epoch: below an entry of epoch c on c's lessor, or a grant promise with its stamp
  ((∃ γl x, c ↪[γk.eo]□ γl ∗ lease.renewTok γl id c x ∗ ⌜X ≤ x.E⌝) ∨
   (∃ τ0 t, id ↪[γk.gs]□ τ0 ∗ ttlK γk id t ∗ ⌜X = promiseUntil τ0 t⌝)))
```

Here `ttlK γk id t` says `t = grantTTL γk.minTTL ttl` for the grant entry of `id` (`kvGrantTTL`; persistent,
from `kvInv`'s log).

**The server's instances of the lessor's saved predicates** (at `NewServer`):
- `W ids ε := ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ ∀ id ∈ ids, id ∈ (kvLeases γk P).ids⌝`;
- `Wp id ε := ∃ P, monoListLbOwn γk.rlog P ∗ ⌜lastIsClaim P ε ∧ id ∈ (kvLeases γk P).ids⌝` (P ends with ε's entry);
- `Wg id ε := ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ id ∉ (kvLeases γk (claimPrefix P ε)).ids ∧
  id ∈ (kvLeases γk P).ids⌝ ∗ ∃ τ0, id ↪[γk.gs]□ τ0`.

**The apply thread's epoch tie** (beside `apply.claimHalf`): `epochHalf γl ε ∗ (⌜ε = cl⌝ ∨ epochEnded γl ε)`.
It also needs `cl ≠ 0 → ...` with `cl` the latest applied claim.
- `ApplyLeasePrimary(own)`: `leasePromote(n)` gives `ε := n = cl`.
- `ApplyLeasePrimary(other)`: `leaseDemote` gives `epochEnded γl ε`.
- `loadLeaseClaim`: it demotes unless the loaded claim is `mine = ε`.

`srvLeaseClaimInv` gains `m ≠ 0 → lease.epochLb γl m ∗ m ↪[γk.eo]□ γl` for `leaseClaimMine = m`.

**The confirmation pointer** `confPtrOk` gains, for a confirmation `(claim, at)`:
- `stampOkK γk claim τc ∗ Clock.bootReading (at.mono, τc)`: validated at `confirmLeaseClaim`, as below.

## 2. The spec changes

### 2.1 Lease package (before → after; each with its drafted ledger entry in §7)

**`lessor.Renew.spec`** (O1). It gains `(τ0 : Option Nat)` and the caller's `realTimeLbO τ0`. Success gives the
refresh's token:

```
before:  {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }} … {{ (ttl err), levelTok lessorLvl ∗
           (⌜err = nil⌝ ∨ ErrNotPrimary ∨ ErrLeaseNotFound) }}
after:   {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ realTimeLbO τ0 }} … {{ (ttl err),
           levelTok lessorLvl ∗
           ((⌜err = nil⌝ ∗ ∃ (ε : w64) (x : XEntry), renewTok γl id ε x ∗ epochLb γl ε ∗ ⌜x.t = ttl⌝ ∗
              (∃ ids, ⌜id ∈ ids⌝ ∗ □ lessorW γl ids ε) ∗
              (∀ τ, ⌜τ0 = some τ⌝ -∗ ⌜promiseUntil τ ttl ≤ x.E⌝)) ∨ ErrNotPrimary ∨ ErrLeaseNotFound) }}
```

- `lessorW γl ids ε` reads `W` at the pinned name.
- The entry is `refreshKeepLater`'s write, `.renew` kind. When it keeps the old expiry, the entry repeats the
  old one (same `E`, its anchor kept). `promiseUntil τ ttl ≤ x.E` because `τ ≤ τa` (the read's `ownRealTime`)
  and `x.E ≥ τa + ttl/(1+ρ)` (the max).
- The proof's new step: at the re-check (`ls:470`), inside `expired()`'s read update, `lessorTimeInv` holds no
  seal of `(id, ε)`. A seal would hold `machineClockLb x.m` with `x` the current entry, and the reading
  `< x.m` contradicts it. So the append keeps `(seal)`.

**`lessor.Promote.spec`.** It gains the epoch, the ghost number, the payload and the first reading's update:

```
before:  ∀ lp γl d, {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound⌝ ∗ ⌜receiptBound GF ≤ 2^62⌝ }} … {{ levelTok lessorLvl }}
after:   ∀ lp γl d (ε n : w64) (L : List w64) (PQ : Nat → w64 → IProp GF),
         {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound⌝ ∗ ⌜receiptBound GF ≤ 2^62⌝ ∗ ⌜uint.Z ε < uint.Z n⌝ ∗
            epochHalf γl ε ∗ leaseLiveList γl L ∗ ([∗list] id ∈ L, □ lessorWp γl id n) ∗ □ lessorW γl L n ∗
            Clock.readAU clockMinReading PQ ∗ <(B1)'s fact> }} …
         {{ levelTok lessorLvl ∗ epochHalf γl n ∗ leaseLiveList γl L ∗
            ((⌜L = []⌝ ∗ Clock.readAU clockMinReading PQ) ∨
             (∃ τ m, PQ τ m ∗ epochStart γl n τ m d)) }}
```

- `leaseLiveList γl L` is the owner's agreement on the live ids (from `leaseOwnW`'s half, which the apply thread
  holds).
- `PQ` runs at the first lease's `refresh` clock read (`ls:529`). The server creates `promoRecK` there.
- The first loop appends `.promote` entries `≥ τs + (d + t)/(1+ρ)`.
- The pile-up refreshes append no entry of their own: `Promote` appends one `.promote` entry per lease, its final
  expiry, before it releases the lock (step 2 as coded). It keeps L1 by §2.2's floor and (B1).

**`lessor.Demote.spec`:**

```
before:  {{ isPkgInit ∗ lessorInv lp γl }} … {{ True }}
after:   ∀ lp γl (oε : Option w64), {{ isPkgInit ∗ lessorInv lp γl ∗ epochHalfO γl oε }} …
         {{ epochHalfO γl oε ∗ (∀ ε, ⌜oε = some ε⌝ -∗ epochEnded γl ε) }}
```

`oε = none` is `updateLeadership`'s caller, which holds no half. `epochEnded` is minted at `demotec := nil`
(`ls:587-590`) for the current epoch.

**`lessor.Grant.spec`.** It gains the epoch half, the grant stamp and the primary branch's obligations:

```
pre   += epochHalf γl ε ∗ realTimeLbO oτ0 ∗ (epochEnded γl ε ∨ □ lessorW γl (L ++ [id]) ε ∗ □ lessorWg γl id ε)
post  += epochHalf γl ε ∗ (success arm) ((primary: ∃ x, renewTok γl id ε x ∗ ⌜x.kind = .grant⌝ ∗
           (∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ⌜promiseUntil τ0 x.t ≤ x.E⌝)) ∨ (not primary: True))
```

**`lessor.Revoke.spec`.** pre `+= epochHalf γl ε ∗ (epochEnded γl ε ∨ □ lessorW γl (L.erase id) ε)`; post
`+= epochHalf γl ε`. The history auth of `id` goes back to the invariant whole, since `id` is never granted again.

**`lessor.Recover.spec`.** pre `+= epochHalf γl ε ∗ epochEnded γl ε` (the restore demotes first, lease-fix7);
post `+= epochHalf γl ε`. Every recovered lease starts with an empty history: forever, no entry.

**`lessor.Expired.spec`** (the seal). Post, true arm, `+=`:

```
∃ (ε : w64) (x : XEntry), epochLb γl ε ∗ sealed γl id ε x ∗ realTimeLb τn ∗ ⌜x.E ≤ τn⌝ ∗
  (∃ h, xhistLb γl id h ∗ ⌜firstInEpoch h ε = some x0 …⌝) ∗ (payload of the first entry of ε: Wp or Wg)
```

The seal is minted after `expired()` returns true, still under `RLock`. The reader's `q/2` of the history agrees
that the current entry is the last of epoch `ε`, and `Lease.expired.spec`'s post gains `machineClockLb mono` with
`mono ≥ x.m` (its post gives `realTimeLb τn` today; the reading's `mono` is added).

**`Lease.expired.spec`.** The true arm `+= ∃ mono, machineClockLb mono ∗ ⌜e.hasMono → e.ext' ≤ mono − s⌝`.

**`NewLessor.spec`.** It takes `W Wp Wg` and returns `epochHalf γl 0` and `lessorTimePins γl W Wp Wg`. The epoch
starts at 0 (claims start at 1).

**Unchanged:** `Lookup`, `Leases`, `Attach`, `Detach`, `GetLease`, `Checkpoint`, `refresh`, `refreshKeepLater`,
`Remaining`, `forever`. Their pre/post texts stay, but the definitions they name (`lessorInv`, `lessorRd`) change.

### 2.2 `Promote` on `wp_gapLess`

The sort at `ls:542` uses `sort.«Sort».wp_gapLess` at `some g`, with:
- `g.clk t := machineClockLb (W64 t)` (this boot's monotonic clock, `Int` nanoseconds);
- `g.key l := sint.Z (expiry of l).ext' + s` (the expiry's monotonic value: the first loop wrote every lease, so
  `hasMono`);
- `g.T0 := ` the `mono` of the last first-loop reading, which the caller holds as `machineClockLb`.

**The `Less` premise.** `sorter_byExpiry` becomes `sorter_byExpiryGap`. `Less(i, j)` calls `Remaining()` on `a`,
then on `b` (Go's left-to-right evaluation). `Remaining`'s spec gives `d = e.ext' − (mono − s)` when the expiry
has a monotonic reading. This is `remainingOf`'s first disjunct today; `Remaining.spec`'s post gains
`∃ mono, machineClockLb mono ∗ ⌜e.hasMono → sint.Z d = e.ext' + s − mono⌝` (no saturation within 292 years). It
also needs `mono ≥ t` from the `readAU r` bound with `r := t`. So:
- `u := mono_a`, `v := mono_b`, `u ≤ v`;
- `r = (d_a < d_b)` gives `true → key a < key b` and `false → key b ≤ key a + (v − u)`.

That is `notes/sort-gapless.md` §2, in Lean.

**The floor (§1's inequality).** The post gives `nearSorted key (T1 − T0) l'` and `machineClockLb T1`. In the
second loop:
- `τ_b` (base reading) `≥ T1`;
- `s := ms`, the epoch start's `mono`, `≤ T0`.

Case 2 of `sort-gapless.md` §1 then needs `e_b − e_p ≤ T1 − T0 ≤ τ_b − s` (`b` precedes `p` in `l'`) and
(B1)'s `delay_l ≥ k_l/target − (rem_l − rem_b) − 1`. Case 1 needs only (B1). Both give
`t + delay_l + D + TTL ≥ s + D + TTL`, in monotonic nanoseconds.

The real-time form for L1 is `x.E = reachBound (t_mono, τ_t) (t_mono + delay + D + TTL) ≥ τs + (D + TTL)/(1+ρ)`.
It holds because `delay ≥ −(t_mono − s)` and the drift law between the epoch start's reading and the anchor
(`Clock.readingDrift`, pairwise in one boot: `(t_mono − s) ≤ (1+ρ)(τ_t − τs)`).

### 2.3 Above the lease package (flagged: coordinator-E's OK needed before building on them)

| Spec / def | Change |
|---|---|
| `lessorOk` (`InvApplier.lean:711`) | the `Promote` and `Demote` triples take §2.1's new pre/posts at the lessor's names; it adds `lessorTimePins γl W Wp Wg` at the server's `W Wp Wg` |
| `EtcdServer.leaseRenewAsPrimary.spec` | `+ (oτ0 : Option Nat) ∗ realTimeLbO oτ0 ∗ inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk)`; success `+ ∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ∃ e, validUntilUnderK γk id e (promiseUntil τ0 ttl)` |
| `EtcdServer.waitLeaseAckWindow.spec` | `+ realTimeLbO oτ0`; nil arm `+ ∃ τc, stampOkK γk claim τc ∗ (∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ⌜τ0 ≤ τc + δ·(1+ρ)… ⌝)`, with δ from `bootCfgOk` |
| `EtcdServer.leaseFreshRead.spec` | post `+ ∃ τc i S, monoListIdxOwn γk.rg i (τc, S) ∗ Clock.bootReading (t.mono, τc) ∗ (⌜err = nil⌝ -∗ ∃ A, applied-lb A ∗ ⌜∀ c ∈ S, c-entry ∈ A⌝)` (from `LinearizableReadNotify`'s `readServed`, with `Q A := ∀ c ∈ S, claim c ∈ A`) |
| `confirmLeaseClaim` | text unchanged; `srvLeaseConfInv`'s `confPtrOk` gains `stampOkK` (validation: `LeaseClaimCurrent(claim)` true after the read, with `srvLeaseClaimInv`'s new `kvClaim`-of-applied tie, so `c ∈ S ⇒ c ≤ claim`) |
| `srvLeaseClaimInv` | `+ m ≠ 0 → epochLb γl m ∗ m ↪[γk.eo]□ γl`; `+` the latest claim pointer as `kvClaim` of an applied-prefix lower bound (for `LeaseClaimCurrent` without the apply thread's half) |
| `EtcdServer.leasePromote.spec` | `+ epochHalf γl ε ∗ ⌜ε < index⌝ ∗` the applied prefix ending at `index`'s entry `∗ inv promoN …`; post `epochHalf γl index ∗ index ↪[γk.eo]□ γl` |
| `EtcdServer.ApplyLeasePrimary.spec` | the apply thread's epoch tie threaded (`E`'s apply-thread resources gain `epochHalf γl ε ∗ (⌜ε = c⌝ ∨ epochEnded γl ε)`) |
| `KVNames` | fields `pr rg eo gs D minTTL` (or one `lt`, §6) |
| `kvInv`'s grant commit arm | mints the grant stamp `id ↪[γk.gs]□ τ0` (from the proposal's `realTimeLb τ0`), registers `(τ0, dom R)` in `promoInvK` (validated: every record's claim `≤ kvClaim` at the grant), and mints the grant promise (`grantPromise`, §3) |
| `apply`'s `Grant`/`Revoke`/`Recover` callers | pass the epoch half and `W`/`Wg` obligations (`W` from the applied prefix; the map is `kvLeases` of it: the owner's `leaseOwnW` list) |

`LeaseRenew.spec` and `leasehttp`'s handler: no change unless the client's `τ0` is threaded. Today they pass
`oτ0 := none`. The mint is then not exercised from the gRPC path until `keepAliveOnce.law`'s server proof
threads `τ0`. This is not a vacuous closure: the invariant, the mint and the revoke's argument are all proved,
and `none` mints nothing. But coordinator-E may want `τ0` threaded in the same round (about +300 lines,
`LeaseRenew`, `leasehttp.RenewHTTP`, `LeaseHandler`).

## 3. O1, O2, and the two mint lemmas

**O1** is `Renew`'s post (§2.1): the refresh's token `renewTok γl id ε x`, the epoch, `promiseUntil τ0 ttl ≤ x.E`,
and `□ W ids ε` with `id ∈ ids`. Through the server's `W`, that is
`∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ id ∈ (kvLeases γk P).ids⌝`, the witness of
`validUntilUnderK`.

**O2** is `promiseInvK`'s authority (§1.3), opened at the acknowledgement.

**`renewMint`** (a lemma, defs tier, `LeasePromise.lean`; no longer a law):

```lean
theorem renewMint (γk : KVNames) (γl : GName) (id ε claim : w64) (x : lease.XEntry) (τ0 τc : Rat) (t : w64) :
    uint.Z claim ≤ uint.Z ε → x.t = t → promiseUntil τ0 t ≤ x.E →
    τ0 ≤ τc + (sint.Z γk.D : Rat) / (1 + rho) →
    inv promiseN (promiseInvK γk) ∗ ε ↪[γk.eo]□ γl ∗ lease.renewTok γl id ε x ∗
      (∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ id ∈ (kvLeases γk P).ids⌝) ∗
      stampOkK γk claim τc ∗ ttlK γk id t
    ={↑promiseN}=∗ validUntilUnderK γk id ε (promiseUntil τ0 t)
```

Proof sketch:
1. Open `promiseInvK`. If `id` has no list, allocate one (`ghost_map_insert_persist`).
2. Append `(ε, X)` with `X := promiseUntil τ0 t` (`monoListAuthOwn_update_snoc`) and take the lower bound.
3. `promiseOkK`'s (F) comes from `stampOkK_mono` (`claim ≤ ε`) and
   `X = τ0 + t/(1+ρ) ≤ τc + (D + t)/(1+ρ)`. Its (S) left arm comes from `renewTok` and `X ≤ x.E`.
4. The witness is given.

In `leaseRenewAsPrimary.wp_proof`, the facts come from:
- `ε ↪[γk.eo]□ γl`: `srvLeaseClaimInv` at `claim` (`lp:256`, nonzero) gives the owner of `claim`. `Renew`'s epoch
  `ε ≥ claim` is the same lessor's, and `eo` is minted at `leasePromote(ε)` on this server, so `ε ↪ γl` too (the
  `eo` minted with the epoch, carried in `epochLb`'s companion);
- `stampOkK` and the `τ0 ≤ τc + D/(1+ρ)` bound: `waitLeaseAckWindow`'s nil arm (`lp:235`). The ack's clock read
  gives `τ_ack ≥ τ0` (`ownRealTime`) and `mono_ack − at.mono ≤ δ`. The drift law gives
  `τ_ack ≤ τc + δ/(1−ρ) ≤ τc + D/(1+ρ)` (`bootCfgOk`'s `δ = D(1−ρ)/(1+ρ)`).

**`grantPromise`** (a lemma at `kvInv`'s grant commit arm, for `grantPromise.law`'s server side):

```lean
theorem grantMint (γk : KVNames) (id : w64) (τ0 : Rat) (t : w64) (P : List EntryModel) :
    lastIsGrant P id → ttlOfGrant γk P id = t →
    inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk) ∗ monoListLbOwn γk.rlog P ∗ realTimeLb τ0 ∗
      id ↪[γk.gs]□ τ0 ∗ stampOkK γk (kvClaim γk P) τ0
    ={↑promiseN ∪ ↑promoN}=∗ validUntilUnderK γk id (kvClaim γk P) (promiseUntil τ0 t)
```

- (F) comes from `stampOkK` (registered at the commit, inside the commit's step). The registration needs the
  real time `≥ τ0` but no clock read: it registers `τ0` itself, and every record made after it reads a real time
  `≥` the current one `≥ τ0`. Records existing then are of claims committed before this entry, so `≤ kvClaim P`.
- (S) is the stamp arm.
- The witness is `P` itself (the grant is its last entry).

**The commit arm needs the registration inside an atomic step that knows the committed log.** `kvInv`'s commit
does. The registration's clause `g.1 ≤ r.1` for later records needs only `realTimeLb τ0` at record creation, which
`promoInvK` stores. Open point: the registration uses `promoInvK` without a clock read. Its clause needs "every
record created later has `τp ≥ τ0`", which holds since records are created in clock reads, after it. It does not
need the current real time.

## 4. L1 and (iii) over the new ghost

**L1 (the floor).** For a lease `id` whose first entry of epoch `ε` is `.promote`, every entry of `ε` has
`x.E ≥ τs + (D + x.t)/(1+ρ)`, where `epochStart γl ε τs ms D` holds. This is `lessorTimeInv`'s `(L1)` clause. It
is kept by each writer:
- `Promote`'s first loop: `refresh` at a reading `τa ≥ τs`, giving `E = τa + (D + t)/(1+ρ)`;
- the pile-up refreshes: §2.2's floor;
- `refreshKeepLater`: the max;
- `Grant`: a different first kind, so not constrained.

The cross-boot clause of revision 3 ("L1's clock") holds because histories do not survive a restart. `NewLessor`
allocates a fresh `γl` per boot, and the KV-level `eo` names the boot's lessor.

**(iii) (the handover).** A promise `(k, X)` of `id` with `k < ε`:
- **promoted** `id`: `promiseOkK`'s (F) gives `stampOkK γk k τ` and `X ≤ τ + (D + t)/(1+ρ)`. `ε`'s record exists
  (`id` in the map at `Promote(ε)` means a nonempty map, so the first reading created `promoRecK γk ε τs γl`), and
  `k < ε`, so `τ ≤ τs` (`stampOkK_rec`). L1 then gives `X ≤ x.E`. This needs `D` and `t` to be the same on the
  promising and the revoking member (§6, point 3).
- **granted** `id` (first entry of `ε` is `.grant`): its payload `Wg id ε` gives that `id` is not live at
  `claimPrefix P ε` and is live at `P`. The promise's witness gives `Pw` with `kvClaim Pw = k < ε` and `id` live.
  Prefixes of one log are ordered, and `kvClaim` is monotone, so `Pw ⊑ claimPrefix P ε`. `id` live at `Pw`
  needs its grant in `Pw`, and `id` is never re-granted (`kvGrantIds`), so it is live at `claimPrefix P ε`. That
  is a contradiction.

**Where each is held:**

| Fact | Held by |
|---|---|
| L1, mono, seal | `lessorTimeInv` (lessor package) |
| (iii)'s `τ ≤ τs` | `promoInvK` (server) |
| (F), (S) per promise | `promiseInvK` (server) |
| the epoch ↔ claim tie | the apply thread's resources and `srvLeaseClaimInv` |

**`promisesPastUpTo` at `revokeExpiredLease`** (the `sorry`'s replacement, after `Expired` true). Fix `c' ≤ c ≤ ε`
and `validUntilUnderK γk L c' X`. Open `promiseInvK` (the list's authority agrees with the lower bound), then
`promoInvK`:
- `c' = ε` (so `ε = c`), (S) left arm: `renewTok γl L ε x` and `sealed γl L ε xs` (same `γl` by `eo`). The
  `(seal)` and `(mono)` clauses give `x.E ≤ xs.E ≤ τn`.
- `c' = ε`, the stamp arm: the first entry of `ε` is `.grant`, whose `x.E ≥ promiseUntil τ0 t` (Grant's post,
  where the apply thread passed the stamp's `realTimeLb τ0`). If the first entry were `.promote`, `Wp L ε` would
  make `L` live at the prefix ending at `ε`, while the stamp's grant comes after it (`kvClaim` of the grant's
  prefix `= ε`): `kvGrantIds` refutes it. Then `≤ xs.E ≤ τn`.
- `c' < ε`: (iii) above.

Each case ends with `realTimeLbK γk X` from `realTimeLb τn` (`γk.clk` the clock's `timeName`, §10's tie, done in
`realTimeLbK`'s definition).

## 5. The per-writer table, re-run (fork `84bbc6b`, against the new invariant)

| Writer | Location | Kept |
|---|---|---|
| `refresh(0)` in `Grant` (primary) | `ls:310-311` | Appends a `.grant` entry of epoch `ε`, the first for a new id (`ls:302`). Payload `Wg`: the apply thread's prefix has claim `ε` (the epoch tie: primary ⇒ `ε = cl`). `promiseUntil τ0 t ≤ E` (`τ0 ≤` the reading). No seal of `(id, ε)` exists (a new id has no history). |
| `forever` in `Grant` (not primary) | `ls:313` | No entry. The caller's `epochEnded γl ε` agrees with `demotec = nil`. |
| `refreshKeepLater` in `Renew` | `ls:483` | Under the write lock after `demotec` equality (`ls:454`), so the epoch is `Renew`'s first section's: no `Promote` and no `Demote` in between (lease-fix9). The re-check `ls:470` reads the clock `< x.m`, so no seal (a seal's `machineClockLb ≥ x.m`). Max ⇒ mono. L1: max. |
| `refresh(extend)`, `Promote`'s first loop | `ls:529` | New epoch `n > ε`. The first reading creates `epochStart`/`promoRecK`. `.promote` entries `≥ τs + (D+t)/(1+ρ)`. Payload `Wp`: the apply thread's prefix ends with `n`'s entry, and the map is `kvLeases` of it (owner's list). |
| `refresh(delay+extend)`, pile-up | `ls:568` | No entry of its own: `Promote`'s one `.promote` entry per lease is its final expiry, appended before the lock is released (no reader sees the intermediate value). L1 by §2.2's floor: **needs (B1)**. `epochMono` holds unweakened. |
| `forever` in `Demote` | `ls:581` | No entry; histories stay. `epochEnded γl ε` minted at `ls:587-590`. A later `Renew` with the old `demotec` is refused (`ls:454`). A forever lease is never `Expired` (`ls:502`, `Remaining = MaxInt64`). |
| `forever` in `Recover` | `ls:641-650`, `:861-870` | Demoted lessor (`epochEnded`), new map; histories of new ids empty. An id recovered again keeps its history (same id, a ghost map entry); its entries are of earlier epochs only. |
| `Checkpoint` / `remainingTTL` | `ls:372-388` | No expiry write. `cp = nil` (`lessorExtra`), so `remainingTTL` stays 0 and `getRemainingTTL() = ttl` (`lg:76-81`): every entry's `t` is the lease's `ttl`. |
| `Revoke` | `ls:331-370` | No expiry write. `delete` at `ls:360` under the lock; the history remains (the id is never re-granted). |
| `revokeExpiredLease`'s reading | `lp:350`, `:354` | Mints `sealed (L, ε)` under `RLock`; `ε ≥ c` (`srvLeaseClaimInv`: `mine = c ≠ 0 ⇒ epochLb γl c`, epochs monotone). |
| `leasePromote` / `leaseDemote` | `lp:129-146` | `Promote` before `Store(n)`; `Store(0)` before `Demote`; both under `leasePrimaryMu`. `srvLeaseClaimInv`'s `m ≠ 0 → epochLb γl m` is kept: at `Store(n)` the epoch is `n`. |
| ack | `lp:228-236` | `leaseClaimMine = claim` re-read, `conf.claim = claim`, `δ` window: `stampOkK γk claim τc`. Tag `ε ≥ claim` (`Renew`'s epoch; `claim ≤ ε` because `claim` was stored after `Promote(claim)`). |

**No writer violates the invariant. No new Go race.**

The one gap is a modelling gap, (B1): the floats, not Go behaviour.

One wording change found against revision 2/3: "within an epoch the entries only grow" is false *during*
`Promote`'s second loop (the pile-up can lower a lease's expiry below its first-loop value, by design). It holds
from the moment `Promote` releases the lock. No reader sees the intermediate state (write lock), so `(mono)` is
kept by recording only `Promote`'s final value per lease (step 2 as coded). The revocation and the seal never see
the gap.

## 6. Open design points (decide at review)

1. **`KVNames`: six fields, or one.** Adding fields changes `KVNames`, which moves every axiom that mentions it
   (the claim-tie group, 32 of the 68 in `s5b-fp-per-axiom.txt`, plus the bootstrap ones). One field
   `lt : GName`, naming an agreement ghost of the tuple `(pr, rg, eo, gs)`, moves them once and never again.
   `D` and `minTTL` still need fields (or a config pin already in `bootCfgOk`). Proposed: one field `lt`, and `D`
   and `minTTL` read from `bootCfgOk`'s cluster config if it pins them.
   **`KVNames.clk` and `KVNames.lp` must be tied before any post names `expiryEvK`/`validUntilK`** (coordinator-E,
   review 7511145239). Today both default to name `0`, and the starts set them to a constant:
   - `clk` is not the clock extension's `timeName`, so `realTimeLbK γk X` (`InvRequest.lean`, over
     `realTimeLbG ⟨_, γk.clk⟩`) is not the clock's `realTimeLb X`;
   - `lp` names no allocated authority, so `validUntilK` is unobtainable rather than meaningful.

   The tie is a step of its own, before step 10, in the start (`NewServer`/the cluster's start):
   - `clk`: `γk.clk := ` the clock extension's real-time name (`Clock.timeName`, S2's, the name
     `realTimeLb` is over). Then `realTimeLbK γk X ⊣⊢ ∃ n, realTimeLb n ∗ ⌜X ≤ n⌝` by unfolding, the lemma
     the revoke's last step uses (§4). Every `KVNames` producer (the starts, `SrvLink`'s projection, the
     alloc's records at `NewServerAlloc.lean:609`, `:666`, `:676`, `NewServerAllocOn.lean:339`, `:348`) then
     carries `γk.clk = timeName` as a fact, beside the existing `γk.lp = γk'.lp`-style equalities.
   - `lp`: allocated with `promiseInvK` (`ghost_map_alloc` of the empty map, the authority into the
     invariant) at the cluster's start, once for the cluster, and recorded in the start's names.
   - The `pr`/`rg`/`eo`/`gs` names (or the one `lt`) are allocated in the same step, with `promoInvK`.

   Until this step, nothing may state `expiryEvK`/`validUntilK` in a post a client relies on. Today's
   occurrences are inside `kvDepInv`/`depositAU` (the deposit's update) and `reqPropOkL`'s expiry form, both
   server-internal, plus the leasetiming laws (`ClientLaws`, unused abstracts). Steps 5-10 come after the tie.
2. **The read's linearization for the registration.** `LinearizableReadNotify` serves at an applied prefix
   `⊇ committedAtLeast γr c` with a `savedPredOwn g Q` on it. Using `Q A := ∀ c ∈ S, claim c's entry ∈ A`
   requires `S`'s records' prefixes to be `committedAtLeast` the read's `c`. Each record's prefix is committed
   (applied on its member), but `committedAtLeast` is about the reader's own view: to confirm with the read
   proof's owner. Fallback: register at the read call's linearization (`ReadIndex`'s send), not at the clock
   read, with `S` the claims committed then. That needs `leaseFreshRead`'s clock read to precede it, which it
   does (`lp:214`).
3. **One `D`, one `minLeaseTTL`, one `δ` per cluster.** (iii) compares a promise made on member M (`δ_M`,
   `ttl_M`) with an expiry on member P (`D_P`, `ttl_P`). If configs may differ, `bootCfgOk` must give
   `δ_M/(1−ρ) ≤ D_P/(1+ρ)` for all pairs, and `minLeaseTTL` equal. Revision 3 assumed this ("the same
   `minLeaseTTL`").
4. **(B1)**: a, b or c (§0).
5. **`τ0` threading on the gRPC/HTTP renew path**: now, or with `keepAliveOnce.law`'s server proof (§2.3).

## 7. Drafted ledger entries (one per lease-package spec; to be added to `notes/specs-only/ledger.md` with the code)

All are dated at coding time and headed "(#90 stage B, `notes/lease-stage-b.md`)". Each has the same shape:
Spec / Defect / Change / Who loses what / Decision.

- **`lessor.Renew.spec`: the refresh's token (O1).**
  - Defect: the post says nothing of the refresh. The acknowledgement cannot mint a promise or name its
    witness.
  - Change: §2.1.
  - Who loses: nobody. The post is stronger. The pre's `realTimeLbO none` is `True`.
- **`lessor.Promote.spec`: the epoch, the first reading's update, the payload.**
  - Defect: no epoch, no floor, no record. The handover bound (iii) and L1 are unprovable.
  - Change: §2.1, and the `wp_gapLess` sort (§2.2).
  - Who loses: the caller supplies the epoch half, `n > ε` and `W`/`Wp` of its prefix (`leasePromote`, the
    apply thread).
- **`lessor.Demote.spec`: `epochEnded`.**
  - Defect: the apply thread cannot learn that its epoch's primacy ended (Grant's "primary ⇒ epoch = latest
    claim").
  - Change: §2.1. Stronger with a half, the same without.
- **`lessor.Grant.spec`, `lessor.Revoke.spec`, `lessor.Recover.spec`: the epoch half and the primacy
  obligations.**
  - Defect: the lessor's primacy tie `□ W L ε` must survive map changes.
  - Change: §2.1. The caller (the apply thread) gives `W` of the new map or `epochEnded`.
- **`lessor.Expired.spec`: the seal.**
  - Defect: an `Expired` reading gives no fact about promises minted later.
  - Change: §2.1.
- **`Lease.expired.spec`, `Lease.Remaining.spec`: the reading's `machineClockLb`.**
  - Defect: the seal and the sort's `Less` premise need the monotonic reading.
  - Change: §2.1, §2.2.
- **`NewLessor.spec`: the time names and the saved predicates.** Change: §2.1.
- **(B1), whichever option:**
  - (b): an axiom entry, `Promote`'s `delay` within 1 ns, with its Go evidence;
  - (c): a fork entry, `Promote`'s `rateDelay` in integer arithmetic, with the table's pile-up row re-run.

The entries above the lease package (§2.3) are drafted when coordinator-E has ruled on them.

## 8. Fingerprint impact and size

**Definitions that would reach axioms** (for the lessor-pool reviewer's brief, as in the `Expired` round), from
`s5b-fp-per-axiom.txt`'s reach column:
- `lessorMu`, `lessorRdInv`, `LessorRdNames` (the new `lrnTime`), `lessorTimeInv`, `XEntry`, `lessorOk` (the
  `Promote`/`Demote` triples), `NewLessor`'s pins. They reach the **21 axioms that reach
  `lease.lessorPoolBody`**:
  - `EtcdServer.leaseTimeToLive`, `rangeStream`;
  - `etcd_dist.NewPeerHandler_dist`, `Serve_dist`, `RequestProgress_dist`, `Watch_dist`;
  - the 14 `etcd_dist.authd.*_dist`;
  - `etcd_noRefusal` if it reaches `lessorOk`.

  They move through `lessorInv` → `lessorMu`/`lessorRdInv` (the same path as the `Expired` round's
  `leaseExpPool`) and through `lessorOk`'s `Promote` triple.
- `validUntilK`/`validUntilUnderK`, `promiseInvK`, `promoInvK`, `stampOkK`, `promiseOkK`, `ttlK`, `revokeEvOwn`,
  `reqPropOkL`. These reach the **24 axioms that reach `kvDepInv`** (the 21 above, plus
  `monitorClusterVersions`, `monitorStorageVersion`, `etcd_noRefusal`). They move through
  `kvDepInv`/`depositAU` → `expiryEvK` → `validUntilK`, and `reqPropOkL`'s expiry form.
- `KVNames` (§6, point 1): every axiom that mentions it, i.e. the claim-tie group (32), including
  `bootstrap.wp_proof{One,Restart,Unserved,_dist}`, `auth.NewAuthStore`, `proto.MarshalIRR`,
  `txn.WarnOf{Expensive,Failed}Request`. With the one-field option they move once, now.
- `srvLeaseClaimInv`, `srvLeaseConfInv`/`confPtrOk`: through `srvLeaseFacts` → the AEnv, so the claim-tie group
  again.

New axioms: none, unless (B1-b) is chosen (one, `lessor.Promote.delay_interim` or a name the reviewer picks). The
44 `pbXT_reg`-like axioms (no reach) do not move.

**Size estimate** (new or changed lines, by part):

| Part | Lines |
|---|---|
| Lessor ghost defs and lemmas (`LessorTime.lean`: `XEntry`, `lessorTimeInv`, seal/mono/L1 lemmas, pins) | 450 |
| `NewLessor` alloc, `lessorMu`/`lessorRdInv` threading through existing lessor proofs (frames) | 300 |
| `Renew` (token, seal check at the re-check) | 250 |
| `Promote` (epoch, hook, first-loop entries, `wp_gapLess` with `sorter_byExpiryGap`, the floor in both cases, drift to real time) | 650 |
| `Grant`, `Revoke`, `Recover`, `Demote`, `Expired` (seal), `Lease.expired`/`Remaining` posts | 450 |
| Server ghost defs (`promoInvK`, `promiseInvK`, `stampOkK`, the mint lemmas, `promisesPastUpTo` construction, `expiryEvK_of_commit`) | 600 |
| `leaseFreshRead`, `confirmLeaseClaim` (registration, validation), `waitLeaseAckWindow` (stamp, drift) | 400 |
| `leaseRenewAsPrimary` (mint), `revokeExpiredLease` (the `sorry`) | 300 |
| `leasePromote`, `ApplyLeasePrimary`, `loadLeaseClaim`, `applySnapshot`, `updateLeadership` (the epoch tie) | 350 |
| `kvInv` grant commit arm (stamp, registration, grant promise), `ttlK` | 300 |
| `NewServer`/starts (allocating the invariants and names), `KVNames` churn, the Link | 300 |
| (B1): (c) about 50 (fork and re-translation); (b) about 100; (a) a Perennial project | 50-100 |
| **Total** | **about 4,400 (±1,000)** |

**This is more than twice the ~2k threshold.** Of the total, the lease package itself is about 2,100. The server
side (registration, records, the apply-thread tie, the grant arm) is about 2,300.

## 9. Order of work (steps that build)

1. **(B1) decision applied:** the fork change and re-translation (c), or the axiom (b).
2. **`LessorTime.lean`:** the defs and pure lemmas (mono, seal, L1 algebra, the drift-to-real-time inequality),
   with no users. Builds alone.
3. **The lessor's invariants gain the time ghost:** `lessorMu`, `lessorRdInv`, `NewLessor` alloc; existing
   proofs reframe. Specs not yet changed. Build the lease package, then the axiom review of the moved
   fingerprints.
4. **The lessor specs, one at a time, each with its ledger entry:**
   - `Expired` + `Lease.expired` (seal);
   - `Renew` (token);
   - `Demote`;
   - `Grant`/`Revoke`/`Recover`;
   - `Promote` (epoch and first loop);
   - `Promote` (`wp_gapLess` and the floor).

   Their callers get the new arguments with `none`/trivial instances, and build after each.
5. **Server defs:** `promoInvK`, `promiseInvK`, `stampOkK`, `renewMint`, `grantMint`, `promisesPastUpTo`'s
   construction lemma, `expiryEvK_of_commit`. Pure and defs tier.
6. **`KVNames` fields and `NewServer`/starts allocation**, including the tie of `clk` to the clock's
   `timeName` and the allocation of `lp` with `promiseInvK` (§6, point 1).
7. **The epoch tie on the apply thread:** `leasePromote`, `ApplyLeasePrimary`, `loadLeaseClaim`,
   `applySnapshot`.
8. **The read path:** `leaseFreshRead`, `confirmLeaseClaim`, `waitLeaseAckWindow`.
9. **The mint:** `leaseRenewAsPrimary`. The grant arm in `kvInv`.
10. **The revoke:** `revokeEvOwn`'s `some` arm to `promisesPastUpTo`, the commit arm with `expiryEvK_of_commit`,
    and `revokeExpiredLease`'s `sorry` closed.
11. **Gates, `tcb-report --check`** (no `--update` before the axiom review), STATUS.

Steps 2-4 (the lease package, about 2,100 lines) can land on their own with no `sorry` added: the specs get
stronger and the callers ignore the new posts. They give the lessor-pool reviewer one round. Steps 5-10 are the
server side.
