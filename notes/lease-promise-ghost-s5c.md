# S5c of the promise ghost: the claim's evidence through the apply package (#90, lease-timing; pg18)

Branch `lease-promise-ghost/2026-12-10` @ `8e48c29d64`. Design only: no Lean edited, nothing built. It answers the
three blockers of pg17 (`notes/lease-stage-b.md`, "pg17") against `notes/lease-promise-ghost-s6.md` (§1.3, §3.1,
§3.2, §3.4) and pg7. Short version:

- **Blocker 1 (the carrier).** It is an abstract `AEnv` field `LPEv member c T`, default `True`. It travels in a new
  conjunct `apply.lpEv` of `dispatch`'s pre and is required by `lpOk`'s `ApplyLeasePrimary`. Its server instance
  cannot name `kvInv`: `KVAuthModel` imports `InvApplier`, where `srvLpFix` lives (checked, §1.5). So it carries
  what `kvInv` yields at the producer: the claim's **spend capability** (`claimSpend`, from `kvInv_spend`), the
  prefix `Pc` with `lastIsClaim`, `Nodup` of its grant ids, and the live set's inclusion.
- **Blocker 2 (the inclusion).** There is a source, and it gives equality, not only inclusion. The apply thread's
  rest buckets hold half of `γlt` at `(appliedTableM γr A).ids = (kvLeases γk A).ids` (with `pre = []`). The live
  list lent to `Promote` comes out of `leasesLive`, which holds the other half. `ltHalf_agree` makes them equal.
  The inclusion does not come from `txn.leasesKnown`.
- **Blocker 3 (the claim).** The tie exists. The apply thread's claim half is at `kvClaim γr.kv A`
  (`srvRestM`'s `srvClaimM`), and `applyEntryNormal` calls `Apply` at exactly that `cl`. One new pure lemma is
  needed to move the claim facts from the committed view `A ++ [m]` to a prefix of the requested log (`srvEqv`).

## 1. The carrier

### 1.1 Where it is required, and the anchors

- `lpOk`'s `ApplyLeasePrimary` triple (`apply/InvUber.lean:533`) takes it. Its only consumer is `dispatch`'s
  `LeasePrimary` arm (`apply/uberApplier__dispatch.lean:1038-1084`). That arm has:
  - the request's member: `hs : rq.leasePrimary = some x` (:1042), with `leasePrimaryIs` reading `MemberId`;
  - the apply thread's claim `cl`;
  - the live set `T` of its pre's `ltHalf E T`.
- The producer is `applyEntryNormal`'s lease-primary arm (`EtcdServer__applyEntryNormal.lean:2109-2200`). It
  calls `Apply_specRec_win … (kvClaim γr.kv A)` at :2167. It has:
  - **a lower bound of the raft log through the entry being applied.** The v3 branch of
    `EtcdServer.applyEntryNormal.specOn` takes `srvRLogLb γr.raft (A ++ [m])` (`ModeSpecs.lean:86`). The proof
    destructures it as `#HAm` (:1177) and uses it in this arm at :2157 (`kv_entry_grantFresh_on … HAm`).
  - `kvInv γr.raft γr.kv` (`HkI'`) and `srvRaftLogInv` (`HrI'`), from `srvKVInvs` (:1625);
  - `γr.kv.lm = E.lm` and `γr.raft.pre = []` (`Hrows'`, :1625-1626);
  - the no-wrap fact `hnwA` (:1641);
  - the model step `kvEntryOn_primary` (:2141).
- `srvRLogLb` is a bound on the *committed* log view (`isCommittedLogLb`, `SrvRaftLog.lean:398`). `kvInv`'s log is
  the *requested* log `γ.raft.log` (`srvRLog`, :388; `γk.rlog = γ.raft.log`, `KVAuthModel.lean:868`). The bridge
  is `srvReqLogLb_of_rlogLb` (`SrvRaftLog.lean:1528`). It gives `∃ L₀, monoListLbOwn γ.raft.log L₀ ∗ ⌜srvEqv γ
  (A ++ [m]) L₀⌝`: the same requested entries, with fillers possibly in other places (`srvEqv`, :293). That is
  why §4's lemma L1 chooses `Pc` as a prefix of `L₀`.

### 1.2 The `AEnv` field (`apply/Chain.lean`, after `LE`, :897)

```lean
  /-- (S5c of the promise ghost, #90, ledger 2026-12-10 pg18) the evidence a lease-primary claim carries to the
  promotion: for the claim `c` the entry makes (`cl + 1`), naming `member`, applied while the lessor's live set is
  `T` (the rest buckets' half of `γlt`, `ltHalf`), what `ApplyLeasePrimary` promotes with (the server's `srvLPEv`:
  the claim's spend, the committed prefix through it, the live set within its lease table); `True` by default -/
  LPEv : w64 → w64 → List w64 → IProp GF := fun _ _ _ => iprop(True)
```

- The arguments are (member, claim, live set).
- The claim argument is the *new* claim `cl + 1`, so that `ApplyLeasePrimary` and `leasePromote(index)` pass it on
  unchanged (`index = c + 1`). pg17 suggested `LPEv member cl`.
- `AEnv.onBe` (`InvApplyAll.lean:266`, `{ E with … }`), `lpOk_win`, `claimHalf_win` and `lrOwn_win` keep the
  field, by `rfl`.

### 1.3 The request's piece (`apply/Chain.lean`, beside `lpWT`, :2435), new

```lean
/-- (S5c of the promise ghost, ledger 2026-12-10 pg18) **A lease-primary request's promotion evidence**: for a
request dispatched as a lease-primary claim with `v3`, the environment's evidence `E.LPEv` for the claim `cl + 1` of
its member at the live set `T`; nothing otherwise (as `lpWT`). Consumed: `dispatch` hands it to `lpOk`'s
`ApplyLeasePrimary`. -/
def lpEv (E : AEnv GF) (rq : IRRModel) (cl : w64) (T : List w64) (v3 : Bool) : IProp GF :=
  if dispatchKind rq = .leasePrimary ∧ v3 = true then
    iprop(∀ member : w64, ⌜rq.leasePrimary = some member⌝ -∗ E.LPEv member (cl + W64 1) T)
  else iprop(True)

theorem lpEv_nonPrimary (E : AEnv GF) (rq : IRRModel) (cl : w64) (T : List w64) (v3 : Bool)
    (h : dispatchKind rq ≠ .leasePrimary) : lpEv (GF := GF) E rq cl T v3 = iprop(True)
theorem lpEv_v2 (E : AEnv GF) (rq : IRRModel) (cl : w64) (T : List w64) :
    lpEv (GF := GF) E rq cl T false = iprop(True)
```

- Why not inside `lpWT`'s body: `lpWT E rq cl v3` has no `T`. Giving it one changes the same three texts' arity, so
  a separate conjunct is no worse and keeps `lpWT_of_adminWTs` untouched.
- The `∀ member, ⌜…⌝ -∗` form spares the producer a lemma that `dispatchKind = .leasePrimary` gives
  `rq.leasePrimary.isSome`.

### 1.4 The texts that change in the apply package

**`apply.lpOk`** (`apply/InvUber.lean:533`). Its `ApplyLeasePrimary` triple:

```lean
-- before
    □ (∀ (member cl : w64) (B : mvcc.KBReal) (Pre Q Post : IProp GF) (q : Qp) (L : List w64),
      {{ ⌜uint.Z cl + 1 < 2 ^ 64⌝ ∗ claimHalf E cl ∗ lrOwn E ∗ E.BkTie B ∗ mvcc.api.hookIs B E.f ∗ bkWT B ∗ bkWT B ∗ bkRT B ∗
          srvApi.csContractA (E.Pk B) E.f Pre Q Post ∗ lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L }}
        (App (Val #(methods li.ty go!"ApplyLeasePrimary" li.v)) (Val #member))
      {{ RET #(); Post ∗ claimHalf E (cl + W64 1) ∗ lrOwn E ∗ E.BkTie B ∗ bkRT B ∗
          lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L }})
-- after
    □ (∀ (member cl : w64) (B : mvcc.KBReal) (Pre Q Post : IProp GF) (q : Qp) (L T : List w64),
      {{ ⌜uint.Z cl + 1 < 2 ^ 64⌝ ∗ claimHalf E cl ∗ lrOwn E ∗ E.BkTie B ∗ mvcc.api.hookIs B E.f ∗ bkWT B ∗ bkWT B ∗ bkRT B ∗
          srvApi.csContractA (E.Pk B) E.f Pre Q Post ∗ lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L ∗
          -- (S5c, pg18) the claim's evidence at the image's live set `T`, which is the lent share's in a cluster
          -- that grants leases
          E.LPEv member (cl + W64 1) T ∗ ⌜E.lg = true → L = T⌝ }}
        (App (Val #(methods li.ty go!"ApplyLeasePrimary" li.v)) (Val #member))
      {{ RET #(); (unchanged) }})
```

- `⌜E.lg = true → L = T⌝` is what `dispatch` can prove, from `ltHalf_agree` (`Chain.lean:1180`).
- With `E.lg = false` neither half ties anything. The server's evidence is `True` there (§2.2), so it needs nothing
  more.

**`apply.uberApplier.dispatch.spec`** (`Spec/.../apply/uberApplier__dispatch.lean:56-73`). Its pre:

```lean
-- before
      apply.cmpOwn E crev ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 }}
-- after
      apply.cmpOwn E crev ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 }}
```

- `T` is already bound: it is the pre's `ltHalf E T`. The post is unchanged: the evidence is consumed.
- The docstring gains one sentence (S5c).

**`apply.uberApplier.Apply.spec`** (`Spec/.../apply/uberApplier__Apply.lean:49-64`): the same addition after
`apply.lpWT E rq cl v3`. `T` is bound there too.

**`apply.Apply.specRec`** (`Proof/.../apply/ApplyRec.lean:76-93`, defs tier, the triple `applyEntryNormal` uses):
the same addition. Its proof's frame (:174-177) adds `apply.lpEv E rq cl T v3`.

**`AEnv` defaults**: §1.2's field. No other default changes.

Not changed: `apply.Apply.spec` (`Spec/.../apply/Apply.lean:43`) names neither `lpWT` nor `claimHalf`, and
`apply.NewUberApplier.spec` names `lpOk` only as a whole.

### 1.5 Why the server's instance cannot name `kvInv`

- `KVAuthModel`'s import closure reaches `InvApplier`, `InvRest` and `apply.InvUber`. I checked this with
  `tmp/pg18-imp.py` over the `import` lines.
- `srvLpFix`, which pins `E.LR`/`E.LE` to the server's, is in `InvApplier`, and so is `srvLpCtx`. That is the
  premise of `EtcdServer.NewUberApplier.spec`'s post wand, and the only thing `srv_lpOk` sees.
- So pg17's form (`kvInv γ γk ∗ ∃ Pc, …`) is the same layering problem one level up.
- `LeaseTimeGhost`/`LeaseTimeInv` do *not* reach `InvApplier`, so `InvApplier` may import them. 5d needs that
  import anyway, for `srvW`.
- The fix: the producer, which holds `kvInv`, turns it into what the consumer needs. That is the spend as a
  persistent capability, and the pure `Nodup`.

## 2. The server's instance

### 2.1 The spend capability (`LeaseTimeInv.lean`, beside `spRow`), new

```lean
/-- (S5c of the promise ghost, ledger 2026-12-10 pg18) **The spend of the claim `c` of member `mid`**: `mid`'s
spender row below `c` becomes the row at `c` and `c`'s promote record, owned by any lessor name `γl` (what
`kvInv_spend` gives at a committed prefix holding the claim). Persistent. -/
def claimSpend (γk : KVNames) (mid : w64) (c : Nat) : IProp GF :=
  iprop(□ ∀ (γa γl : GName) (f : Nat), ⌜f < c⌝ -∗ spRow γk mid γa f ={⊤}=∗
    spRow γk mid γa c ∗ c ↪[γk.lt.eo]□ (some γl : Option GName))
```

The mask is `⊤`: `leasePromote` spends between two Go steps, not inside an atomic one.

### 2.2 The evidence (`LeaseTimeGhost.lean`, beside `srvWp`), new

```lean
/-- (S5c of the promise ghost, ledger 2026-12-10 pg18) **The server's evidence for the lease-primary claim `c` of
member `mid`, applied at the lessor's live set `T`** (`E.LPEv`, `srvLpFix`): in a revocable deployment, the cluster
grants leases (`lg`), the claim's spend (`claimSpend`), and a committed prefix `Pc` (a lower bound of the requested
log) that ends with the claim's entry, whose grant ids are distinct and at whose lease table every id of `T` is
live: what `srvWp` of each live id needs beside the `eo` record the spend makes. `True` otherwise. Persistent. -/
def srvLPEv (γk : KVNames) (lg : Bool) (mid c : w64) (T : List w64) : IProp GF :=
  if γk.lm = .revocable then
    iprop(⌜lg = true⌝ ∗ claimSpend γk mid (uint.nat c) ∗ ∃ Pc : List EntryModel, monoListLbOwn γk.rlog Pc ∗
      ⌜lastIsClaim γk Pc (uint.nat c) ∧ (logRevGrantIds γk.lm Pc).Nodup ∧ ∀ id ∈ T, id ∈ (kvLeases γk Pc).ids⌝)
  else iprop(True)

/-- The evidence moves to the lent share's list (`srv_lpOk`). -/
theorem srvLPEv_to (γk : KVNames) (lg : Bool) (mid c : w64) (T L : List w64) :
    srvLPEv (GF := GF) γk lg mid c T ∗ ⌜lg = true → L = T⌝ ⊢ srvLPEv γk lg mid c L
```

- Mapped against `srvWp γk γl id ε` (`LeaseTimeGhost.lean:461`), each conjunct has a source:
  - the `eo` record: `claimSpend`;
  - `Pc`'s lower bound and `lastIsClaim`: carried;
  - `id ∈ (kvLeases γk Pc).ids`: the inclusion, with `id ∈ L` from `Promote`'s `[∗list]`;
  - `Nodup`: carried.
- `(c, mid, j) ∈ claimsOf γk Pc` is used only at the producer, to build `claimSpend`. It is not carried.
- **`ε = uint.nat c` in `srvWp` is the promotion's epoch** (r47: `leasePromote` raises the epoch to the claim).

### 2.3 `srvLpFix` (`InvApplier.lean:899`; defs, body change)

```lean
-- before
def srvLpFix (s : Loc) (γk : KVNames) (E : apply.AEnv GF) : Prop :=
  (E.LR, E.LE) = (srvLR s γk E.γcl E.γbe E.γlv E.lg, srvLessorEpoch s γk (mvcc.api.mvccLeases E.γ))
-- after
def srvLpFix (s : Loc) (γk : KVNames) (E : apply.AEnv GF) : Prop :=
  (E.LR, E.LE, E.LPEv) =
    (srvLR s γk E.γcl E.γbe E.γlv E.lg, srvLessorEpoch s γk (mvcc.api.mvccLeases E.γ), srvLPEv γk E.lg)
theorem srvLpFix.lpev {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.LPEv = srvLPEv γk E.lg
```

- `srvLpFix.lr`/`.le` become `.1`/`.2.1`.
- The literal environments set `LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none))` beside `LE := …`. That is
  21 sites in `NewServer.lean` and 19 in `NewServerR.lean`, done mechanically. They still prove `srvLpFix` by `rfl`.
- `snapE`/`onBe` copy the field. `SnapApplyOpts.lean:95` and `LrLend.lean:36` keep their `hfix`.
- `InvApplier` gains `public import …LeaseTimeGhost`.

### 2.4 Who supplies it: `applyEntryNormal`'s lease-primary arm (proof only)

Before `wp_apply Apply_specRec_win` (:2167), in a revocable deployment (`γr.kv.lm = .revocable`, so `E.lg = true`
by `hlmE`), and with `mid` from `hdec` and `rq.leasePrimary = some mid`:

1. L1 (§4) on `HkI' HrI' HAm` gives `Pc`, a lower bound of `γk.rlog`, with:
   - `lastIsClaim γk Pc (uint.nat (kvClaim γk A + 1))`;
   - `∃ j, (…, mid, j) ∈ claimsOf γk Pc`;
   - `kvLeases γk Pc = kvLeases γk (A ++ [m])`.
2. `kvInv_grantIds_nodup` (`KVAuthModel.lean:1352`) gives `Nodup` at `Pc`.
3. L2 (§4: `kvInv_spend` boxed, `KVAuthModel.lean:1326`) gives `claimSpend γk mid (uint.nat (kvClaim γk A + 1))`.
4. The inclusion: `T = srvIds E (appliedTableM γr A).ids` (`srvRestMB_open`, `KVModelM.lean:164`; `T` is `HLt`'s
   list). That is `(kvLeases γk A).ids` (`appliedTableM_true`, `hpreE`), which is `(kvLeases γk (A ++ [m])).ids`
   (L3: a lease-primary entry leaves the table, `kvEntryOn_primary`), which is `(kvLeases γk Pc).ids`. It is an
   equality.
5. Fold `srvLPEv`, then `apply.lpEv` (rewrite `E.LPEv` with `srvLpFix.lpev`).

In every other arm, `lpEv_nonPrimary`/`lpEv_v2` give `True`. That covers the replay (:1083, `v3 = false`) and the
grant (:1854), compaction (:2300) and cluster-request (:2559) arms. Off the revocable mode the instance is `True`.

### 2.5 `srv_lpOk` (`EtcdServer__NewUberApplier.lean:35`, proof only)

The `ApplyLeasePrimary` branch intros `E.LPEv member (cl' + 1) T` and `⌜E.lg = true → L = T⌝`. It rewrites with
`hfix.lpev` and applies `srvLPEv_to`. Then it passes `srvLPEv γk E.lg member (cl' + W64 1) L` to `hALP`.

## 3. The server's Spec texts (before / after)

### 3.1 `EtcdServer.ApplyLeasePrimary.spec` (`Spec/.../EtcdServer__ApplyLeasePrimary.lean`)

```lean
-- before (pre, last line)
      srvApi.csContractA (E.Pk d) E.f Pre Q Post ∗ lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L }}
-- after
      srvApi.csContractA (E.Pk d) E.f Pre Q Post ∗ lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L ∗
      -- (S5c, pg18) the claim's evidence (`E.LPEv`, the server's): its spend, its prefix, the live list in its table
      srvLPEv γk E.lg member (c + W64 1) L }}
```

- The post is unchanged in text. Its `srvLessorEpoch … (c + W64 1)` takes §3.3's new body.
- The own-claim branch builds the primary arm from the evidence's `Pc`, and the spender row from `leasePromote`'s
  post. The foreign-claim branch (`leaseDemote`) gives `epochEnded`, and the row unchanged (`f ≤ c ≤ c + 1`).

### 3.2 `EtcdServer.leasePromote.spec` (`Spec/.../EtcdServer__leasePromote.lean`): §3.2 of S6, through the carrier

```lean
-- before
  ∀ (s : Loc) (γk : KVNames) (γcl : GName) (lg on : Bool) (l : GoInterface) (index : w64) (γl : GName) (ε : Nat)
    (q : Qp) (L : List w64),
  {{ isPkgInit … ∗ srvLeaseClaimInv s γcl ∗ srvLeaseConfInv s ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l ∗
      threadTok ∗ lessorEpoch γk l γl ε ∗ ⌜ε < uint.nat index⌝ ∗ lease.lessorRdPool γl ∗
      lease.leaseLiveList γl q L }}
    s.leasePromote(index)
  {{ RET #(); threadTok ∗ lessorEpoch γk l γl (uint.nat index) ∗ lease.leaseLiveList γl q L }}
-- after
  ∀ (s : Loc) (γk : KVNames) (γcl : GName) (lg on : Bool) (l : GoInterface) (index : w64) (γl : GName) (ε : Nat)
    (q : Qp) (L : List w64) (mid : w64) (γa : GName) (f : Nat),
  {{ isPkgInit … ∗ srvLeaseClaimInv s γcl ∗ srvLeaseConfInv s ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l ∗
      threadTok ∗ lessorEpoch γk l γl ε ∗ ⌜ε < uint.nat index⌝ ∗ lease.lessorRdPool γl ∗
      lease.leaseLiveList γl q L ∗
      -- (S5c, pg18) the claim's evidence, and in a revocable deployment the member's spender row below the claim
      srvLPEv γk lg mid index L ∗
      (⌜γk.lm = .revocable⌝ -∗ srvMemberIDAddr s ↦□ mid ∗ spRow γk mid γa f ∗ ⌜f < uint.nat index⌝) }}
    s.leasePromote(index)
  {{ RET #(); threadTok ∗ lessorEpoch γk l γl (uint.nat index) ∗ lease.leaseLiveList γl q L ∗
      (⌜γk.lm = .revocable⌝ -∗ spRow γk mid γa (uint.nat index) ∗
        uint.nat index ↪[γk.lt.eo]□ (some γl : Option GName)) }}
```

- The proof: if the deployment is revocable, spend first (`claimSpend` at `f < uint.nat index`). Then `Promote`
  with `[∗list] id ∈ L, □ srvWp γk γl id (uint.nat index)`, each from §2.2's map.
- Otherwise the pins are trivial (5d's `srvWPins` `if`).
- Unlike S6 §3.2, it does not take `kvInv γ γk`, `γ`, or `Pc`/`claimsOf` as binders.

### 3.3 `srvLessorEpoch` (`InvApplier.lean:892`; defs, body change): S6 §3.1, guarded

The primary arm `∃ Pc, … lastIsClaim` can come only from the evidence, and the evidence is `True` off the revocable
mode. So the arm moves under the same guard as the spender row:

```lean
def srvLessorEpoch (s : Loc) (γk : KVNames) (γl : GName) (c : w64) : IProp GF :=
  iprop(∃ (l : GoInterface) (ε : Nat), srvLessorAddr s ↦□ l ∗ lessorEpoch γk l γl ε ∗ lease.lessorRdPool γl ∗
    ⌜ε ≤ uint.nat c⌝ ∗
    (⌜γk.lm = .revocable⌝ -∗
      -- (S5) the epoch is ended, or primary at the claim `c` with the prefix through its entry
      (lease.epochEnded γl ε ∨ ⌜ε = uint.nat c⌝ ∗ ∃ Pc, monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc ε⌝) ∗
      -- (S6) the apply thread's spender row, its floor at most the claim
      ∃ (mid : w64) (γa : GName) (f : Nat), srvMemberIDAddr s ↦□ mid ∗ spRow γk mid γa f ∗ ⌜f ≤ uint.nat c⌝))
```

- 5e's `srvLeLend` reads the S5 arm only where the pins are real, that is in the revocable branch.
- `srvLessorEpoch_intro` gives the wand from `NewLessor`'s `epochEnded γl 0` and the registration's row (pg14's
  `Hspw`, `NewServer.lean:477`). In `NewServerR` it is vacuous.

### 3.4 Other proved specs in apply that take `lpOk`

- `apply.NewUberApplier.spec` (`Spec/.../apply/NewUberApplier.lean:45`): `lpOk E opts.LeasePrimary' -∗` in the
  post's wand. The text is unchanged and the meaning moves with `lpOk`. Its proof stores `lpOk` in `uberIs`, so it
  is untouched.
- `apply.uberIs` (`InvUber.lean`): unchanged text.
- `EtcdServer.NewUberApplier.spec`: the text is unchanged. Its `srvLpCtx` premise is stronger through `srvLpFix`,
  and every caller proves it by `rfl`.

## 4. New lemmas (defs tier)

| | Statement (sketch) | Where | Lines |
|---|---|---|---|
| L1 | `kv_claimPfx_on γ γk A m rq mid`: `kvInv γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ (A ++ [m]) ={⊤}=∗ ∃ Pc, monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc (uint.nat (kvClaim γk A + 1)) ∧ (∃ j, (…, mid, j) ∈ claimsOf γk Pc) ∧ kvLeases γk Pc = kvLeases γk (A ++ [m])⌝`, given `irrDecode m.data = some rq`, `rq.leasePrimary = some mid`, `dispatchKind rq = .leasePrimary`, `m.typ = 0`, `c0 < m.index`, `uint.Z (kvClaim γk A) + 1 < 2^64` | beside `kvInv_spend` (`KVAuthModel.lean`) | 40 (Iris) + 150-250 (pure) |
| L1p | the pure core: `srvEqv γ (A ++ [m]) L₀` → `Pc :=` the shortest prefix of `L₀` at claim `kvClaim γk A + 1`, so `Pc` ends with the moving entry, whose `toLE` is `m`'s (the last op), and `srvEqv γ Pc (A ++ [m])`. Needs `kvClaim_eqv` (new: `claimStep` is the identity on fillers and `EntryConfChangeV2`, as `opsOf_claimMaskFrom`, `KVLemmas.lean`) and `kvFold_eqv` (`KVLemmas.lean:429`) for the table | `KVLemmas.lean` / `LeaseTimeInv.lean` | in L1 |
| L2 | `kvInv_claimSpend`: `kvInv γ γk -∗ monoListLbOwn γk.rlog Pc -∗ ⌜(c, mid, j) ∈ claimsOf γk Pc⌝ -∗ claimSpend γk mid c`, at `γk.lm = .revocable` (`kvInv_spend` under `□`) | `KVAuthModel.lean` | 15 |
| L3 | a lease-primary entry keeps the table: `kvTable c0 ch lt m = lt` under `kvEntryOn_primary`'s premises (or `kvLeases_snoc_nonwrite`, `KVLemmas.lean:189`, if it covers it) | `KVLemmas.lean` | 10-30 |
| L4 | `leasesLive_liveList_lt`: `leasesLive E s ∗ ltHalf E T ⊢ ∃ L, ⌜E.lg = true → L = T⌝ ∗ leaseLiveList (mvccLeases E.γ) ½ L ∗ (leaseLiveList … ½ L -∗ leasesLive E s) ∗ ltHalf E T` | `apply/Chain.lean`, beside `leasesLive_liveList` (:1283) | 25 |
| L5 | `srvLPEv_to`, `srvLpFix.lpev`, `lpEv_nonPrimary`, `lpEv_v2`, `claimSpend_persistent`, `srvLPEv_persistent` | as in §1-2 | 40 |

L1 is the only real proof work. The rest are frames or rewrites.

## 5. The inclusion's source (blocker 2), in full

- The rest buckets hold one half of `γlt`:
  - `srvRestAt E T r` (`InvRest.lean:967`) holds `apply.ltHalf E T.ids` at `T = appliedTableM γr A`;
  - for the apply thread, `srvRestM` (`KVModelM.lean:210`) opens to `ltHalf E (srvIds E (appliedTableM γr A).ids)`
    (`srvRestMB_open`, :164);
  - `appliedTableM γr A = kvLeases γr.kv (γr.raft.pre ++ A)` (`KVModelM.lean:47`), with `pre = []` (`srvKVInvs`'s
    rows, `applyEntryNormal.lean:1626`).
- The lessor owner's resource holds the other half: `leasesLive` (`Chain.lean:1276`) at its live list `L`. The
  owner's `leaseLiveList` that `Promote` borrows comes out of `leasesLive` (`leasesLive_liveList`, :1283).
- Both are in `dispatch`'s pre: `ltHalf E T`, and `kvOwnPre`'s `leasesLive`. So `ltHalf_agree` (:1180) gives
  `L = T` at `E.lg`. This is an equality, which S6-d's inclusion only needs one direction of.
- `txn.leasesKnown L s` is the converse (keys' leases within `L`), as pg17 found. It is not used.
- Building `Wp` from each id's grant entry is not needed. What it would establish is `id ∈ kvLeases γk Pc` per id,
  which the `γlt` tie gives for the whole list at once.
- `leLend`'s grant arm (`GrantEv`) is for `Wg` (granted after the epoch began), not `Wp`, so it does not apply.

## 6. The claim's equality (blocker 3)

- `srvRestM E γr A := srvRestMB E γr A ∗ apply.claimHalf E (srvClaimM γr A)` (`KVModelM.lean:210`), with
  `srvClaimM γr A := kvClaim γr.kv A` (`InvRest.lean:976`). This is the "claim tie" of the swap.
- `applyEntryNormal` opens it to `claimHalf E (kvClaim γr.kv A)` (:1183-1186) and calls `Apply` at `cl :=
  kvClaim γr.kv A` (:2167).
- The post rebuilds `srvRestM E γr (A ++ [m])`, at `kvClaim γr.kv (A ++ [m]) = cl + 1` (`claimNext_primary`).
- So `lastIsClaim γk _ (uint.nat (cl + 1))` holds on the committed view `A ++ [m]`:
  - `kvClaim_snoc`;
  - `claimStep` moves at `m` (`KVAuthModelDefs.lean:520`: typ 0, data, `c0 < index`, `dispatchKind
    .leasePrimary`);
  - no wrap by `hnwA` (:1641);
  - `kvClaim_snoc_moved`, `LeaseTimeInv.lean:238`.
- What is missing is only the move to the requested log's prefix, which is L1.

## 7. Polarity and axioms (fpwalk on `tmp/pg11/tcb.json`, the fixed `tmp/fpwalk.py`)

| Changed text | Kind | Axioms whose deep fingerprint reaches it | Polarity in them |
|---|---|---|---|
| `apply.AEnv` (new defaulted field) | structure | 24: `etcd_noRefusal`, `EtcdServer.{leaseTimeToLive, monitorClusterVersions, monitorStorageVersion, rangeStream}.wp_proof`, `etcd_dist.{NewPeerHandler, RequestProgress, Serve, Watch}_dist.wp_proof`, 14 `etcd_dist.authd.*_dist.wp_proof` | fingerprint only. No meaning moves except through `E.LPEv`'s readers (`lpOk`, row below) |
| `apply.lpOk` (`ApplyLeasePrimary` pre gains `E.LPEv … T ∗ ⌜E.lg → L = T⌝`) | defs, body | 4: `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`, `etcd_dist.NewPeerHandler_dist.wp_proof`, `etcd_dist.Serve_dist.wp_proof`. Path: `lpOk ← uberIs ← uberBaseAuth ← srvUberBase ← srvUberOn ← srvKVInvsU ← srvReadFieldsAtM ← isServerReadM ← {leaseTimeToLive.spec, etcdstart.memberUpL ← Serve_dist.spec}` (`tmp/pg18-path.py`) | **premise; `lpOk` weakens (its triple's pre grows), so these 4 axioms' premises weaken and the axioms assert more.** This is the same direction and the same path as pg16's `leaseLiveList` addition. `E` is not pinned there (`srvLpFix` is not in their fingerprint), so `E.LPEv` is the caller's choice. Ruling needed (R-c) |
| `apply.lpEv` (new), `dispatch.spec`, `uberApplier.Apply.spec`, `Apply.specRec` | spec / defs | none (not in the dh graph) | n/a |
| `srvLpFix`, `srvLpCtx`, `srvEnvOk`, `srvLessorEpoch`, `EtcdServer.NewUberApplier.spec`, `ApplyLeasePrimary.spec`, `leasePromote.spec` | defs / spec | none (not in the dh graph) | n/a |
| `claimSpend`, `srvLPEv` (new) | defs | none (reached only through `srvLpFix`, which no axiom reaches) | n/a |
| `kvInv` | unchanged here | (24) | n/a |

- Caveat: `pg11/tcb.json` predates pg15's `γk` threading. Names absent from it may have been renamed since, but
  they were absent then too (`srvLessorEpoch`, `srvLpFix` existed on 2026-12-08).
- Confirm with `etc/tcb-report.py --check` after 5c builds.

## 8. Rulings and order

- **R-a** (texts needing E's OK, Spec or spec-level):
  - `AEnv.LPEv` (§1.2);
  - `apply.lpEv` in `dispatch.spec`/`uberApplier.Apply.spec`/`Apply.specRec` (§1.4);
  - `lpOk`'s `ApplyLeasePrimary` pre (§1.4);
  - `srvLpFix`'s triple (§2.3);
  - `ApplyLeasePrimary.spec` (§3.1);
  - `leasePromote.spec` (§3.2, replacing S6 §3.2);
  - `srvLessorEpoch`'s guarded form (§3.3, amending S6 §3.1).
- **R-b**: carry the spend as a capability (`claimSpend`) and pure facts instead of `kvInv` itself. This is forced
  by the imports (§1.5). The alternative, moving `kvInv` below `InvApplier`, is out of scope.
- **R-c**: accept the premise-weakening of `lpOk` in the 4 axioms of §7, as for pg16. Or pin `E.LPEv` (with
  `E.LR`/`E.LE`) in `isServerReadM`'s rows, which no axiom pins today.
- **Order:**
  1. L1-L5;
  2. the apply package's texts (§1), with `dispatch`'s arm using L4;
  3. the server's (§2-3) and `applyEntryNormal`'s producer;
  4. the 40 literal `LPEv :=` sites.

  Each step builds green with the default `True` carrier until the server pins it. Estimate 450-700 lines.
- **No genuine gap remains.**
  - Blocker 2 has a source, an equality via `γlt`.
  - Blocker 3 exists (`srvClaimM`).
  - Blocker 1 needs §1.5's capability form, not `kvInv`.
  - The only real proof is L1's transfer across `srvEqv`. It has precedent: `cmpEntryOk_transfer`,
    `kv_revLbZ_of_rlogLb_on`.
