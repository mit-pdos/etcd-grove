# S6 (with S5): the promote token `eo` and the real pins — design for coordinator-E (#90, lease-timing)

Branch `lease-promise-ghost/2026-12-10` @ `1a15bebd3a`. No Lean edited, nothing built. Inputs: pg7
(`notes/lease-stage-b.md`), `tmp/s23-plan.md` (S6, "S6 / R3 answer"), etcd-grove-03 #84 7585026583, d4 #84 7587399965 /
#92 7587392271, ledger 2026-12-08 "d6 (C)" ("Left" (1)-(3)), `notes/etcd-dist-d6.md` §13.13.

## 0. The finding that reshapes S6: a revocable deployment never restarts

- `srvModeOk` (`MemberDir.lean:103`): `.stopped _`/`.crashed _` require `kv.lm ≠ .revocable`; `NewServerR.spec`
  takes `ρ.rd.kv.lm ≠ .revocable` (`Spec/.../NewServerR.lean:80`). So in every deployment where the promise ghost
  means anything (`lm = .revocable`), each member boots **once, fresh**, and never replays a claim.
- The persisted-index floor `pf` (r4/N1) exists only to refute a *second boot* spending a claim the first boot spent.
  With no second boot, the only uniqueness S6 needs is **in-boot**: one apply thread applies each claim once.
- Hence **R3 is not needed for S6.** `srvBeHooked`'s `Pf` stays at its default `True`. `NewServer`/`NewServerR`/
  `applySnapshot`'s `isServer(M)` instance is not touched, and neither are d6 (C)'s leftovers (1) and (2) (`srvKBWF`'s
  unbounded `pf`; `pf` not carried past `memberImageRowsR`). That removes the collision with d4's nsspec and proving-2's
  S0 (§4). The `pf` route is kept in §2 as the prerequisite of a later lift, "revocable restarts".
- **E's call (S6-a):** accept the scope "eo uniqueness in-boot, guarded by `lm = .revocable`; `Pf`, `pf` deferred
  until `srvModeOk`/`NewServerR` admit a revocable restart".

What *does* need a source in-boot is **one spender per member id**. A claim names a member (`IRRModel.leasePrimary =
some m`), and only `m`'s apply thread promotes (`member == self`). Logically, two server instances with the same id
would both be allowed to spend. So the spender needs a per-id exclusive right (§1.3, ruling S6-b).

## 1. The `eo` authority (in `kvMainN`'s body)

### 1.1 Names

`LeaseTimeNames` (`InvRequest.lean:183`) gains one field (defaulted, like its siblings, so the `KVNames` literals of
S3/S4 do not change):

```lean
  /-- (S6) the claim spenders: a ghost map member id ↦ the spending apply thread's claim floor name (`some γa`), or
  the right to register (`none`, exclusive, held by the member's boot until `NewServer` registers). -/
  sp : GName := 0
```

### 1.2 Definitions (new, `LeaseTimeInv.lean`, defs tier, `GooseGlobalGS` section)

```lean
/-- The claims of the committed log `L`: for each entry that makes a claim (`claimStep` moves), the claim number, the
member it names and the entry's index. -/
def claimsOf (γk : KVNames) : List EntryModel → List (Nat × w64 × w64) := fun L =>
  (List.range L.length).filterMap fun i =>
    let P := L.take i; match L[i]? with
    | some m => if kvClaim γk (P ++ [m]) ≠ kvClaim γk P then
        (match apply.irrDecode m.data with
         | some rq => rq.leasePrimary.map fun mid => (uint.nat (kvClaim γk (P ++ [m])), mid, m.index)
         | none => none) else none
    | none => none

/-- The promote token of claim `c` (§1.3 [H2]): the owned `none` entry. -/
def promoTok (γk : KVNames) (c : Nat) : IProp GF := c ↪[γk.lt.eo] (none : Option GName)

/-- A spent claim's record: the claim `c` of member `mid` at index `j` was spent by the registered apply thread of
`mid`, whose claim floor is at least `c`. -/
def eoSpent (γk : KVNames) (c : Nat) (mid : w64) : IProp GF :=
  iprop(∃ γa : GName, mid ↪[γk.lt.sp]□ (some γa) ∗ monoNatLbOwn γa c)

/-- (S6) **The epoch owners' invariant**, a conjunct of `kvMainN`'s body at the committed log `L`: the authority of
`eo` over exactly the claims of `L`; each one unspent (its token in the invariant) or spent (persistent `some γl`)
with its record; and the spenders' authority. In a non-revocable deployment, `True` (§0). -/
def eoInvK (γk : KVNames) (L : List EntryModel) : IProp GF :=
  if γk.lm = .revocable then
    iprop(∃ (O : GMap Nat (Option GName)) (S : GMap w64 (Option GName)),
      ghost_map_auth γk.lt.eo 1 O ∗ ghost_map_auth γk.lt.sp 1 S ∗
      ⌜∀ c, c ∈ dom O ↔ ∃ mid j, (c, mid, j) ∈ claimsOf γk L⌝ ∗
      [∗list] x ∈ claimsOf γk L,
        (promoTok γk x.1 ∨ ∃ γl, x.1 ↪[γk.lt.eo]□ (some γl) ∗ eoSpent γk x.1 x.2.1))
  else iprop(True)

/-- The registration right of member `mid` (exclusive): `none` at `sp`. -/
def spRight (γk : KVNames) (mid : w64) : IProp GF := mid ↪[γk.lt.sp] (none : Option GName)

/-- (S6) **The apply thread's spender row**: registered as `mid`'s spender with floor name `γa`, the floor's
authority at `f` (the latest claim it spent or passed). -/
def spRow (γk : KVNames) (mid : w64) (γa : GName) (f : Nat) : IProp GF :=
  iprop(mid ↪[γk.lt.sp]□ (some γa) ∗ monoNatAuthOwn γa 1 f)
```

- `claimsOf` has `Nodup` on the first component (claim numbers strictly grow: `claimAfter_le` and `+1`), which keeps
  the `[∗list]` and the `dom O` clause consistent. Lemma `claimsOf_snoc`.
- Note on the `sp` map's two states: the persistent `some γa` is registered once from the exclusive `none` (the
  `ghost_map` update `none → some`, then persisted), as `eo`'s.

### 1.3 Where it goes, who changes it

- **`kvInv`** (`KVAuthModel.lean:855`): the body gains `∗ eoInvK γk L` after `kvGrantDepM γk L`. This is a body-only
  change: `kvInv`'s statement and arguments are unchanged.
  - The claim arm is not a separate definition. It is `kvInv`'s commit step (`kvInv_commit_*` over an entry with
    `claimStep` moving), which mints `promoTok γk c` (`ghost_map_insert` at the fresh key `c = kvClaim` after the
    entry: fresh because claim numbers grow). Other entries leave `claimsOf` unchanged.
  - Destructuring sites: pg5 counted about 42 unfold/destructuring sites of the body. Most bind the body whole. The
    commit lemmas (`InvRequest`/`KVApplyOn`/`KVPropOff`) gain a frame of `eoInvK`, with `claimsOf_snoc` at the commit
    of a claim entry.
- **Allocation** (`kvInvOn_alloc_boot` and its three callers, S4's places): `ghost_map_alloc ∅` for `eo`, and for `sp`
  `ghost_map_alloc` of `{mid ↦ none | mid ∈ M}` for the cluster's members `M`. The rights `spRight γk mid` go out to
  the members' boots.
  - **Ruling S6-b: where the right travels.** (i) recommended: the body of `srvReqIds ρ E₀ id` (`InvReqIds.lean:36`,
    sealed, `@[no_expose]`) gains `∗ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id)`. That is a body-only change:
    `srvReqIds` is already per member id, and it is already the NewServer pre's `Hids`, so no Spec text changes.
    Its producers (`srvReqIds_intro`'s callers: etcdstart, dist start, auth starts) take the right from the
    allocation.
    (ii) a new named conjunct of `NewServer.specCase`'s pre: a Spec change, in d4's file.
  - Members added by a conf change do not get a right at allocation. Either the conf-change commit mints one (`sp`
    insert at a fresh id, inside the same commit step), or such a member never spends. A claim naming it then cannot
    be promoted, which is false of Go. So the leasetiming deployments need either fixed membership or that mint.
    **Ruling S6-c.**
- **Registration** (`NewServer`'s fresh arms, in the proof, before `NewLessor`): `spRight γk id` → `|==> ∃ γa,
  spRow γk id γa 0` (allocate `γa` at `0`, update `none → some γa`, persist). The `spRow` goes into the apply thread's
  `srvLessorEpoch` (§3.4).
- **The spend** (`leasePromote`, §3.2): open `kvMainN` (`kvInv`), find `x = (c, id, j) ∈ claimsOf γk L` from the rlog
  lower bound of the prefix through the claim entry. Its disjunct is `promoTok`, because the other disjunct's
  `eoSpent` gives `monoNatLbOwn γa' c` with `id ↪[sp]□ some γa'`. Agreement with `spRow`'s persistent entry gives
  `γa' = γa`, and the authority's `f < c` refutes the bound.
  - Then update `promoTok γk c` → `c ↪[eo]□ some γl`, raise `γa` to `c`, and leave `eoSpent γk c id` from the raised
    authority.
  - Needs `f < c`: `srvLessorEpoch` carries `f ≤ uint.nat cl` with `cl` the apply thread's latest claim, and the spend
    is at `c = uint.nat (cl + 1)` (r47's no-wrap).
- `eo` is keyed by `Nat` (the lessor's epochs, `srvW`'s `ε`). A claim `c : w64` maps to `uint.nat c`.

## 2. `srvBeHooked`'s `Pf` (R3): deferred; the texts for the lift

No text changes in S6 (§0). For the record, the lift "revocable restarts" needs:
- `isServer`/`isServerM`/`srvFieldsAt(M)`/`srvBeHooked` at `Pf := fun D => monoNatLbOwn γpf (uint.nat (metaIdxOf D))`.
  `metaIdxOf` and `srvOutK` would move down from `dist/crash/BackendKeep.lean` to the server's defs (names unchanged),
  since `isServer` cannot name dist.
- **Spec texts that change at the lift** (each names `isServerM`/`srvBeHooked` at the default today):
  - `NewServer.lean`: `specCase`'s post, through `MemberDir.srvBuiltS`, plus the corollaries;
  - `NewServerR.lean:156` (`srvBuiltR`);
  - `EtcdServer__applySnapshot.lean:209`;
  - the apply-thread specs that thread `isServerM`: `applyAll:245,296`, `apply:106`, `applyEntries:84`,
    `applyEntryNormal:92,108`, `snapshot:76`, `applyAll:82,139` (`isServerC`);
  - `EtcdServer__ApplyLeasePrimary.lean:57` (`srvBeHooked s γ ci cl E`).

  Either each gains a `Pf` argument, or `Pf` becomes a name in a record they already carry (`ApplyNames` or
  `AEnv`: `pfm : Option GName`, `none` in plain mode, where `bSynced` gives nothing). The second changes no Spec text,
  only the records' literals.
- The `pf` record would then join `eoSpent` (`∗ monoNatLbOwn γpf j`). The restart would re-register `id` (needing the
  old generation's `crashed`, which refutes a live old thread through `notCrashed`, or the stop keep's handover of
  `spRow`), with the old `pf` authority from the crash image. That is d6 (C)'s leftover (2); leftover (1) as well, if
  the restart window spends.

## 3. S5 with S6: the exact texts

### 3.1 The pins and the epoch, with `γk`

`InvApplier.lean` (defs; no Spec file names any of these, pg7's grep):

```lean
-- before: abbrev srvWPins (γl : GName) := lease.lessorTimePins γl (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
abbrev srvWPins (γk : KVNames) (γl : GName) : IProp GF :=
  if γk.lm = .revocable then
    lease.lessorTimePins γl (fun γl ids ε => srvW γk γl ids ε) (fun γl id ε => srvWp γk γl id ε)
      (fun γl id ε => srvWg γk γl id ε)
  else lease.lessorTimePins γl (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
```

(`srvW`/`srvWp`/`srvWg`'s argument order to be checked against `lessorTimePins`' binder order.) The law `srv_wvLaw`
(`srvW_mono`, S1) for the revocable branch.

```lean
-- lessorEpoch l γl ε  →  lessorEpoch γk l γl ε
def lessorEpoch (γk : KVNames) (l : GoInterface) (γl : GName) (ε : Nat) : IProp GF :=
  iprop(∃ lp : Loc, ⌜l = lease.lessorIface lp⌝ ∗ lease.lessorInv lp γl ∗ lease.epochHalf γl ε ∗ srvWPins γk γl)
-- lessorEpochO l → lessorEpochO γk l;  lessorOk lg on l → lessorOk γk lg on l (its Promote/Demote triples' lessorEpoch)
```

**`srvLessorEpoch`** (the new form; S5 item 2 plus S6's spender row):

```lean
def srvLessorEpoch (s : Loc) (γk : KVNames) (γl : GName) (c : w64) : IProp GF :=
  iprop(∃ (l : GoInterface) (ε : Nat), srvLessorAddr s ↦□ l ∗ lessorEpoch γk l γl ε ∗ lease.lessorRdPool γl ∗
    ⌜ε ≤ uint.nat c⌝ ∗
    -- (S5) the epoch is ended, or primary at the claim `c` with the prefix through its entry
    (lease.epochEnded γl ε ∨ ⌜ε = uint.nat c⌝ ∗ ∃ Pc, monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc ε⌝) ∗
    -- (S6) in a revocable deployment, the apply thread's spender row, its floor at most the claim
    (⌜γk.lm = .revocable⌝ -∗ ∃ (mid : w64) (γa : GName) (f : Nat), srvMemberIDAddr s ↦□ mid ∗
      spRow γk mid γa f ∗ ⌜f ≤ uint.nat c⌝))
```

(The wand under a pure premise keeps the row exclusive. A `match` on `γk.lm` would do the same; pick whichever
`iframe` handles better.)

- `srvLpFix s E := (E.LR, E.LE) = (srvLR s E.γcl E.γbe E.γlv E.lg, srvLessorEpoch s γk (mvccLeases E.γ))` needs `γk`.
  Take it from `E`: a new `AEnv` field is avoided by `srvLpFix s γk E`, so `srvEnvOk s γk γ ci E cl γr γw`,
  `srvFieldsAt …`, `isServer s γ ci TM E ρ γr` with `γk := ρ.rd.kv = γr.kv` (already in `isServer`'s arguments: no
  new parameter there). So the ripple stops at `srvEnvOk`/`srvLpFix`/`srvLpCtx`, which `isServer` instantiates at
  `γr.kv`. `srvLeaseFacts s γcl lg` → `srvLeaseFacts s γk γcl lg` (its `lessorOk`); `srvLR` likewise.
- `srvLessorEpoch_intro` (NewServer's) takes the new conjuncts at `c = 0`, `ε = 0`:
  - `epochEnded γl 0` (NewLessor's, M3.2);
  - the spender row at `f = 0` from the registration (§1.3).
  - `NewServerR`'s (non-revocable): the wand vacuous.

### 3.2 `leasePromote.spec` (Spec text; S6's spend + S5's `Wp`)

```lean
-- before
{{ isPkgInit … ∗ srvLeaseClaimInv s γcl ∗ srvLeaseConfInv s ∗ srvLessorAddr s ↦□ l ∗ lessorOk lg on l ∗
    threadTok ∗ lessorEpoch l γl ε ∗ ⌜ε < uint.nat index⌝ ∗ lease.lessorRdPool γl }}
  s.leasePromote(index)
{{ RET #(); threadTok ∗ lessorEpoch l γl (uint.nat index) }}
-- after  (∀ … (γk : KVNames) (γ : ServerRaftNames) (mid : w64) (γa : GName) (f : Nat) (Pc : List EntryModel) (L : List w64) (q : Qp))
{{ isPkgInit … ∗ srvLeaseClaimInv s γcl ∗ srvLeaseConfInv s ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l ∗
    threadTok ∗ lessorEpoch γk l γl ε ∗ ⌜ε < uint.nat index⌝ ∗ lease.lessorRdPool γl ∗
    -- (S6) the KV invariant, the claim's prefix (ends with `index`'s claim entry, naming this member)
    kvInv γ γk ∗ monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc (uint.nat index) ∧
      (uint.nat index, mid, (Pc.getLast!).index) ∈ claimsOf γk Pc⌝ ∗
    (⌜γk.lm = .revocable⌝ -∗ srvMemberIDAddr s ↦□ mid ∗ spRow γk mid γa f ∗ ⌜f < uint.nat index⌝) ∗
    -- (S5) the live list, lent
    lease.leaseLiveList γl q L ∗ ⌜L = (kvLeases γk Pc).ids⌝ }}
  s.leasePromote(index)
{{ RET #(); threadTok ∗ lessorEpoch γk l γl (uint.nat index) ∗ lease.leaseLiveList γl q L ∗
    (⌜γk.lm = .revocable⌝ -∗ spRow γk mid γa (uint.nat index) ∗ uint.nat index ↪[γk.lt.eo]□ some γl) }}
```

- The proof: the spend (§1.3) before `Promote`, then `Promote` with `Wp := srvWp γk γl id (uint.nat index)` for each
  `id ∈ L`, built from:
  - the `eo` entry;
  - `Pc`, `lastIsClaim`;
  - `id ∈ (kvLeases γk Pc).ids` (from `L`'s equation);
  - `kv_grantIds_nodup` at `Pc` (kvInv's).
- In a non-revocable deployment the pins are trivial and `Wp` is `True`.
- **`L`'s equation is the weak point.** The store's live set at the apply point must equal the KV model's at the
  applied prefix. `ApplyLeasePrimary`'s caller has it from `kvModel_eqv` and `txn.leasesKnown` (pg7 item 3).
  Ruling S6-d below: whether `leasePromote` takes `⌜∀ id ∈ L, id ∈ (kvLeases γk Pc).ids⌝` (the inclusion is all `Wp`
  needs: weaker, easier) in place of the equation. Recommended: the inclusion.

### 3.3 `lessor.Promote.spec`'s pre (approved, #84 7584980576) and `leaseLiveList`

```lean
-- before: … ∗ □ (∀ id : w64, lessorWp γl id n) ∗ …
-- after:  … ∗ leaseLiveList γl q L ∗ ([∗list] id ∈ L, □ lessorWp γl id n) ∗ …   post: … ∗ leaseLiveList γl q L
/-- (new, `InvLessor.lean`, lessor defs) a fraction of the lessor owner's live-set share: the ids live in the
lessor's map. -/
def leaseLiveList (γl : GName) (q : Qp) (L : List w64) : IProp GF := leaseFrag γl q L   -- the owner half's piece
```

`lessorOk γk`'s `Promote` triple: the same addition (with `∀ q L`). `Promote`'s proof (`lessor__Promote.lean:377,889`)
gets `k ∈ L` from `lessorMu`'s half and the fragment. Where the fragment comes from on the server side (apply's
`kvRest`/`leasesLive`, `lessorUserW`) is pg7 item 3. It is threaded `dispatch` → `apply.lpOk` →
`ApplyLeasePrimary.spec` → `leasePromote.spec`.

### 3.4 `ApplyLeasePrimary.spec` (Spec text)

The pre adds:
- `kvInv γ γk`;
- the prefix `Pc` through the entry being applied, which ends with a claim naming `member` (dispatch's `m`; a new
  argument `idx : w64` for the entry's index, or `Pc` alone);
- `lease.leaseLiveList γl q L` with the inclusion.

`srvLessorEpoch s (mvccLeases E.γ) c` becomes `srvLessorEpoch s γk (mvccLeases E.γ) c`, in pre and post. The post
gives back the live list. The spender row rides inside `srvLessorEpoch` (raised to `c + 1` on the own-claim branch,
untouched by the demote branch, where `f ≤ c ≤ c + 1`). `srvBeHooked s γ ci cl E` is unchanged (§0).

`apply.lpOk`'s triple (apply package) takes the same additions. Its `Pc` and `L` come from `dispatch`'s caller
(`applyEntryNormal`: the rlog lower bound of the applied prefix, `γk.rlog = γ.raft.log`).

### 3.5 `apply.leLend` and `AEnv.GrantEv`

```lean
-- AEnv gains (Chain.lean:897, defaulted):
  /-- (S5) the grant's evidence for `Wg` at the epoch `ε`: what `LeaseGrant`'s arm supplies for the granted id -/
  GrantEv : w64 → Nat → IProp GF := fun _ _ => iprop(True)
-- leLend, before:
  □ (∀ c, E.LE c -∗ ∃ ε, epochHalf (mvccLeases E.γ) ε ∗ (∀ id, lessorWg (mvccLeases E.γ) id ε) ∗ (epochHalf … ε -∗ E.LE c))
-- after:
  □ (∀ c, E.LE c -∗ ∃ ε, epochHalf (mvccLeases E.γ) ε ∗
      (lease.epochEnded (mvccLeases E.γ) ε ∨ □ (∀ id, E.GrantEv id ε -∗ lessorWg (mvccLeases E.γ) id ε)) ∗
      (epochHalf … ε -∗ E.LE c))
```

- Server: `E.GrantEv id ε := ∃ P, monoListLbOwn γk.rlog P ∗ ⌜uint.nat (kvClaim γk P) = ε ∧ id ∉ (kvLeases γk
  (claimPrefix P ε)).ids ∧ id ∈ (kvLeases γk P).ids⌝ ∗ ∃ τ0, id ↪[γk.lt.gs]□ τ0`. Its last conjunct is S8's (`gs`).
  Until S8 the server's `GrantEv` omits the stamp, and `srvWg` keeps it, so the grant arm can only take the
  `epochEnded` side. **S5's `Wg` is therefore only complete at S8.** Ruling S6-e: land S5/S6 with the grant's `Wg`
  arm proved only through `epochEnded` (a primary member's grant then needs S8), or hold S5's `leLend` change for S8.
- `srvLeLend` gives the left arm from `srvLessorEpoch`'s `epochEnded`, and the right arm from its primary arm plus
  `GrantEv`.
- Users: the four `LeaseGrant` specs and `grantPre`/`grantPost` (apply package: Spec texts that state `leLend`
  through `E`). Their text is unchanged where they say `apply.leLend E`; the meaning moves.

### 3.6 The `γk` threading (about 15 definitions; parameter ripple, no new facts)

- `srvWPins`, `lessorEpoch`, `lessorEpochO`, `lessorOk`, `srvLeaseFacts`, `srvLR`, `srvLessorEpoch`, `srvLpFix`,
  `srvEnvOk`, `srvLpCtx` gain `γk`.
- `srvFieldsAt`/`srvFieldsAtM`/`isServer`/`isServerM` pass `γr.kv` / `ρ.kv`: no new parameter.
- Theorems: `srvWPins_wg`, `srvLessorEpoch_intro`, `srvLeLend`, `srvLpFix.*`, `srvEnvOk_nxT`, `lessorOk_of_lessorInv`.
- Spec texts naming one of them:
  - `EtcdServer__leasePromote.lean` (`lessorOk`, `lessorEpoch`);
  - `EtcdServer__leaseDemote.lean` (`lessorEpochO`, if it names it);
  - `EtcdServer__ApplyLeasePrimary.lean` (`srvLeaseFacts`, `srvLessorEpoch`);
  - `lease/lessor__Promote.lean` (no `γk`: lessor-level).
  - Grep before the edit: `etc/importers.py --uses lessorOk …`.

## 4. Collisions

- **d4's nsspec** (one canonical `NewServer.spec`; 30 files, phase 2 after this branch and S0 land). S6 as scoped in §0
  touches **none** of `NewServer.lean`, `NewServerR.lean`, `EtcdServer__applySnapshot.lean`, `MemberDir.lean`'s
  bundles, or the apply-thread specs' `isServerM`. Its NewServer-side changes are inside proofs (`NewServerOneProof`'s
  fresh arms register the spender, `srvLessorEpoch_intro`'s new premises) and in `srvReqIds`'s sealed body (S6-b (i)).
  - Overlap: `NewServerAlloc*` (S4 already touched them; S6 adds `sp`/`eo` allocations next to S4's) and the
    `srvReqIds_intro` producers (etcdstart, dist start). d4 said they touch none until this branch lands.
- **proving-2's S0** (`srvDirRun`/`CompCustody.run` arity; `RestartComp`, `RestartGlue`, `CompPKLinked`,
  `CompThmALinked`, `NewServerOneProof`, `NewServerRAt`, `MemberDir`). Only `NewServerOneProof` (the fresh arm's
  registration) is shared, and that is a proof body. Lands either order, with a textual merge in that file.
- **The deferred R3** (§2) is where the collision would be. It changes `isServerM`'s argument in 10 Spec files and the
  canonical post. It should follow nsspec, not precede it: once `NewServer.spec` is one statement, `Pf` (or the
  `pfm` field) enters it once.
- **Proposed order:** this branch's S5/S6 (as §0) first, landed before d4's phase 2 (d4 waits on it anyway). Then S0
  and nsspec. Then, when revocable restarts are wanted, the R3 lift on the canonical spec.

## 5. Sizes and buildable steps

| Step | What | Lines | Spec texts |
|---|---|---|---|
| 6a | `LeaseTimeNames.sp`; `claimsOf` (+ `claimsOf_snoc`, `Nodup`), `promoTok`, `eoSpent`, `spRight`, `spRow`, `eoInvK` (defs, no users) | 120-200 | none |
| 6b | `eoInvK` in `kvInv`'s body; commit step's mint; allocations; `kvInvOn_congr` | 200-350 | none (body) |
| 6c | `spRight` in `srvReqIds` (S6-b (i)); producers allocate/pass; NewServer's fresh arms register | 100-200 | none (sealed body) |
| 5a | `γk` threading (§3.6), pins still trivial (`srvWPins γk` = today's at every `lm`) | 250-400 | leasePromote, ApplyLeasePrimary (arity), leaseDemote? |
| 5b | `leaseLiveList`; `Promote.spec`'s pre (ledger); `lessor__Promote` proof; `lessorOk`'s triple | 150-300 | `lessor.Promote.spec` |
| 5c+6d | `srvLessorEpoch`'s new form; `leasePromote.spec`/`ApplyLeasePrimary.spec` (§3.2, 3.4) with the spend; `lpOk`, dispatch's `Pc`/`L` | 400-700 | leasePromote, ApplyLeasePrimary, apply `lpOk` |
| 5d | the real pins at `lm = .revocable` (`srvWPins`'s `if`) | 50-100 | none |
| 5e | `AEnv.GrantEv`, `leLend`'s new form, `srvLeLend`, the grant arm (S6-e) | 200-400 | apply `leLend` (meaning) |

Total about 1500-2600 lines. Each row builds alone in that order (5a's trivial pins keep everything green until 5d).

## 6. Axiom rows (no fpwalk: `/shared/tmp/ps2/f12/fpwalk.py` does not exist; by grep over the 320 axiom files)

| Changed definition | Axioms whose statement reaches it | Path | Polarity |
|---|---|---|---|
| `kvInv` (body: `eoInvK`) | `etcd_noRefusal`, `etcd_noOtherRefusal` (`v3rpc/NoRefusal.lean:73,105`), `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft`, `NewPeerHandler_dist.wp_proof`, `Serve_dist.wp_proof` (pg6) | `isServerReqM` → `srvReqFieldsAtM` → `kvInv` (`ReqOn.lean:607`) | premise: stronger invariant assumed, so the axiom is weaker (safe) |
| `srvReqIds` (body: `spRight`) | none found (no axiom file names it) | n/a | n/a |
| `lessorOk`, `lessorEpoch(O)`, `srvLessorEpoch`, `srvLpFix`, `srvEnvOk`, `srvLeaseFacts`, `leLend`, `leasePromote`, `ApplyLeasePrimary`, `lessor.Promote` | none names them in its text | possibly through `isServerReqM`'s lease rows, if `srvReqFieldsAtM` reaches `lessorOk` (not found in its body) | premise if any |
| `srvBeHooked`, `isServer(M)` | none, and unchanged under §0 | n/a | n/a |

Confirm with `etc/tcb-report.py --check` after 6b and 5c (every fingerprint through `kvInv` moves; no `--update`
without E).

## 7. Rulings for E

- **S6-a**: scope, as in §0: in-boot uniqueness only, guarded by `lm = .revocable`; R3 (`Pf`) and d6 (C)'s leftovers
  deferred to a "revocable restarts" lift.
- **S6-b**: the per-member registration right, in `srvReqIds`'s sealed body (i), or a new NewServer pre conjunct (ii).
- **S6-c**: members added by conf change: mint `sp` rights at the AddNode commit, or require fixed membership in
  revocable deployments.
- **S6-d**: `leasePromote`/`ApplyLeasePrimary` take the live list's inclusion in `kvLeases γk Pc`, not equality.
- **S6-e**: the grant's `Wg` before S8: prove only the `epochEnded` arm now, or hold 5e for S8.
- **Texts needing E's OK** (Spec): `leasePromote.spec` (§3.2), `ApplyLeasePrimary.spec` (§3.4), `lessor.Promote.spec`
  (§3.3, approved in principle), `apply.lpOk`/`leLend` (§3.4, 3.5).
