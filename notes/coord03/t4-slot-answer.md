# T4: the crash-mode first open in the boot slot (etcd-grove-03, read at nomode-n3-h7 7a1fc0dc; unbuilt)

## 1. Do I agree? Yes, with three corrections
The arm checks against the slot's other rows:
- **T2 fractions.** `dbOpenF` must hold no claim on `db`. In the window, `(js, .only [db])` doesn't exist yet, so the name stays under the slot's `dataSubRow false` half of `(js, .except [])`. Its crash promise is `pendNamed` on that claim's history `hs`.
  - The flip joins code's ½ with the slot's ½ and splits at `db`. Each of `.except [db]` and `.only [db]` ends at ½ slot and ½ code: `dataSubRow true`, `srvDbName` (`srvRowShare`), `dataHalfK`'s `js` row, and `bootOkK`'s crash `Hpath`. No point exceeds 1.
- **Q-D `walNoSaveR`.** At `e = false` it is always `walNoSaveF0`. I pin the arm at `blank = false`: `bootstrap.go:102` comes before `:233`, and case (B)'s `Discard` flips `blank` back to false before `:102`. F0 at `false` is "no WAL, or unnamed". Consistent.
- **G7 `x` pin.** Untouched; the arm names no raft state.
- **T3 `dataHalfK`.** Untouched; it describes the state after the flip.
- **Crash side.** A crash with the backend open and `e` still false has `n = false`. The next generation is a first start again (`.first false false false`), built from `dataLeft _ false`. So the case belongs in the `e = false` data chain (`DataLeftCrash` → `MemberFirstFT`). It maps neither to the `.first false s true` rows nor to `memberFirstCrashF0e` (that one is `e = true`, `KeepB`). `keepBF_crash_left` is the proof template.

**Correction 1 (blocking): name pins.** The flip has to give (O1) `token γt` at the contract's `γt`, beside code's `cmtInvKc … γt`. It has to put `dghostVar kp.γc (own 1) none` into the `if e` tie. With n3's `∃ γt` in the row, the flip gets back a fresh name it can't equal to anything. B4-R's `bkOpenRow` gets away with `∃ γt` only because nothing takes its token back out.
- `γc` is already pinned by the key (`srvKeyF`).
- `γt` needs a new key field, `SrvKN.γo`, following the pattern of `γc`, `γi` and `x`. dist allocates it with the slot (`MemberSlotAlloc`). The changes are a `srvKeyF` conjunct `k.γo = γo`, a `srvKPayEq` conjunct `k.γo = kp.γo`, and `γt = kp.γo` added to `bootstrapContractK`'s pure premise.
- The pre's `token γt` (F-N4-5 (a)) stays. It is now allocated at slot time rather than by `hNSF`.

**Correction 2: (O4) as n3 wrote it is unprovable by dist.**
- `dbCrash` gives the file at `D' ∈ {Dl, Dn}`, not at `Dn`.
- `srvKBF`'s branches where `γc` is shot allow any data. Only `γc` pending refutes them (`srvKBF_tie_dbLeft`).
- So the law takes the `γc` token, and the row holds it from the open's commit point. n3's §4.2 has code hand `γc` to the tie at the flip; in my version it comes from the row.

**Correction 3: the mode stays hidden.** I drop `bkPreImage D`, which nothing uses.

## 2. Texts
`B/InvNew.lean`, beside `bkRecAt`. d6 adds `Hk ghk` under this `∃` only:
```lean
/-- The crash-mode open's record and its crashed side's token; the mode's other names hidden. -/
def bkRecTok (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (γt : GName) : IProp GF :=
  iprop(∃ (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (P : BParams)
      (W Pk : BNames → IProp GF), bkRecAt i0 D KB IC Out gic gout γt P W Pk ∗ token γt)
theorem bkRecTok_crash … : bkRecTok i0 D KB γt ∗ crashed ∗ £ 1 ∗ £ 1 ⊢ |={⊤}=>
  ((∃ γd Dl Dn, dbCrashKeep γd i0 Dl Dn ∗ KB Dl Dn) ∨ (∃ Dl Dn, dbFileDurC i0 Dn ∗ KB Dl Dn))  -- from bkRecAt_crash
```
`E/SrvKeep.lean`. Move `SrvOpenKeyT` above `dataDbRow`:
```lean
/-- (O4) A crash's file under the payload, with `γc` pending, is a first start's leftover at `blank = false`. -/
def srvOpenLeftLaw (KB : Data → Data → IProp GF) (γc : GName) : IProp GF :=
  iprop(□ ∀ (L' : GooseLocalGS GF) (i : Ino) (Dl Dn D' : Data), ⌜D' = Dl ∨ D' = Dn⌝ -∗ KB Dl Dn -∗
    dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
    bbolt.fileHoldsMDurCI (hG := ⟨hG.goose_globalGS, L'⟩) i D' -∗ dbLeft (hG := ⟨hG.goose_globalGS, L'⟩) i false)

def dbOpenF (js : Ino) (hs : NamesH) (n : Nat) (γc γo : GName) : IProp GF :=
  iprop(∃ (i0 : Ino) (D : Data) (KB : Data → Data → IProp GF),
    ⌜(∃ c, theFs GF = some c) ∧ ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) →
      pendNamed i0 (hs.valAfter js K go!"db")⌝ ∗
    bkRecTok i0 D KB γo ∗ £ 1 ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ srvOpenLeftLaw KB γc)

-- dataDbRow, dataKeepF gain (γc γo : GName); the arm:
  | false, some (_, _, some (js, hs)) =>
      iprop(dbKeepF … js hs n blank ∨ (⌜blank = false⌝ ∗ dbOpenF js hs n γc γo))
-- srvKeepAt `.first false`: `dataKeepF h dd blank e` becomes
  (∃ γc γo, ⌜∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k → k.γc = γc ∧ k.γo = γo⌝ ∗ dataKeepF h dd blank e γc γo)
-- srvFirstPend: dataKeepF k.h dd true true k.γc k.γo   (the arm is unused at e = true)
```
`bootstrapContractK`'s pre gains `srvOpenLeftLaw KB kp.γc` beside (O3), plus the premise `γt = kp.γo`.

**What the row holds**
- **`db`'s durability.** No file and no `fileHoldsMDur`-like resource, because the file sits in `recInv` or `cmtInvKc`. There is `bkRecAt` (persistent) and the name's `pendNamed` against the slot's `js` claim history.
- **The name claim.** None.
- **Crash token or payload.** `token γo` (the open's crashed side); the payload is `KB`, inside the record.
- **Anything else.** `£ 2`, `γc` pending, and the law (O4).

**Credits.** Take the `£ 2` from the composition's own steps, framed into the commit update. Only if that fails should the closed arm carry them (`dbKeepF ∗ £ 1 ∗ £ 1`). That fallback means every allocation, gen 0 and each crash re-allocation, needs `£ 2` more, and the slot was already two credits short once (P4-2).

**Flip.** From the row it takes `token γo` (equal to `γt` by the pins) and one `£` into (O1). It moves `γc` into the `e` tie, and drops the record, the law and the other `£`.

**Crash case: `dbOpenF_crash`, a new sibling of `dbKeepF_crash`.**
- If the crash keeps the `db` entry: `pendNamed` gives `i = i0`. Then `bkRecTok_crash` followed by `dbCrash` (from `DbNamed`, via `hent`) or `fileHoldsMDurC_crash` gives `fileHoldsMDurCI i0 D'` with `KB Dl Dn`. (O4) with the row's `γc` gives `dbLeft i0 false`, and `i0` is taken from the crash rest. That is `dbKeepF_crash`'s output at `blank = false`.
- If the crash drops the uncommitted create: `db` is absent, which `dataLeftP` allows. The record is dropped and `Dx` is unchanged.

**dist's discharge of (O4) at `KB := srvKBF kp`:**
1. `srvKBF_at`.
2. Split `fileHoldsMDurCI`: `fileInitC` goes to `dbLeft`'s second arm. The settled file goes through `fileHoldsMDurC_dur` to `srvKBF_tie_dbLeft`, at `srvCreateTie`'s left arm.

## 3. Pitfalls
- **Held twice:**
  - `token γt`: code (pre) → row (at the commit) → `Kb k` (at the flip). The post's `cmtInvKc` is persistent, so there is no second copy.
  - `γc` own 1: pre → row → `e` tie → shot at `Create`.
  - `srvDbName`'s ½ exists only from the flip. Don't copy `bkOpenRow`'s `bkNameFQ` into `dbOpenF`: it would need the `(js, .only [db])` key before the split and would double with `srvDbName`.
  - The slot's `js` ½ is lent through the update and comes back at `hs'`; it is never in the row at the same time.
  - `γt ≠ γt0`: one token can't close both `recInv`'s crashed side and the slot's.
- **Error after the commit point** (Validate's `err ≠ nil ∧ xb`): the row stays in `dbOpenF` at phase `.first false false false`. The deferred crash-mode `Close` is covered by `bkRecAt_crash`'s `dbFileDurC` arm.
- **Signature change.** `dbKeepF_crash` is a plain wand. The new case is a `|={⊤}=>` update that needs `crashed` of `L`. `DataLeftCrash`'s data-row lemma and its use in `MemberFirstFT` move to an update.
- **Keep the mode existential.** The row should name no `BMode`, `BModeF`, `IC`, `Out`, `gic`, `gout`, `Hk` or `ghk`. Only `KB` (the law needs it) and `γo` (the flip needs it) are visible, and they sit inside `bkRecTok`. That way d6's change to `bkRecAt` (`Hk ghk`) is confined to `InvNew`.

## 4. Reach
- No axiom file mentions any of these names: `srvKeep*`, `dataKeepF`, `dataDbRow`, `SrvKN`, `srvKeyF`, `srvDbName`, `bkRecAt`, `dbLeft`, `cmtInvKc`, `bootstrapContractK`, `srvOpenKbLaw`. I grepped all files with `^axiom` (415 axioms) on the ref.
- `FirstContractK` is reached by no axiom.
- Deep reach is unchecked. d6 says 27 axioms reach `cmtInvKc`/`kbIcLaw` through `isBackend`. `bkRecTok` only wraps `bkRecAt`, but that still needs confirming on the VM.
- The open laws are reached:
  - `hBK` (`bootstrap.firstK.law`): (O4), `γt = kp.γo`, `token γt`.
  - `hNSF`: the instance supplies `γo` and (O4).
  - dist's slot allocation and key: `SrvKN.γo`, `srvKeyF`.
- To run on the VM: `etc/tcb-report.py --check` (without `--update`), and `nomention` for `dbOpenF`, `srvOpenLeftLaw`, `bkRecTok`, `dataDbRow`, `dataKeepF`, `SrvKN`, `srvKeyF`. Also check that `bootstrap.wp_proof_dist` stays at 13915039719521139865.

### Critical Files for Implementation
- /shared/etcd-grove-tw (ref `origin/nomode-n3-h7/2026-12-08`, behind upstream): `Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvKeep.lean`
- `Proof/go_etcd_io/etcd/server/v3/etcdserver/FirstContractK.lean`
- `Proof/go_etcd_io/etcd/server/v3/storage/backend/InvNew.lean` (`bkRecAt`, `bkRecAt_crash`)
- `Proof/go_etcd_io/etcd/server/v3/etcdserver/DataLeftCrash.lean` and `DbKeep.lean` (`dbKeepF_crash`)
- `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/MemberBackendF0I.lean` (`srvKBF_tie_dbLeft`, `keepBF_crash_left`: the template for (O4) and the crash case)