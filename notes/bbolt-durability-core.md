# bbolt's durability core (B7–B9): the restated specs, proposed (2026-12-04, etcd-grove#88)

This note proposes three spec changes, which `bbolt_etcd_robust` (#88) needs and the etcd crash line (#50,
`memberFirstCrash.law`) shares:
- the crash-aware first `Open` (B7);
- `Commit`'s synced mark (B8);
- the reader's synced view (B9).

The gaps are netscw's (`notes/bbolt-netscw-proof-plan.md` §3) and are mapped in `notes/bbolt-etcdapi-gap.md`.
**Nothing here is built or proved yet.** The specs are posted for review before any proof.

Design rules:
- **One canonical spec per function** (#88 7410821635; superseding this note's first rule, "no frozen text changes,
  a new variant beside each frozen spec"): a change generalizes the function's one spec in place, its callers moved
  once; no variants, no adapter corollaries. A spec covering several holders of a resource (the caller, a crash
  invariant) is a case split on its input (`Open.spec`'s `OpenHold`, B7′).
- **The crash vocabulary is `ApiCrash.lean`'s**, extended by two predicates and three laws.
- **Each addition gets a ledger entry** (`notes/specs-only/ledger.md`) before it is written.

## What the workload needs, and why the frozen specs fall short

- **An acknowledged commit survives a crash.** `Tx.Commit.spec`'s success post gives only the update's `Q`. The client's
  `boltCrashRec γ i Dl Dn` keeps falling back to `Dl` (the previous version) until a later `Begin(true)` mints the synced
  mark (`boltCrashRec_new`, from `regX`). etcd's backend gets away with this because `batchTx` begins a new writer at
  once. The workload's server answers the client before any next `Begin`.
- **A read-only transaction's view survives a crash** (F1, fixed in the fork: `writeMeta` holds `metalock` across the
  meta's `fdatasync`). `DB.Begin.spec`'s read update fires at the meta copy on unversioned `boltState`, and gives the
  reader no fact about the durability of what it read.
- **The first boot under crashes.** `Open.specC` takes an existing settled durable file (`fileHoldsMDurC`). The first
  `Open` creates `db` and initializes it, and a crash in between leaves several possible states:
  - no `db` at all (the name not yet durable);
  - an empty file;
  - a partly initialized one: every byte zero or `initImg`'s, the fork's crash-safe `init`,
    `Open/InitPartial.lean`'s `openOK_initPartial`.

  The next `Open` re-initializes the file in the last two cases. The crash law `boltCrashRec_crash` excludes the
  `init` phase (`a.phase ≠ .init`).

## B8: `Commit`'s synced mark

**Status (2026-12-04): proved** on `i88-b8/2026-12-04`, with one change (#88 7410821635, one spec per
function): the statement below is not a variant `Tx.Commit.specV` but `Tx.Commit.spec` itself, generalized; its
callers (the backend's `batchTx` commits) take `Q := fun _ => Q₀`. The internal `Tx.Commit_err.spec` carries the
family and the mark, minted in `cm_meta_step`.

**Vocabulary** (`ApiCrash.lean`):
```lean
/-- **Version `ν` of `γ` finished its commit's second `fdatasync`** (persistent; `True` outside crash mode):
the synced mark's lower bound at `γ`'s registered crash names (internally `syncedB (bnsOf γ.gs) ν`). -/
@[no_expose] def boltSynced (γ : BoltName) (ν : Nat) : IProp GF

/-- **A synced version's record falls back to its own data.** The client's half of the committed data
pins the record's version, so `Dl` can be dropped. -/
theorem boltCrashRec_synced (γ : BoltName) (i0 : Ino) (Dl Dn : Data) (q : Qp) (ν : Nat) :
    boltCrashRec γ i0 Dl Dn ∗ boltStateV γ q Dn ν ∗ boltSynced γ ν ⊢
      boltCrashRec γ i0 Dn Dn ∗ boltStateV γ q Dn ν
```
The proof:
- the two halves of `cv` agree, so the record's version is `ν`;
- the registered names agree (`cnReg_agree`);
- the evidence's left disjunct, `syncedE c.cg ν`, is what `boltSynced` holds.

**The spec** (new, `Tx__Commit.lean`): `Tx.Commit.spec` with a versioned update and the mark in the success post.
```lean
abbrev Tx.Commit.specV : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : BoltName) (T : TxView)
    (Q : Nat → IProp GF),
  {{ boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗
      ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; txDone tx ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ν, Q ν ∗ boltSynced γ ν) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ ((∃ ν, Q ν) ∨ ncAUd nc (…the same update…) Q))) }}
```
- The update is `ncAUd`, the family form `DB.Begin` already uses (`Api.lean`), at `α := Nat`.
- `Tx.Commit.spec` follows at `Q := fun _ => Q₀`, dropping the mark.
- **Proof:** at the end of `Commit` (`writeMeta`'s `fdatasync` done, the phase back to `idle` by `bDur_sync_commit`,
  `rwlock` still held), the writer's file share is `bMeta p C' …` at the new state. `bMeta_syncedB`
  (`Inv/BFileSynced.lean`) mints `syncedB B C'.txid`, as `beginRWTx` does for `regX`.
- **Risk** (netscw §4, spike 3): the phase's return to `idle` must be visible where `Commit` returns. With the F1 fix it
  happens under `metalock`, before `close`.

## B8′: the pre-version's mark in `Commit`'s update

**Status (2026-12-06): implemented** on `i88-b8p/2026-12-06`, pending coordinator-E (#88 7448289931; ledger
2026-12-06 "B8′"). The gap (#88 7448226247 item 1): an empty commit `k+1` can land before commit `k`'s thread uses
its post's mark, and `boltCrashRec_putStep` keeps the old fallback on an unchanged commit, so the record is at
`ν_k + 1` with fallback `D_{k-1}` and `boltCrashRec_synced` (at `ν_k`) no longer applies.

- **The spec**, generalized in place: `Tx.Commit.spec`'s update (in the pre and in the error arm's returned update)
  is `<{ ⌜D' = T.base⌝ ∗ boltSynced γ ν ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>`; the success post is
  unchanged. Internally `Tx.Commit_err.spec` the same (mark `syncedB (bnsOf γ.gs) ν`).
- **Proof:** the commit point (`commitStep_commit`, under `metalock`) holds `metaR`'s mark of the committed version
  `C.txid` (B9's conjunct, default `S := syncedB B`); `commitAU` (`Commit/Step.lean`) and `au_commit_fire(_nc)`
  (`Commit/Fire.lean`) take `syncedB B ν` and hand it to the commit; `cpFired_intro`, `cpFired_land` and
  `cp_fire_crash` pass it from `#Hsyn`.
- **The law** a client uses: `boltCrashHole_synced` (`ApiCrash.lean`): `boltCrashHole γ i0 Dl Dn ν ∗ boltSynced γ ν ⊢
  boltCrashHole γ i0 Dn Dn ν`. At its commit the client holds the hole (its half went into the update), not the half
  at `ν`, so `boltCrashRec_synced` does not apply there; after this law, `boltCrashRec_putStep` gives fallback `Dn`.
- **Callers:** etcd's backend drops the mark (`CommitK.lean`'s `cmtK_commitAU`/`cmtK_stopAU`; `batchTx__commit.lean`
  through `commitAU_of_unversioned`). `boltState_commit_au` and `commitAU_of_unversioned` moved from `Api.lean` to
  `ApiCrash.lean` (beside `boltSynced`); their internal forms (`Inv/State.lean`) drop any `R ν` the commit hands over.
- **Remark (found while implementing):** the hole alone already gives the stronger record: `boltCrashHole γ i0 Dl Dn ν
  ∗ boltStateV γ ½ S (ν + 1) ⊢ boltCrashRec γ i0 Dn S` holds for every `S` (the evidence's right disjunct with
  `P := Dn`, the hole's `histE ν Dn`, needs `P = Dn ∨ P = S`, true at `P = Dn`). `boltCrashRec_putStep`'s
  `if S = Dn then Dl else Dn` is a needless weakening; with the stronger law the gap closes without any mark.

## B9: the reader's synced view

**Status (2026-12-04): proved** on `i88-b9/2026-12-04`, as for B8 (#88 7410821635, one spec per function): not a
variant `DB.Begin.specV` but `DB.Begin.spec` itself, generalized to the statement below (its docstring names the
F1 fix `upamanyus/bbolt@9084601`). Its callers (the backend's `unsafeBegin` and `Snapshot`) take
`Q (D, _) := Q₀ D` through the lemma `readAU_of_unversioned` (`Api.lean`) and drop the mark. Internally
`metaR` carries `S C.txid` (default `syncedB B C.txid`); `commitStep`'s closer gives it back with `S` weakened to
`syncedB ν ∨ ⌜ν = C'.txid⌝`, and `writeMeta` restores the mark after the meta's `fdatasync` (`metaR_synced`;
`bMeta_syncedB` in crash mode, `cnReg none` outside), before `metalock.Unlock()`; `open_core_fl` mints it at
`Open` (`bMeta_syncedB`); `beginTx` copies it out with the meta and fires the versioned update at
`(treeData C, C.txid)`.

**The spec** (new, `DB__Begin.lean`): the read update is versioned, and the post carries the mark of the version read.
```lean
abbrev DB.Begin.specV : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (db : Loc) (γ : BoltName) (w : Bool)
    (Q : Data × Nat → IProp GF),
  {{ isBolt (GF := GF) db γ ∗
      (if w then emp else iprop(threadTok ∗
        ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
          <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q)) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Begin")) (Val #w))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ txDB tx γ db ∗ ∃ D : Data,
        (if w then boltTx tx γ 1 (TxView.wr D)
         else iprop(boltTx tx γ 1 (TxView.ro D) ∗ ∃ ν, Q (D, ν) ∗ boltSynced γ ν))) ∨
      (…the error arm, as DB.Begin.spec's, the update given back…) }}
```
- **Why it is true:** with the fork's F1 fix, `metalock` is held from `writeMeta`'s `pwrite` through its `fdatasync`. A
  reader copies the meta under `metalock`, so the version it copies has finished its sync whenever no commit holds
  `metalock`.
- **Proof:** the mark must be minted under `metalock` without the writer's file share. This needs `metalock`'s lock
  invariant to carry `syncedB B C.txid` of the committed state `C`. That is a new conjunct, which `writeMeta`
  re-establishes after its sync from `bMeta_syncedB`, and `Open` at the start.
- **Risk:** the lock invariant's change touches every `metalock` user: `beginTx`, `writeMeta` and `Open`'s
  initialization. It is internal only; no public text changes beyond the new variant.
- `DB.Begin.spec` follows at `Q (D, _) := Q₀ D`, through `boltState_eq_V`.

## B7: the crash-aware first `Open`

**Status (2026-12-05): proved, one canonical `Open.spec`** (`i88-b7/2026-12-05`; B7′, approved coordinator-E #88
7447663077). Not `Open.specC` generalized but both `Open.spec` and `Open.specC` replaced by ONE `Open.spec`, a case
split on who holds the file (`hd : OpenHold`, `Spec/go_etcd_io/bbolt/ApiOpen.lean`): `caller sy` (the old plain spec,
literally) or `inv qo r Q` (crash mode: the caller's part `qo` of the claim on `b`, `os.OpenFile.specCreateS`'s own
split: `none` is N1, the whole claim in the update and `b` a file, the caller supplying `osLogLb h.next`; `some q` is B7,
`q + r = 1` and `b` a file or absent; the update over `osNames r h ∗ openFileC h b D` at `boltAuMaskC N`, committed with
`boltCrashRec γ i D D ∗ crOut j b h r oc`, `Q γ i`). Why `qo` and not N1's whole claim at an absent name: that form is
false (`os.OpenFile`'s retry after a create and `EINTR` reopens whatever `b` names then, after the commit gave the claim
back to the caller; ledger "2026-12-05: bbolt's `Open` has two specs"). `boltCrashRec_crash` generalized in place to
`fileHoldsMDurCI`; no record-dropping law (affine). `os.OpenFile.specCreateS` hands over the new file's `OsMeta`
(`crMeta`) at its update's commit (done in place). Proof: `Open.wp_proof` by cases on `hd` (`Open.wp_proofG`;
`Open.wp_proofGC` over `openFileDbC_shared`, an existing file at any split, or `openFileDbCN_shared`, the created one).
Callers: etcd backend's `newBackend` (`newFileM`'s crash update now over `fileHoldsMDurCI`); dist/crash `BackendKeep`
refutes the torn-`init` case of `dbCrash` by its payload (`bkImgAny_not_fresh`: no image is the empty data). The
statement history below (the variants, then `Open.specC` generalized) is superseded.

**Vocabulary** (`ApiCrash.lean`):
```lean
/-- **The file of inode `i` is a partly initialized database, durable** (what a crash in `init` leaves, by
`InitOk`): at most four pages, every byte zero or `initImg`'s, every byte durable, the size settled, no
sync cut. `Open` initializes it again (the fork's crash-safe `init`; `openOK_initPartial`). The empty
file is one. -/
@[no_expose] def fileInitC (i : Ino) : IProp GF

/-- **What a crash leaves of `γ`'s file**: a settled durable database (`fileHoldsMDurC`) or, holding the
empty data, a partly initialized one. -/
def fileHoldsMDurCI (i : Ino) (D : Data) : IProp GF :=
  iprop(fileHoldsMDurC i D ∨ (⌜D = ∅⌝ ∗ fileInitC i))
```

**The crash law,** extended to the `init` phase (`boltCrashRec_crash`'s variant, the same premises):
```lean
theorem boltCrashRec_crashI … :
    ⊢ boltCrashRec γ i0 Dl Dn -∗ crashRest Q … Dx false V' ={E}=∗
      ∃ D', ⌜D' = Dl ∨ D' = Dn⌝ ∗ fileHoldsMDurCI i0 D' ∗ crashRest Q … (i0 :: Dx) false V'
```
In the `init` phase, `Dl = Dn = ∅`, and `bDur_init_iff`/`InitOk` give `fileInitC`. The existing law is the corollary
for a record known past `init`. Every record `Open.specC` makes is past `init`, so its callers keep it.

**The specs** (new, `Open.lean`):
- **`Open.specCI`**: `Open.specC` with the update's file `fileHoldsMDurCI i D` in place of `fileHoldsMDurC i D`. Its
  commit point is unchanged (right after `os.OpenFile`). The record it gives:
  - for a partial file, `boltCrashRec γ i ∅ ∅` at phase `init`;
  - for a settled file, the record as before.

  `Open.specC` follows.
- **`Open.specCN`**: the name `b` absent (`h.cur !! b = none`), in crash mode (`FsNoErr`, `optsAtSyncs`). The update
  fires at the create, inside `os.OpenFile`'s create step (`OpenFileS`'s `specCreateS`, the crash-aware arm). It gives
  `∀∀ γ i, ⌜γ.ns = N⌝ ∗ boltCrashRec γ i ∅ ∅ ∗ <the create's log entry> , COMM Q γ i` at phase `init`, and the claim
  as `crOut` leaves it.
  - A crash before the creation is durable leaves no `db`: the record's inode is not named, so the caller's invariant
    falls back to "absent". That needs a law dropping a record whose inode the crash does not name.
  - After the creation is durable (F2's model: the file's `fsync` commits its creation), `boltCrashRec_crashI` applies.
  - The success post is `Open.specC`'s, at `D = ∅`.
- So the server's generation invariant, on every boot, is one of:
  - `db` absent;
  - `db` names `i` with `fileHoldsMDurCI i D`;
  - the open record.

  Each boot runs `Open.specCN` or `Open.specCI`; after a crash the record becomes `fileHoldsMDurCI` or "absent".

**Proof:**
- `Open.wp_proofGC`'s init branch in crash mode, over `bDur_write_init`, `bDur_sync_init`, `bDur_init_done` (the
  phase lemmas exist, pure) and the poison phase (C★);
- the crash invariant allocated at the create in place of after the open;
- `openOK_initPartial` for re-initialization.

This is netscw §4's spike 4, the largest bbolt unknown.

## Sharing with the etcd crash line (#50)

`memberFirstCrash.law` (`examples/etcd/dist/crash/MemberCrash.lean`, B4 there) needs the first `Open` of etcd's
`member/snap/db` under crashes. That is `Open.specCN`/`Open.specCI` with the record law, the same specs. etcd's
writers do not need B8 (`batchTx` begins again at once, `boltCrashRec_new`). Its readers do not need B9 (etcd's
linearizability rests on raft's WAL).

Proposal:
- the #88 lead writes B7–B9 in bbolt (`Spec/go_etcd_io/bbolt/`, `Proof/go_etcd_io/bbolt/`);
- etcd-grove-03 consumes `Open.specCN`/`Open.specCI` in `memberFirstCrash.law`;
- either side may ask for the statements to change before they freeze.

## Order

1. Ledger entries for the three additions.
2. B8 first: the smallest, and it de-risks the phase question. `boltSynced`, `boltCrashRec_synced`, `Tx.Commit.specV`.
3. B9: `metalock`'s invariant conjunct, `DB.Begin.specV`.
4. B7: `fileInitC`, `boltCrashRec_crashI`, `Open.specCI`, then `Open.specCN`.

Each step builds and links on its own. No axiom is added: each spec is proved before it lands, or stays off `lean`.
