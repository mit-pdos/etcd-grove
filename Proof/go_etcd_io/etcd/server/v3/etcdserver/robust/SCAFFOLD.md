# #92 scaffolding: what is proved, what is `sorry`

**Prototype branch `robust-scaffold/2026-12-09`, not for landing** until coordinator-E (and Frans, through 03) have
ruled on its texts: the branch is how the M0 texts are produced (E's "texts before Lean" still holds for `lean`). Plan:
`notes/etcd-robust-plan.md` (issue #92). No module here is reached by a `Link`/`Results`, so no tcb root reaches it. No
`axiom`; every `sorry` is listed below with what it claims and why it is believable.

## Corrections to the plan found while building

- **R1 (n4b, 2026-12-09; adopted by the coordinator):** a component's operation spec takes the caller's update in
  `osAUnc` shape (the token lent at each opening and returned before the step), not the plan §2.3's
  `notCrashed -∗ AU … COMM notCrashed ∗ Q` (which holds the exclusive token across the step and so cannot be opened
  inside an `os` step's `osAUnc`). With that shape two-deep nesting (component invariant inside the caller's) works:
  `walStore_nest` (toy: `logs/h7/n4b/r1-R1.lean`, no `sorry`). Conditions: the component invariant's content timeless
  (or `£`), its namespace disjoint from `walN`/`osN`/`osShN`. `wal.Create`'s and `wal.Discard`'s rename updates
  (`walCreateU`, Discard's AU₁), plain today, are reshaped to `osAUnc` form.
- **The coupling revision adopted** (`/shared/tmp/zeldovich-proving-3/etcd-robust-coupling.md`, coordinator
  2026-12-09): contents are coupled by resources (each component's persistent certificates and lower bounds, kept as
  opaque payloads in its own crash invariant: WAL `walFresh`/`walSaved`/history; data `dataFresh`/`dataBorn`/
  `dbIdxLb`/`snapOk`), and only the pure lifecycle `phaseOk` stays in the member invariant until the birth (the first
  durable `Save`). `imageOk` is derived once at restart (`imageOk_of_certs`). The plan's `couple`/`couple_crash` are
  gone; `osAUnc` is for lifecycle operations only.
- **Risk (a) (n4b): a whole unsynced `Save`, the first included, may survive a crash** (`GooseLang/Ext/AbsDisk/
  Impl.lean:115-119,197-200`; per-byte `GooseLang/Ext/Fs/Impl.lean:184-201`; `WalRecsH.lean:173-182`). So `WalAbs`
  is op-granular (`made md H m`: a crash keeps a prefix `j`, `m ≤ j ≤ |H|`), and a fresh WAL can be **born by the
  crash** (`walAbsCrash_unborn`). Consequence for the design: the birth is not one sync-time transition; the fresh
  WAL's crash law gives `walFresh ∨ born at a prefix`, and the member invariant's not-born arm must be ready to be born
  from the first `Save`'s write on (a pending birth). Reported to the coordinator.
- **Risk (b) (n2os): no joiners in the dist example (`server.go:119`, `NewCluster: true`), but an initial member can
  receive an image before its first durable `Save`** (the peer handler runs beside the first Ready), and a fresh
  restart leaves the `.snap.db` file unread (`bootstrap.go:251-275,288-306,330-335`). The data component's rep admits
  uncertified `.snap.db` files while fresh. Today's first-start leftovers shape (`dataLeftP`/`snapLeft`,
  `SrvKeep.lean:264`, `BootLeft.lean:85`) allows only `.touch` and `db` in `member/snap`: reported as a finding.
- **Risk (e) (n2os): every image deletion passes the durable index floor** (`snapshotter.go:63-66`; `server.go:2142-
  2164`, `:1123` after `backend.go:71,74`; `purgeFile` spares `.snap.db`), so `snapOk` is stable.
- **Risk (d):** `rnDurK_save_law_holds` (`InvWalCrashSteps.lean:171`) and `walSaveH_law_holds` (`:979`) are proved;
  `kbStep.law`/`kbSync.law` are realized by the proved `srvKB_step`/`srvKB_sync` (`BackendKeep.lean:134,162`).
- **P4 (n2os), decided:** a component invariant's body holds only timeless content; persistent handles (invariants such
  as `cmtInvKc`, `snapDirKeep`, `osSharedInv`) sit in the component's persistent handle beside the invariant, pinned by
  one-shot or saved-pred names where the body refers to them (R1's nesting needs the body timeless).
- **Facade deviations from the plan §2.5** (n4's map of theorem A's proof, `logs/m0/thmA-map.md`; accepted by the
  coordinator for the scaffold, 2026-12-09):
  - **F1: (2) `boot` consumes `proto` with `disk`; (3) `crash` and (5) `restCrash` give both back.** Reason: today the
    keep slot receives raft's durable state and vacancy (and, at a first start, the snapshot map and the storage
    registry) at boot, so a boot from `disk` alone cannot be realized. `proto` stays strictly protocol-level:
    `raftState`, `nodeVacant`, the snapshot map, the registry (ghost or protocol resources); nothing file-level and no
    component ghost name. Anything file-level found riding along with it is a finding, reported, not absorbed.
  - **F2: a fifth law, (5) `restCrash`: a disk at rest crosses a crash** (a crash before (2) ran). Reason: the plan's
    four laws cover no crash before boot; today `hR`'s unbooted arm of the generation slot does, and the slot cannot be
    allocated at time 0 (it needs later credits and `notCrashed`, available only at a program step). SpecPlan's
    `disk_crash` (from `diskIdle`) has the same shape.
  - **F3: one `NewServer` law over `MemberDur`** (R7 resolved): realized as a match of today's two arms (`hNSF`,
    `hNSC`); `code` carries the custody's names (`γph`, `γt`, `kr`, the one-shots) privately.

## `Abs.lean` (pure): no `sorry`

## `Facade.lean` (statements only): no `sorry`; law (1) `first` and (4) `newServer` are n4's (`NewServerFacade.lean`, `ThmA.lean`)

## SCAFFOLD-wal (n4b, branch `robust-scaffold-wal/2026-12-09`): the WAL component, M1's first pieces

**No `sorry`, no `axiom`** in what this section lists; nothing here is reached by a `Link`/`Results` beyond the reshaped
specs' existing proofs (which stay proved).

- **R1 correction applied (ledger 2026-12-09, "#92 R1 correction").** `Proof/os/SharedAuX.lean` (new): `osAUncX`, `osAUnc`
  with a binder chosen at the opening (an `AU`'s `∃∃`): `osAUncX_unfold`, `osAUncX_coiter`, `osAUncX_mask_weaken`,
  `au_osAUncX`/`au_osAUncX2`/`au_osAUncXPre2` (a plain `AU` is one), `osAUncX_au` (with the token, a plain `AU` whose
  commit returns it). Reshaped to it, with their proofs:
  - `wal.Discard.spec`'s `AU₁` (pre and `RemoveAll`'s error arm): `discAU₁` (`DiscardR.lean`) opens it at the
    rename's opening with the lent token; `walInv_discardU` (`DiscardSteps.lean`, U') peeks at it with the token its
    own `walInv_open` returns (it used to abort a plain `AU` inside `walInv_step`).
  - `wal.Create.spec`: `walCreateX` (the rename's update over `(i, o)`) and `walCreateU … U` (its accessor, the abort
    giving `U` back, so the error arms still return `U` as given). `walCreate_osAUnc` (`CreateAu.lean`) now opens the
    client's update at the rename's opening (it opened it at the commit, after the token was returned); its abort and
    the no-effect commit close it to `U`.
  - `wal.Create.specSrv`'s inline `AU` → `walCreateX`; `wal.createUs` the same; its two producers convert their plain
    `AU`s by `walCreateX_of_au` (`createUs_plain`, `bootFirstK_createUs`).
- **Nesting, generic and n-deep.**
  - `walStore_nest` (`robust/WalStore.lean`): the store `inv Nc ((∃ w, ghostVar γw ½ w ∗ Rep w) ∨ crashed ∗ tok)` around
    a client's `osAUncX` over its abstract view (`wa`/`wb`) gives the `os` step's `osAUncX`, from a step of `Rep`. Proved.
  - Three deep (risk (c)): `osAUnc_layer` (one crash-guarded invariant around an `osAUnc` gives an `osAUnc`; applying it
    n times is the n-deep lemma), `osAUnc_three`, `ghost_layerStep` (a ghost-variable layer's step from its
    representation's). Proved, toy outside the tree (`logs/h7/n4b/r1-3deep-R1three.lean`, axioms: propext,
    Classical.choice, Quot.sound). Condition as R1: each body timeless.
- **The representation** `walRep h : WalAbs → IProp` over the handle `h`'s pieces, timeless (`walRep_timeless`):
  `none` ↦ `walNoSaveF0I h false` (no WAL, or one with nothing saved, named or not: before `Create`'s success, after
  `Discard`'s rename); `made md [] m` ↦ `walNoSaveF0I h true` at `some d` (closed) or `walNoSaveF1 h true` (open);
  `made md H m`, `H ≠ []` ↦ `walHistH h Hs true ∗ walSyncedLb … m` with `walHistAbs Hs H` (one abstract entry per
  operation, `H[j-1] = walRead (Hs.take j)`). `walHistAbs_crash`: the prefix `walHistH_crash` keeps (`m ≤ j ≤ |Hs|`) is
  `walAbsCrash`'s `made md (H.take j) j`, its history the prefix's.
- **Masks:** `walStoreN` inside `WalFs.walAuMask` (disjoint from `osN`, `osShN`, `walN`), and disjoint from `walLentN`.
- **The lifecycle as exported** (coupling note §3.1): `walFresh γw q k` (halves of a `dghostVar` over `WalPhase`) and the
  persistent `walSaved γw md`; `walFresh_saved` (born refutes fresh), `walFresh_agree`, `walFresh_update` (Create,
  Discard), `walFresh_birth` (the halves persisted to `walSaved`), `walFresh_alloc`. The history resources are the
  existing `walHistH`/`walSyncedLb`/`walSnapRec`.

Not done (next): the store's crash law at the Iris level (`walFresh ∨ born at a prefix`: from `walInv_crash`,
`walHistH_crash`, `walHistAbs_crash`); the lifecycle operations' component specs over `walFresh` (Create, Discard,
the first durable `Save`) by `walStore_nest` from the reshaped layer-1 specs; `walRep`'s `none` arm across `Discard`
of a WAL with saves (today's `walNoSaveD` admits only `Discard` of a WAL with nothing saved, which is all bootstrap
does).

Design findings: (a) above (born by crash; adopted); `Create`'s client update used to be opened only at the commit,
after the rename's opening had returned the token, so R1's correction also moved where it is opened.
