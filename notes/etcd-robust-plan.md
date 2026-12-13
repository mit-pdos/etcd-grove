# The plan of record for `etcd_robust` (issue #92)

**Status: plan of record**, adopted by the PI on 2026-12-09 (announced on #84, 7552958295; discussion and
decisions on issue #92). It supersedes the keep-slot/`bootstrapContractK` approach to theorem A's boot-time
laws (`notes/decisions.md`, "`etcd_robust`: a sealed member-disk interface over two storage components").
Below is the design review as adopted, verbatim. Line numbers refer to `origin/lean` `2293ee126f` and the H7
branch (`nomode-n3-h7/2026-12-08`), which is frozen at `8fb9ef9a07` and is not landed as `hBK`; its proved
lemmas are M1's and M2's material. Progress against the milestones (§4) is recorded in `notes/STATUS.md`,
"Theorem A's open laws".

---

# `etcd_robust`: diagnosis and plan (2026-12-09, read-only design review)

Scope: how to prove `etcd_robust.spec` (`Spec/.../examples/etcd/dist/TopLevelRobustness.lean:103`) from
where the repository is today. Read at `origin/lean` `2293ee126f` and `origin/nomode-n3-h7/2026-12-08`
(H7), with the H7 logs under `/shared/tmp/zeldovich-coordinator/nomode-n3/`. Nothing was built; nothing in
the repository was changed. Paths: `S/` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/`, `D/` =
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`, `R/` = `Proof/go_etcd_io/raft/v3/`. Line numbers
of `S/SrvKeep.lean`, `S/MemberDir.lean`, `S/FirstContractK.lean` are the H7 branch's.

What I did not verify is listed in §7.

---

## 0. The answer in short

1. **The user's worry is half right, and the half matters.**
   - *Not the problem:* the cluster-level argument. It already talks only about abstract per-node state.
     Raft's durable state is one global ghost value per node, `raftState γ id S` (`R/InvNode.lean:739-790`),
     with proved crash laws (`nodeCrash`, `readyCrashEnter`); persist-before-send is a ghost step
     (`readyEnter`); a restart image is `DirImage` (`S/MemberDir.lean:73`); the cluster composition
     (`D/crash/ClusterStartCC.lean`, `etcd_safe_of_boot`, `D/BootSkel.lean:208`) is abstract in the
     member's keep. No other node's proof looks at a member's files.
   - *The problem:* inside one node, at boot. There is no layer between raw file-system claims and the
     member's image. One server-level invariant, the keep slot (`srvKeepAt`, `S/SrvKeep.lean:590-667`),
     holds the WAL directory's, the data directory's and the backend file's file-level state side by side,
     indexed by a phase (`SrvKeepPh`, `:530`) and by flags (`blank`, `e`, `WalRowSt`, `DirCl`, `DataSub`).
     Its state space is the product of the components' lifecycles, and every boot-time callee has to be
     re-specified to work through it ("lent" specs: 132 files mention them).
   - A first start is not a value of the abstract state. `memberGen` is `memberFirstL ∨ memberRestart`
     (`D/crash/MemberGen.lean:142`), and the first disjunct is file-level leftovers. That is where
     F0/F0e/FT/R, `hBK`, and both `NewServer` arms come from.
2. **The coordinator's hypothesis (a per-node abstract recovered state) is right at the top and
   incomplete.** The top-level state exists for restarts (`DirImage`, `DirState`). What is missing is
   (a) `fresh` as a sealed value of the same state, and (b) one level down, **two storage components with
   small abstract states** (the WAL directory; the data directory with the backend), each with its own
   crash invariant and crash law. The member couples them by a pure relation.
3. **The code already implements the collapse.** The fork's `bootstrap` (`bootstrap.go:77-100`:
   `wal.Unsaved`, `removeBackendDurably`, `wal.Discard`) makes every crash before the first durable
   `Save` recover as a fresh start. The proof enumerates those windows at the file level in a contract
   that theorem A's hypotheses name; it should prove once, inside the WAL component, that they are all
   the abstract state `none` or `unsaved`.
4. **The plan** (§4): freeze theorem A's surface behind a sealed member-disk interface (the spec plan's
   `diskState`/`disk_crash`, `SpecPlan/.../etcdserver/ApiBoot.lean:385,774`, which the main tree was
   meant to converge to); split the slot into component invariants; first closed result a **boot-only
   crash theorem for one member**; then the restart, then theorem A, then the remaining classes. Most
   existing proofs are reused as component internals.
5. **Candid caveat.** This does not remove the file-level work of verifying `bootstrap`; it confines it.
   The framework has no crash weakest precondition, so every Go function between a durable syscall and a
   component boundary still needs an atomic-update spec. The gain is that case analysis becomes a sum of
   small state machines instead of a product, stops become proof-internal, and the first/restart split
   disappears above the components.

---

## 1. Diagnosis

### 1.1 What the framework forces

Perennial's Lean port has no `wpc`, no post-crash modality, no crash borrows (no hits in Perennial or the
repository). A crashing machine's obligation is (`Net/Statement/DistCrashAdequacy.lean:560`,
`CrashBootWpGT`):

```
P L ⊢ threadTok ={⊤}=∗ WP boot {{ … }} ∗
  ∀ L' V', crashed@L -∗ osInv@L' -∗ crashRest Q L L' [] false V' -∗ X L L' -∗ ownGoState@L' ∅ -∗ £ 1 ={⊤}=∗ P L'
```

The crash wand is built at boot. It can reach the old generation's durable resources only through
invariants of the form `inv N (Body ∨ crashed@L ∗ tok)` (`Perennial/GooseLang/NotCrashed.lean`,
`inv_nc_acc`). The file extension gives back knowledge of a crashed file or directory only in exchange
for the old generation's claims (`crashRest_region'`, `GooseLang/Ext/Fs/TreeSharedCrash.lean:81`;
`osCrash_take_runs_keep`). So:

- everything that must survive is inside such an invariant **at every step**;
- every function that writes it needs a logically atomic spec whose update opens the invariant with
  `notCrashed`.

This is a real constraint, and it is the reason for "lent" specs. It does not dictate **which** invariant
holds a resource or **what state** an update is stated over. Those two choices are where the explosion is.

### 1.2 The structural choices that cause the explosion

**(C1) One slot at the server level holds file-level rows of all components.**
`srvKeepAt` (`S/SrvKeep.lean:590`). Its `.first false _ e` arm (`:606-651`) holds, together:
`walNoSaveR h blank e γw` (the WAL directory's fragment at an incarnation, owned or lent),
`dataKeepF h dd (blank || e) e γc γo γk γdr` (`:368`: the data directory's inode, a `DirCl`, the
`member`/`member/snap` sub-claims, the commit bound, the `db` row and its data), `raftState … init`, the
snapshot map, and from `e` on the backend keep and four one-shot ties. The arms are tied by flags shared
across components (`blank || e`, `n → e`, `γc`'s tie of `blank` to `wal.Create`).

Consequence: a gap in one component's lifecycle changes the shared text. H7's stops are exactly these:

| stop | what it is | where it belongs |
|---|---|---|
| G-C1 | a WAL whose name is not yet durable | WAL directory lifecycle |
| G-D2, F1, F2 | `wal.Discard`'s two updates; no clean token between them | WAL directory lifecycle |
| G3, G1 | a leftover `db` when no WAL exists | data directory lifecycle + coupling |
| G-S7, G-S7c | `db` unlinked; which history entries write `db` | data directory lifecycle |
| G-S7b, G-S13 | masks and lender state for directory claims | data directory lifecycle |
| §13/§13a (new) | `bootstrapSnapshot` `.lent`; 165 lines rebuilding `fileFree`/`snapFreeAll` in the caller | a contract boundary inside one component |

Each fix added a ghost name to `SrvKN` (`:385-437`: now `γc γi γo γq γpf γw γk γdr` beside the handles),
to `srvKeyF` (`:565`, twelve equalities), to `srvMemberDir`'s `gen, fresh` arm (`S/MemberDir.lean:162-181`)
and to `bootstrapContractK`'s pre (`S/FirstContractK.lean:149-188`).

**(C2) The slot's state space is a product.** `SrvKeepPh = first (node snap be) | restart (node open) |
stopped`, times `blank`, times `WalRowSt = own i o | lent γl`, times `DirCl = whole | split`, times
`DataSub`'s nested options, times `dataDbRow`'s arms. The restart side has the same shape:
`WalPh = files dropped | handle`, `BkPh = settled | open0 | stopped | renamed j | open1 j`
(`S/InvCrashImage.lean:563-566`). Each component's lifecycle is short; the proof pays for their product
because one invariant holds them.

**(C3) Custody is split in halves between the slot and the code.** `dataKeepF` holds half of each claim
and half of a state ghost (`γdr`); code holds the other halves (`bootstrapContractK`'s pre). Halves exist
so that some callees can keep their plain specs. The price: every contract between two functions must
say which half of which claim is where, in which history, with which lender state. The coordinator's new
items (1) and (2) are this: `bootstrapSnapshot`'s `.lent` post "gives only names and claims", and the
caller rebuilds the file state from them.

**(C4) A first start is a disjunct, not a value.** `memberGen = clusterFacts ∗ (memberFirstL ∨
memberRestart)`; `srvMemberDir`'s `gen` custody has a `fresh` arm with a three-way disjunction of area
shapes (`walAreaFreshAK | walAreaBlankAK | walAreaUnnamedAK`) and a `crashed w` arm. Hence two
`NewServer` arm laws (`hNSF`, `hNSC`), and the crash law split into F (`n = true`), F0 (`e = false`),
F0e, FTP, R (`D/crash/MemberKeepSlot.lean:351-444`). kvraft, the working template
(`KvRaft/.../kvraft/TopBoot.lean:83,214`), has no such split: its generation predicate is "raft's
durable state `S`, and the file holds `S`", and a first start is `S = init` with the file absent.

**(C5) The boundary that does exist is transparent.** `srvMemberDir κ γ ρ id dd ds` with `ds : DirState =
fresh | stopped w | crashed w` is the right top-level shape. But the custody `κ = .gen X L γph γt kr KbL
KbcL` (`S/MemberDir.lean:114`) carries the slot's key (`SrvKeepKey = SrvKeepPh → SrvKN → Prop`) and
keeps, and the definition is exposed. So the open laws that theorem A takes as hypotheses
(`D/crash/EtcdBootCOff.lean:80-106`) are stated over file-level text, and every internal ghost name is a
change "in A's cone".

**(C6) Process amplifies it.** Two repository rules meet (C5): "text that theorem A reaches needs the
owner's approval" and "one canonical spec per function, no variants". The first turns each internal ghost
name into a stop (about 12 on 2026-12-08/09, each approved the same day, none changing the design). The
second turns each custody difference into a mode parameter of the canonical spec (`BootSnapMode`,
`BMode`, `.lent`). Neither rule is wrong; they are being applied to text that should be private.

### 1.3 Do the other open laws and classes share the cause?

- `hBK` (H7): (C1)-(C3), (C5). By its own sweep (composition draft §9) steps 4, 6, 9, 11-15 fit; 7 and 8
  were closed today; 1-3, 5, 10 are open and each needs more lent text.
- `hF0e`: (C1), (C4). Its docstring says it is "not provable over today's slot" because the running
  backend's keep assumes an mvcc image, which a first start's data is not until `NewServer`'s
  constructors commit; hence the one-shot `γi`. In §2 the backend component's state is raw bbolt data and
  "is an image" is the member's pure coupling, so this window needs no special case.
- `hR` (B4-R): (C2), (C3). The plain restart contract is proved (`hCrashC`,
  `wp_bootstrapCrashContract`). B4-R re-derives it in keep form, one lent variant per callee
  (`wal.Open/ReadAll/Repair/RecordSnapshotDrop.wp_filesLent`, `bootstrapCrashContractK`), over
  `WalPh × BkPh`.
- `hNSF`, `hNSC`: (C4), (C5): two arms because the state has two shapes; hard to state because the
  custody is the slot's internals.
- `hServe`: **not** this cause. It is the one-spec work on `Serve`, independent of crashes.
- Remaining classes (auth, leases, compaction): **partly** this cause. Restart with auth on, lease
  revocation or the compactor is unproved even for a graceful restart (`srvModeOk`,
  `S/MemberDir.lean:103`). That is image work (what a backend at index `i` holds), independent of the
  slot. It would share the cause only if it were done per phase of the slot; in §2 it is done once, in
  the pure predicate `imageOk`.

### 1.4 What is closer to right than feared

- Raft: the abstraction the user asks for, proved (§0).
- The run-time crash invariant: after the first `Save` the slot holds only invariant handles and tokens
  (`srvDurKeep`, `Kb`, `srvSnapKeepK`), each a component's own crash invariant (`rnDurInvK`,
  `S/InvWalCrash.lean:525`; `bkImage.KeepB`). `memberGenS_crash_law_holds` and the backend laws are
  proved.
- The WAL has an abstract durable state and a client-facing crash law (`WalDur`, `walCrash`,
  `walDiskAt_crash_keep`, `Proof/.../storage/wal/Crash.lean:1204`).
- The adequacy bridge and the skeleton exist: `etcd_safe_of_boot : EtcdBootC → EtcdBootCBad →
  etcd_robust.spec`.
- The spec plan already has the sealed interface: `diskState γ ds k`, `diskIdle`, `diskAcc`,
  `disk_crash.spec`. `notes/specs-only/pernode-crash-plan.md` §2.1 planned `inv diskN (diskState ∨
  crashed)`. The main tree put `srvKeepAt`'s concrete rows where the opaque `diskState` was planned.

So the explosion is concentrated in **boot-time lifecycle** (first start, and restart before
`newRaftNode`), not in the protocol argument and not in the running server.

---

## 2. The right abstraction

### 2.1 What etcd persists and what recovery does (the facts the design rests on)

From the fork at the pin (agent survey with file:line; `bootstrap.go`, `wal/`, `etcdserver/raft.go`):

- The dist server uses a **dedicated WAL directory** on a root of its own, no WAL purge
  (`MaxWALFiles = 0`), no `.snap` files (a snapshot is a WAL record; received images are
  `member/snap/<i>.snap.db`).
- First start: directories; backend open (creates `member/snap/db`); `wal.Create` (tmp directory,
  records, fsync, rename, parent fsync); raft's bootstrap entries exist only in memory until the **first
  Ready's `Save`**, after `Start()`. The apply loop can commit them to the backend before that `Save`.
- Recovery before the first durable `Save`: `wal.Exist` false, or true with `wal.Unsaved` true; then the
  backend is removed durably, the WAL discarded, and the start is fresh. A leftover `db` when
  `Exist` is false is opened as is (it can hold only what `bolt.Open` and the pre-`Create` constructors
  committed).
- A torn `Save` reads back as no `Save` (fork fix), so a `Ready` batch is entered or not.
- The backend's consistent index may be **ahead** of the WAL (apply runs beside `Save`); every entry at
  or below it is committed in the cluster. Restart repairs the WAL up to it (`catchUpWithBackend`).
  So the WAL and the backend are not related to each other directly: each is related to the cluster's
  committed log.
- A received snapshot: either the backend's index is at least the record's, or `<i>.snap.db` exists;
  restart renames it over `db`.
- Leader messages may leave before the leader's own fsync; follower acks and the leader's self-ack only
  after it.

### 2.2 Three layers, and what each may mention

```
cluster / protocol   raftState γ id S, committed log, kvInv, addresses        (global ghost; exists)
      │   mentions only: MemberDur (fresh | image), never a file
member disk          memberDisk γm ds / memberKeep γm L                       (sealed; new facade)
      │   mentions only: WalAbs, DataAbs, and the pure coupling
components           walStore γw … / dataStore γd …                           (new packaging of existing proofs)
      │   mention: fs claims, incarnations, inodes, name histories, bbolt pages
file extension       osNames, osMeta, crashRest                               (exists)
```

Rule: a layer's invariant holds the lower layer's **abstract ghost state** (half of a ghost variable),
never its files. A component owns its region's claims **whole**, inside its own crash invariant; nothing
above it holds a claim, a half, an inode or an incarnation.

### 2.3 The components

**WAL directory** (region: the dedicated WAL root; disjoint from the data directory).

```lean
inductive WalAbs
  | none                                   -- recovery: Exist arbitrary; if true, Unsaved true
  | unsaved (md : WalMeta)                 -- recovery: Exist true, Unsaved true
  | saved (md : WalMeta) (σ : StorContents) -- recovery: ReadAll reads σ (raft's StorContents, as today)

def walAbsCrash : WalAbs → WalAbs → Prop
  | .none, w' => w' = .none
  | .unsaved md, w' => w' = .unsaved md
  | .saved md σ, w' => ∃ σ', w' = .saved md σ' ∧ walReadCrash σ σ'   -- from walImg: a record-granular prefix reaching the last sync

walAbs γw q w : IProp           -- ghost variable (global ghost, so it survives the generation)
isWalStore γw L : IProp         -- persistent: inv walStoreN ((∃ w, walAbs γw ½ w ∗ walRep@L w) ∨ crashed@L ∗ token)
```

`walRep w` is private. For `none` and `unsaved` it is today's `walNoSaveF0`/`walNoSaveF1` content
(`S/SrvKeep.lean:77-180`): `walDirIsI dir i o`, `walNoSaveD`, `walCleanI`, `walNamed`. For `saved` it is
`walInv`'s content with the handle or the files (`WalPh`). **Linearization points**, which make three
states enough:

- `wal.Create`: `none → unsaved` at its **return** (after the parent's fsync). A renamed, not yet durable
  WAL is still `none`; `Exist` may answer either way there. This is G-C1, inside the component.
- `wal.Discard`: `unsaved → none` at its **first** update (the rename). Whatever a crash leaves between
  the two updates is `none`. This is G-D2/F1/F2, inside the component.
- First `Save`: `unsaved → saved`. Later `Save`/`SaveSnap`: `saved σ → saved σ'`.

Operation specs are atomic updates over `walAbs` only, with the crash token passed (the shape
`wal.Open.spec` already has):

```lean
{{ isWalStore γw L ∗ (notCrashed -∗ AU <{ ∃∃ w, walAbs γw ½ w }> @ M, ∅
                                      <{ walAbs γw ½ (step w), COMM notCrashed ∗ Q w }>) }}
  wal.Discard lg dir
{{ err, RET #err; … }}

theorem walStore_crash :
  isWalStore γw L -∗ walStoreTok γw L -∗ crashed@L -∗ walAbs γw ½ w -∗ osSharedInv@L R -∗
  crashRest Q L L' D false V' ={E}=∗
  ∃ w' D', ⌜walAbsCrash w w'⌝ ∗ walAbs γw 1 w' ∗ walIdle@L' γw w' ∗ crashRest Q L L' (D' ++ D) false V'
```

`walIdle@L' γw w'` is the component at rest in the next generation (claims whole, no handle); a boot
update turns it into `isWalStore γw L' ∗ walStoreTok ∗ walAbs γw ½ w'`.

**Data directory** (region: `dd`, `member`, `member/snap` and all names in it: `db`, `<i>.snap.db`,
temporaries). One component, because the snapshot rename crosses `db` and `<i>.snap.db`.

```lean
structure DataAbs where
  db : Option backend.Data              -- the durable (last committed) backend; none: no usable db (absent or bbolt's init leftovers)
  snaps : GMap w64 backend.Data         -- received images present

def dataAbsCrash (d d' : DataAbs) : Prop := d' = d      -- commits are atomic (BoltCrashDb); a rename in flight is resolved inside the component
```

`dataRep d` is private: today's `dataKeepF`/`dataDbRow`/`dbKeepF`/`dbOpenF` rows, `DirCl`, `DataSub`,
the name histories and `dataLeftH`, the one-shots `γk`, `γo`, the open backend's `cmtInvKc` and
`bkImage.KeepB` content, `snapDirKeep`. Directory existence is internal: the component's rep has "not all
directories durable yet" as a private sub-state of `db = none ∧ snaps = ∅`.

Its operations, each one atomic update over `dataAbs`: `TouchDirAll` ×2 and `bootstrapSnapshot` (no
abstract change), open-or-create (`db : none → some D₀` or unchanged), commit (`some D → some D'`),
`removeBackendDurably` (`→ none`), save a received image, the recovery rename
(`db := snaps[i]`), close. Because `bootstrapSnapshot` and the backend open are in one component, the
coordinator's item (2) (the caller rebuilding `fileFree`/`snapFreeAll`/`snapDirOwn`) is a private lemma
between two functions that share a rep invariant; it crosses no contract.

**Raft durability**: unchanged. `rnDurInvK` ties `raftState γ.cl id (durOf vk)` to the WAL's history and
the pending batch; its crash law is `rnDurK_crash` over `readyCrashEnter`/`nodeCrash`. Restated over
`walAbs γw ½ (.saved md σ)` in place of `walHistH h Hs`.

### 2.4 The member's abstract durable state and the pure coupling

```lean
inductive MemberDur                       -- = today's DirState without `stopped`
  | fresh
  | image (w : DirImage')                 -- S : RaftState, σ : StorContents, i, A, D, mb, pf : today's DirImage minus ghost names

/-- The backend holds a committed prefix, up to node-local slack. One predicate, used everywhere. -/
def imageOk (C : ClusterFacts) (D : backend.Data) (i : w64) (A : List EntryModel) : Prop :=
  -- i = 0 and D is a stage of the constructors' schema (∅ ⊂ meta ⊂ … ⊂ alarm; today's D3 disjunct and dbStOk), or
  -- D is the image of the committed prefix A at index i (imageRestAt, mvccImage, bkTermRow, confRowW), closed under
  -- compaction progress, a ConfState one change ahead, auth and lease buckets as functions of A

def couple : WalAbs → DataAbs → Prop
  | .none,        d => d.snaps = ∅ ∧ ∀ D, d.db = some D → preCreateStage D      -- G3: a leftover db is a pre-Create stage
  | .unsaved _,   d => d.snaps = ∅                                              -- backend arbitrary: the next boot removes it
  | .saved _ σ,   d => ∃ D, d.db = some D ∧ snapRows σ d                         -- σ's live snapshot record > idx D → its image is in d.snaps

def absOf : WalAbs → DataAbs → MemberDur
  | .saved _ σ, d => .image …
  | _, _ => .fresh
```

The Iris part of the coupling (not pure, but not file-level): for `saved`, the cluster facts that today's
`srvCrashImageAt` holds beside the files: `srvRLogLb A`, `srvCIPair`, `confAt`, `wal.crashImageR`
(`StorageHoldsHF S σ`, the committed log reaching `σ.b`). They are persistent or protocol-level.

The member's invariant, per generation:

```lean
memberInv γm L := inv memberN (
  (∃ w d, walAbs γm.w ½ w ∗ dataAbs γm.d ½ d ∗ ⌜couple w d⌝ ∗ imageFacts γm w d ∗
     (match w with | .saved .. => emp            -- raftState is in rnDurInvK, tied to σ
                   | _ => raftState γ.cl id RaftState.init ∗ ∃ x, nodeCrashTok γ.cl id x))
  ∨ crashed@L ∗ token γm.t)
```

No phase variable, no key, no `SrvKN`. "Is the node running", "is the backend open", "is the WAL a handle
or files" are each one component's private state.

**What a crash does to the abstract state** (one pure lemma, the place where "is the WAL/backend split
crash-consistent" is argued):

```lean
theorem couple_crash : couple w d → walAbsCrash w w' → dataAbsCrash d d' → couple w' d'
theorem absOf_crash  : … → absOf w' d' = .fresh ∧ absOf w d = .fresh  ∨  ∃ img img', … imageCrash img img'
```

`imageCrash`: raft's state is the old one or the old one with the pending batch entered (raft's own
laws decide which, from `σ'`); the backend is unchanged; the index may be ahead of `σ'`.

### 2.5 The sealed member-disk interface (what theorem A sees)

One API module (`S/MemberDiskApi.lean`, in `etc/api/`), definitions `@[no_expose]`. It is the spec
plan's `diskState`/`diskIdle`/`disk_crash`, at the dist shape:

```lean
memberDisk γm ds : IProp        -- at rest in generation hG: exclusive. ds : MemberDur
memberKeep γm L  : IProp        -- persistent handles + the crash tokens (the crash wand's)
memberCode γm L ds : IProp      -- the boot program's side (the halves of walAbs/dataAbs, notCrashed-openable)

-- (1) first generation: from the machine's start
memberDisk_first : fsStartResG L σ.fs ∗ ⌜ServerStart m σ⌝ ={⊤}=∗ ∃ γm, memberDisk γm .fresh
-- (2) boot of a generation
memberDisk_boot  : memberDisk γm ds ∗ £ k ={⊤}=∗ memberCode γm L ds ∗ memberKeep γm L
-- (3) crash: the per-node crash obligation
memberKeep_crash : memberKeep γm L -∗ £ 1 -∗ crashed@L -∗ crashRest etcdCQ L L' [] false V' -∗
                   idIssueCrashStart L L' -∗ osInv@L' ={⊤}=∗
                   ∃ ds', memberDisk@L' γm ds' ∗ memberProto C id ds'
-- (4) recovery: ONE triple, no arms
NewServer.spec   : {{ memberCode γm L ds ∗ memberProto C id ds ∗ cfgOk … }} NewServer cfg
                   {{ s err, (⌜err = nil⌝ ∗ isServer s … ∗ memberRun γm L) ∨ (⌜err ≠ nil⌝ ∗ …) }}
```

`memberProto C id ds` is the protocol side of the state: for `fresh`, `raftState γ.cl id init ∗
nodeVacant ∗ nodeBoot …` and the member's slice; for `image w`, `raftState γ.cl id w.S ∗ nodeVacant ∗`
the image facts. It lives in the invariant while the generation runs; (3) hands it back.

Then:

```lean
memberGen C cfg id := clusterFacts C ∗ ∃ γm ds, memberDisk γm ds ∗ memberProto C id ds      -- one case
```

and `CrashBootWpGT`'s `P L` is `memberGen@L ∗ ownGoState ∅`, exactly kvraft's `kvPc`. Theorem A's
composition (`clusterStartDCC`) is already parametric in the keep and needs (1)-(4) only.

### 2.6 The hard parts, one by one

- **First start in many steps.** `bootstrap`'s first-start path is a walk over abstract transitions:

  | step (`bootstrap.go`) | `WalAbs` | `DataAbs.db` | coupling kept because |
  |---|---|---|---|
  | `TouchDirAll` ×2, `bootstrapSnapshot` | – | – | no abstract change |
  | `wal.Exist`, `wal.Unsaved` | read | – | `none`: any answer; `unsaved`: true, true; `saved`: true, false |
  | `removeBackendDurably` | `none`/`unsaved` | `→ none` | weaker |
  | `wal.Discard` | `→ none` | `none` | `none` with no db |
  | `bootstrapBackend` | `none` | `none → some D₀`, or a leftover pre-Create stage kept | `preCreateStage` |
  | `wal.Create` | `none → unsaved` | – | `unsaved` asks nothing of db |
  | constructors' commits, apply before the first `Save` | `unsaved` | `some D → some D'` | `unsaved` asks nothing of db; `imageFacts` tracks `imageOk D'` |
  | first `Save` (raft loop) | `unsaved → saved σ₀` | – | `imageOk` of the durable db, from `imageFacts` |

  A crash anywhere above the last row gives `absOf = fresh`. `γi`, `γc`, `blank`, `e`, the F0/F0e/FT
  split and the `.first` phases have no counterpart: the first two rows of `couple` replace them.
  What remains genuinely to prove about the code: `bootstrapBackend` and the constructors run correctly
  from a pre-Create stage (H7's G3/G1; `hF0e`'s content), stated as `D₀ ∈ preCreateStage`.
- **WAL plus backend, linked by the consistent index.** Not linked directly. `couple (.saved σ) d` says
  only the snapshot rows; `imageFacts` says each side's relation to the committed log. `catchUpWithBackend`
  is a `saved σ → saved σ'` transition whose spec needs `imageOk D i A` and gives `σ'` at commit `≥ i`.
- **Snapshots.** Own snapshot: a WAL record written after the backend's commit at or above its index
  (the code's order), so `snapRows` holds trivially. Received: `dataStore`'s save-image update
  (`snaps[i] := Di`) before the WAL's record; the recovery rename is `db := snaps[i]`. `BkPh`'s
  `renamed j | open1 j` are private to the data component.
- **Promises to peers before persistence.** Nothing new. `readyEnter` is fired inside the first/next
  `Save`'s update (`unsaved/saved σ → saved σ'`), which is the only place `raftState` moves;
  `readyLeaderMsgs` covers the leader's early `MsgApp`. At a crash `rnDurK_crash` picks
  `readyCrashEnter` or `nodeCrash` from `σ'`. Peers see `sentMsg` only.
- **Leases and time.** Durable: the lease bucket, a function of the applied log, inside `imageOk`; the
  persisted-index floor `pf ≤ idx D` (today's `γpf`) becomes a field of the image. Volatile: expiry. After
  a restart it is "forever" until `Promote` resets it from the clock, so a lease never expires early; the
  cluster-level statement is over grants and revokes in the log plus a per-generation floor
  re-established at `Promote`. Client-held views of one member's lessor (`leaseViewLb`) need a crash
  epoch (`pernode-crash-plan.md` §2.2, open question Q2). This is class work (§4, M6), independent of the
  boot lifecycle. The interim `Hexp` stays until then.

### 2.7 How it composes into `etcd_robust`

Unchanged from today above the facade: `etcd_safe_of_boot` (`EtcdBootC`, `EtcdBootCBad`) →
`robust_of_dist_crash_adequacy_etcdNet` → `RobustWithAssumption etcdEnvAssumption (servers …) (clients …
++ nodeMachines …)`. `EtcdBootC` is `clusterStartDCC` with `Pc i := memberPcD`, whose member obligations
become: (2) at boot, then `NewServer.spec` and `Serve_dist.specCanon` for the WP, and (3) for the crash
wand; the first generation by (1). Stable machines are as in `etcd_safe_nocrash`.

---

## 3. Reuse

**Survives unchanged**
- Raft: the whole API, `rnDurInvK`, `rnDurK_crash_law_holds`, `RestartNode.spec`.
- The file extension and its crash lemmas; `os`' atomic-update specs (`osAUnc`), including the lent
  `TouchDirAll` just finished.
- The WAL's file-level proofs: `walInv`, `walInv_crash`, `walDiskAt_crash_keep`, `Create`/`Open`/
  `ReadAll`/`Repair`/`Discard`/`Unsaved` specs (already atomic updates over `walDirIsI`).
- bbolt and the backend: `BoltCrashDb`, `cmtInvKc`, crash-mode `Open`, `bkImage.KeepB/KeepBc`,
  `memberBackend_law_KeepB/_KeepBc`.
- `etcd_safe_nocrash`'s invariants: `clusterFacts`, `kvInv`, `srvRaftLogInv`, the apply and request
  invariants, the client side, the network. The adequacy bridge, `etcd_safe_of_boot`, `clusterStartDCC`,
  `etcd_start_stable`.
- The image predicates: `srvCrashImageAt`'s protocol rows, `imageRestAt`, `mvccImage`, `srvCIPair`,
  `confRowW`, `wal.crashImageR`. They become `imageOk`/`imageFacts`.
- The proved plain restart contract (`wp_bootstrapCrashContract`) as the guide for the restart walk.

**Survives, moved behind a component boundary** (same lemmas, now private)
- H7's segments: `bootFirstK_existAU`, `_cleanCopy`, `_step5/7/12/13/15_wal`, `bootFirstK_rmAU`,
  `dataKeepF_rmLend`, `srvKeepFirst_blankOff*`, `WalLentDiscard`, `walDirIsI_raiseNamed`,
  `existHalf.law`: the WAL ones are `walStore`'s proofs of `Exist`/`Unsaved`/`Discard`/`Create`; the data
  ones are `dataStore`'s.
- `walNoSaveF0/F1`, `walLentF`, `dataKeepF`, `dataDbRow`, `dbKeepF`, `dbOpenF`, `DirCl`, `DataSub`,
  `dataLeftH`, `dataJsTouchOnly`: the two `…Rep` definitions.
- B4-R's rows and lent forms (`srvFilesLent`, `WalPh`, `BkPh`, `walRowAt`, `renStep`): `walRep (.saved)`
  and `dataRep`'s open/renamed states.
- The proved crash laws F (`n = true`), F0 (`e = false`), FTP, `memberGenS_crash_law_holds`: instances
  of `walStore_crash`/`dataStore_crash` composed.

**Retire**
- `SrvKeepPh`, `SrvKeepKey`, `srvKeyF/R`, `SrvKN` as a cross-component witness, `SrvCustody.gen`'s
  parameters, `srvMemberDir`'s `gen` arms, `bootstrapContractK` and `bootstrap.firstK.law` as text
  theorem A names, `NewServer.arm.law`'s two arms, the F0e/R laws as separate statements, the one-shots
  `γc`, `γi` (and `γw`, `γk`, `γdr` as public names), `memberFirstL ∨ memberRestart`.
- The half-claim custody model at boot (C3).
- For private text: the approval-per-edit rule and the mode-indexed canonical specs. Inside a component,
  a function's canonical spec is the atomic-update one; a plain form is a corollary, not a variant.

---

## 4. Staged plan

Sizes are rough (lines of Lean, mostly moved or adapted), for one lead with helpers.

**M0. Freeze the surface (2-3 days; statements only).**
- Write `MemberDiskApi` as §2.5: the four laws as `abbrev ….law : Prop`, `MemberDur`, `memberProto`,
  `imageOk` as a name for today's rows. Take the spec plan's `diskState`/`disk_crash` text where it fits
  and record the differences in the ledger.
- Realize it **first by today's slot** (`memberKeep := srvKeepInv ∗ tokens`, `memberDisk` := the two
  arms of `srvMemberDir`'s `gen` custody under one existential). Restate theorem A over the four laws.
- *Check:* `etcdBootCOff_holds` compiles with hypotheses (1)-(4) plus `hServe`, and no hypothesis'
  statement unfolds to `SrvKN`, `osNames` or `walDirIsI` (`etc/gen-interface.py` on the API list shows it).
- *De-risks:* that one `NewServer.spec` over `ds : MemberDur` is statable (today's `dsStart` suggests
  yes), and it ends the approval churn at once: everything below is private.

**M1. The WAL component (about a week; ~2-3k lines, mostly moved).**
- `WalAbs`, `walRep`, `isWalStore`, `walStore_crash`; specs of `Exist`, `Unsaved`, `Discard`, `Create`,
  first `Save` over `walAbs`, each derived from the existing spec by one adapter.
- *Check:* the six WAL steps of `bootstrap`'s first start compose with **no** incarnation, `named`,
  clean token or `WalRowSt` in any statement outside the component; G-C1 and G-D2 are proved as
  lemmas of `walRep`.
- *De-risks:* the central claim, that three abstract states suffice, and that atomic updates with the
  crash token nest two deep (component invariant inside the member's). This is the cheapest test of the
  design: if `Discard` or `Create` cannot be given a `walAbs` update, stop and reassess (§5, R1).

**M2. The data-directory component (1-2 weeks; ~4-6k lines, mostly H7's and B4-R's).**
- `DataAbs`, `dataRep`, `dataStore_crash`; specs of `TouchDirAll`/`bootstrapSnapshot`/open-or-create/
  commit/`removeBackendDurably` over `dataAbs`. `bootstrapSnapshot`'s `.lent` proof and the
  `RemoveMatchFile` variant (the coordinator's item (1)) are done here, privately.
- *Check:* as M1, for inodes, `DirCl`, name histories, `γk`, `γo`.
- *Gap found 2026-12-09 (H7/n2os, coordinator ruling): the run-time reopen.* A running member's data store
  needs a phase for a live snapshot install: `applySnapshot` renames the received `.snap.db` over `db`, opens the
  new backend, and the stale backend's `Close` commits after the rename (`srvICF`'s retired arm,
  `crash/KBStep.lean:66-69`). Its crash cases: after the rename, before the old `Close`; after the old `Close`.
  D12′'s "one `γdb` per generation" covers only bootstrap recovery until this lands; the take-back of the stale
  payload is expected to be D12′'s `cmtKc_take` applied in the run phase. Sketch first (Go order at the pin,
  phases, crash cases), then the coordinator.

**M3. First closed result: `etcd_bootonly_robust` (1 week after M1+M2).**
- A one-member machine whose program is `NewServer(cfg)` and return (a ten-line Go example,
  `examples/etcd/bootonly`, or the Lean expression over the translated `NewServer` if no new Go is
  wanted), crashing at any step: `Robust [bootOnly] [] g`, no hypotheses, `#print axioms`.
- It never reaches a `Save`, so every generation is `fresh`: it is exactly `hBK` + `hF0e` + `hNSF`
  end to end, without raft's restart, `Serve`, the network or clients.
- Needs: `memberInv` with the first two rows of `couple`; the member-level walk of §2.6's table;
  `NewServer`'s constructors from a pre-Create stage; (1)-(3) at `fresh`.
- *De-risks:* the whole first-start story, and the facade's laws against a real adequacy instance.

**M4. The restart (2 weeks).**
- `walRep (.saved)` (files/handle), the data component's snapshot states, `couple`'s third row,
  `couple_crash`, `imageCrash`; the restart walk over `Open`/`ReadAll`/`Repair`/`RecordSnapshotDrop`/
  `catchUpWithBackend`/`RecoverSnapshotBackend`, guided by the proved plain contract; `newRaftNode` over
  `RestartNode.spec`'s crash-token update; the running server's crash law by composition of the existing
  ones.
- *Check:* (3) and (4) proved for every `ds`. This discharges `hR` and `hNSC`.

**M5. Theorem A closed for the first class.** (1)-(4) + `hServe` (its own track) into
`etcdBootCOff_holds`; `etcd_robust` restricted to the first class. A one-member deployment with no
workload is an instance and the natural intermediate check.
- *Exit criteria* (#92/#84, 2026-12-09; the prototype's record is `Proof/go_etcd_io/etcd/server/v3/etcdserver/robust/SCAFFOLD.md`):
  - **One canonical `NewServer` spec** (E, #84, approved by Upamanyu). `NewServer.spec` over the components is the
    only spec, and `specCaseComp` is its case form. Every caller uses it: dist, restart(N), auth, leaseN, putgetN,
    txnlinfaultsN, the k8s starts and `etcdstart`'s `Alloc*`. Today's forms (`spec`/`specCase`, `specG`, `specGAt`,
    `specGAtA`, `specR`, `specRAt`, `specC`, `specG_dist`) are deleted or kept only as derived corollaries, and no new
    form goes in between. The caller checklist and any form that cannot move, with its reason, are in `SCAFFOLD.md`.
  - **`specCaseComp` retired** into that spec (F-C1 (ii)).
  - **`compKBRows.law` discharged** by the running server, which keeps the data store's client payload's image facts
    (decision (d)).
- *Decision point: the torn-tail laws* (H7 vse-wo, 2026-12-09; scope `/shared/tmp/zeldovich-coordinator/nomode-n3/logs/h7/vse-wo/scope.md`;
  ledger "hNS H7 vse-wo"). Three open laws about `ValidSnapshotEntries`' torn arm are hypotheses of the scaffold:
  `wal.ValidSnapshotEntries.tornLaw` (`h_tornLaw`, `E/Link.lean`), `tornLawL.law` (`robust/WalRestartVse.lean`) and
  `tornLawF.law` (the fresh store's torn blank WAL). The general WAL write-order strengthening that was to retire all
  three is false of Go and withdrawn (ledger, "Retraction"). Two routes remain, to be decided together for the three:
  - **W-SYNC** (an E decision). The WAL invariant gains "an unsynced snapshot record is the history's last non-zero
    op" (`SaveSnapshot` holds `w.mu` through `sync`/`cut`), and the server gains S-APPLY-NB ("a non-dangling snapshot
    is appended only after a non-blank op is synced"). This keeps `tornLawF`'s index-0 form. It changes the WAL
    invariant, so the **five axiom fingerprints over `walAreaOk`'s invariant move**: `bootstrap.wp_proof_dist`,
    `…One`, `…Restart`, `…Unserved`, `Serve_dist.wp_proof`. That needs E's approval. Estimate: 400-800 lines and an
    invariant change, high risk; plus S-APPLY/S-PRE below for `tornLaw`/`tornLawL`.
  - **The certified form**: `tornLawF` restated as `tornLaw`'s alternatives (scope (e): newest `(0,0)`, or
    `snapSaved γd s.1 ∨ s.1 ≤ γA.m0.1`). No WAL invariant change, and no fingerprint moves from the WAL.
    - Cost: `bootFirstG.haveBackend.law` must then cover the backend recovery branch at a torn blank WAL. Its `Fh`
      gains `snapDirInvB`, `bootRevTake` at `γA.m0.1`, the backend path's rename and syncDir rows,
      `storage.snapOpensOk`, and `Fh1` in recovered shape.
    - It also needs **S6's relaxation**: `recoverSnapshot.specAtM`'s premise `nt = false → beExist = true` fails when
      no backend file exists. Either relax it (`beExist = false` gives `ci = 0`) or add a branch.
    - Estimate: about 300-600 lines on proving-2's side, medium risk.
  - **Either route** needs, for `tornLaw`/`tornLawL`:
    - **S-APPLY**: `walRecvSavedOp`'s `.snap` case owes, when not dangling, `index ≤` the backend's durable index.
      Estimate 300-600 lines, medium risk. **Untested assumption**: the backend's commit spec gives a durable-index
      lower bound at `KV().Commit()` before `SaveSnap` (`server.go:2121-2142`). Check it before committing to this
      route.
    - **S-PRE**: the crash image carries `walRecvSaved` and S-APPLY over `walPreH`'s `H0`, recursing across
      generations through `PreTie`. Estimate 300-800 lines, medium-high risk, coupled to M0-M4's per-member crash
      abstraction.
    - Then `tornLaw` and `tornLawL` are theorems, 150-300 lines each. S-APPLY/S-PRE change `InvWalCrash`'s
      definitions, so the fingerprints over them move as well: list them with `etc/tcb-report.py --check` first.
- *Decision point: `haveErr`* (the open law beside `tornLawF` for `wal.Unsaved`'s error arm, from proving-2's split of
  `bootFirstG.unsaved.law` in MR8). `haveTorn`'s `(false, nil)` half is `bootstrapWALFromSnapshot.wp_tornLentG` (R1,
  landed). The error arm is not torn.
  - It is reachable from a crash in the model (scope (f)). The per-byte crash leaves a frame of an unsynced `Save` with
    its length and `Type` new and its data mixed within a sector, so the reader stops at `crcErr false`/`badRec false`.
    W1 constrains only accepted frames.
  - Go is safe: `ReadAll` meets the same frame and `openWALFromSnapshot` `Fatal`s.
  - The same class covers U1's gap: a CRC-type record after entries with a chain mismatch makes `Unsaved` answer
    `(false, nil)` on a non-torn tail (ledger, "U1's gap").
  - **(a) Decoder determinism**: a persistent per-incarnation "bad stop" token, minted at `Unsaved`'s error, with an
    invariant clause that the incarnation's reader stops at a non-`ErrUnexpectedEOF` error, kept because nothing
    writes the incarnation before `ReadAll`. It holds for any disk contents. It changes the WAL invariant, so the
    five fingerprints above move. Not costed line by line: perhaps 300-1000 lines.
  - **(b) Sector atomicity as a world premise**: a W1-style crash filter in which each 512-byte sector comes back
    all-old or all-new.
    - It needs a Go example in `examples/osfs/semantics/`, evidence on the stock-ext4 configuration, and review.
    - With it, a torn frame always has an all-zero sector chunk, so it reads as `isTornEntry`, hence
      `ErrUnexpectedEOF`, hence `(true, nil)`, and the error arm is unreachable from a crash of a WAL the code wrote.
    - It does not cover an initially corrupt WAL. But `etcd_robust`'s deployment starts every machine on an empty disk
      (`extsInitGlobal`, coordinator 2026-12-09), so **for the robust theorem (b) is a complete discharge**, and
      likely much cheaper than (a).
    - Whether the U1 gap's CRC-record case also falls under (b) needs a check. Its exposed field comes from a torn
      data-length varint, which lies inside one sector with the bytes it exposes.

**M6. The remaining classes.** Widen `imageOk`/`srvModeOk`: compaction progress, auth buckets, lease
bucket and `pf`; the lease view's crash epoch; retire `Hexp` per #89. Start the graceful-restart part
now, in parallel: it does not depend on M0-M5.

- *Deployment constraint (2026-12-09, coordinator; `nonissues/etcd-old-backend-close-swallows-confstate.md`):* a
  live install's old backend `Close` commits through the shared `BackendHooks` and can take a later conf change's
  `ConfState` into the nameless old file, so the new backend's stored `ConfState` lags. `confRowW`
  (`InvCrashImage.lean:161-163`) would then be false at such an image. Today no proof asserts it after a live install
  and the dist deployment issues no membership change. **If `etcd_robust`'s deployment ever admits membership
  changes together with live installs, this blocks it:** weaken `confRowW`'s stored-`ConfState` clause (in the
  run-time commit certificate's proof) or fix the fork first.
**M7. `EtcdBootCBad`** if not yet proved (each program checks the deployment and returns; small).

**Tracks**
- *Pause:* H6 and H8 (`hNSF`, `hNSC`), B4-R's remaining keep-form steps, and any further text added to
  `srvMemberDir`/`bootstrapContractK`/`SrvKN`. They would pay the product again and be restated in M0.
- *Redirect, do not discard:* H7 and hf0e. Their step lemmas are M1's and M2's content. Concretely:
  n4b's WAL steps (5, 6, 8, 12) become M1; n4b's step 7/10 and n2os's steps 1-3 become M2.
  Do not finish `bootstrap.wp_proofFirstK` against `bootstrapContractK`.
- *Continue:* `hServe`; d6's lease floors; the class work of M6; `cluster-writers`; everything on the
  no-crash side's interim axioms (`bootstrap.wp_proof_dist`, `Serve_dist.wp_proof`,
  `NewPeerHandler_dist`), which `etcd_robust` also rests on.

**Why this converges.** (i) After M0 no internal change can reach theorem A, so a gap costs a proof
edit, not a stop. (ii) Each component's lifecycle is a small state machine checked against one rep
invariant; the member's argument is a pure lemma over `WalAbs × DataAbs`. A new crash window lands in
exactly one component. (iii) M1 tests the one uncertain mechanism in a week, on text that already exists.
(iv) Every milestone is a compiled statement, and M3 is a closed theorem.

---

## 5. Risks, and what to check first

- **R1. Nested crash-token updates.** A component's function must commit the caller's `walAbs` update at
  one of its own file-system steps, with both invariants open. H7's stop (a) says `Discard`'s and
  `Create`'s rename updates were made *plain* in N8/N6 rev. 7 "because `osAUnc` gives up `notCrashed`
  before the step" (`Proof/os/SharedAu.lean:133-136`), and rev. 9 changed them. I did not trace whether
  the caller's update can always be opened with the token at the right step. **Check first (M1, day
  one):** prove `wal.Discard` against the `walAbs` spec.
- **R2. Region separation.** The components need disjoint, whole claims. The WAL root is separate. In
  the data directory the claims are per directory inode and the directories may not exist yet; I put all
  of it in one component to avoid a split, at the price of a larger `dataRep`. `osCallPerm` and
  `osSharedInv R` are per root and may be shared with the WAL area (`callKey_of_sameRoot`). **Check:**
  M0's realization shows what `srvKeepAt`'s two rows actually share.
- **R3. `couple (.none)` and `preCreateStage`.** The claim "a leftover `db` with no WAL holds only a
  pre-Create stage" rests on apply starting after `Create` returned, and on bbolt's interrupted `init`
  (`nonissues/bbolt-init-not-crash-safe.md`) being re-initialized or rejected by `Open`. I did not read
  bbolt's `init`. If a leftover can be worse, the code has a bug or `removeBackendDurably` must also run
  when `Exist` is false. **Check:** against `dbStOk`/`dbLeft`'s case list, which already enumerates it.
- **R4. `wal.Unsaved`'s error arm.** On an error the code keeps the WAL and restarts on an empty log.
  Covered executions exclude I/O errors (`FsNoErrAll`), so the arm is refuted; if that assumption is ever
  narrowed, `WalAbs` needs the "kept blank WAL" restart, which H8's notes call `.preImage`.
- **R5. It is the same work re-labelled.** The file-level obligations of `bootstrap` remain. If the
  component adapters turn out as long as the lent contracts, the gain is only (i) of the convergence
  argument. M1 measures this: compare its line count and stop count with H7's WAL steps.
- **R6. The first `Save`.** `unsaved → saved` must establish `imageOk` for the durable backend from
  facts kept during `unsaved`. `rnDurBodyK`'s fresh flag `f` (hF0e S3b) does part of this today; I have
  not checked that it carries over.
- **R7. Migration cost of M0.** Realizing the facade by today's slot needs `srvMemberDir`'s two `gen`
  arms under one statement of `NewServer`; if the one-spec work makes that awkward, M0 can state (4) as
  two lemmas privately and still export one law.
- **R9. `WalAbs.born` is believed, not proved** (found 2026-12-11, raftcrash helper; a defect in our own proof's
  docs). `WalAbs.born` (`robust/Abs.lean:298`, F12 T5) says a `made` state whose synced reads are all blank "Go never
  reaches", but nothing proves it. `walAbsOfHist_born` (`robust/WalReads.lean:100`) has no callers,
  `walFresh_birth` takes no pure fact, and `compWalLife`'s born arm carries `⌜w.born⌝` from whoever builds it. The
  state is reachable in the model: raft's first `Save` can be blank (an empty `HardState` and no entries; the model
  appends `save hsZero []`, Go writes nothing), and a crash keeps any prefix `j ≥ m`, so `made md [blank] 1` is a
  crash image. Proving it from raft needs "raft's first `Save` is non-blank", which is unproved for both the first
  start (`StartNode`) and the join (`RestartNode` on an empty log). The raftcrash branch is sizing the alternative:
  align the abstraction with Go's own rule (an all-blank history is unsaved, and `bootstrap` discards it), so that no
  raft fact is needed. Whichever is chosen, the robust store's `compWalLife` and `walAbsCrash_pending`'s third arm
  need the same decision.
- **R8. Not on this path but on the theorem's:** D4b's issue record (the statement's header says the
  crash statement is not provable over the extension before it), the interim axioms listed above, and
  the peer transport placeholder (`peerRequests := True`).

**Considered and not recommended:** extending the file extension's ghost state so that thread-held
claims are crash-safe (a protocol on a claim's history checked at each syscall, read back from
`crashRest`). It would remove lent specs for directory operations, but it changes every `os` spec's text,
does not cover file contents, and the lent `os` layer is already written. Finishing H7 as specified:
likely feasible in days, but it leaves (C1)-(C5) in place for `hF0e`, `hR`, `hNSF`, `hNSC` and every
later class.

---

## 6. For the user, plainly

- The protocol-level reasoning does not peek at files; that part of the design is sound and proved for
  raft.
- The single-node crash argument has no abstraction between files and the member. It is written as one
  invariant over all files with a phase, and bootstrap's crash windows are enumerated in it. That is the
  cause of the cases, and it will recur for each remaining law.
- The abstract state after a crash is: `fresh`, or an image (raft's durable state, the WAL's records, a
  backend that holds a committed prefix). Below it: a WAL that is `none | unsaved | saved σ` and a data
  directory that is `db : Option Data` plus received images. A crash maps these by two small relations
  and one pure lemma re-establishes the coupling.
- Two to three days make theorem A independent of the internals; one week tests the WAL component; about
  three weeks give a closed one-member boot-crash theorem.

## 7. Not verified

- Nothing was compiled; no statement above has been type-checked. Lean shapes are designs.
- R1's mechanism (why N8's updates were plain, whether rev. 9 fixes nesting in general).
- bbolt's `init` and commit fsync order; the snapshot receiver's durability; whether `TouchDirAll`
  fsyncs parents at the pin (the two sources I read disagree: the AbsDisk header says the fork does,
  the code survey saw none in `bootstrap`).
- How far B4-R's keep-form restart is (R18+ steps exist; I did not measure what is left), and so the
  true cost of redirecting it.
- The go sources were read at `d60ae0595`; `origin/lean` pins a later commit said not to touch
  bootstrap, the WAL or the raft loop.
- Whether `EtcdBootCBad` is proved; the current axiom list of `etcd_safe_nocrash` (taken from the
  collection baseline: it includes the interim `bootstrap.wp_proof_dist` and `Serve_dist.wp_proof`).
- The estimate sizes. They assume the moved lemmas keep their proofs.
