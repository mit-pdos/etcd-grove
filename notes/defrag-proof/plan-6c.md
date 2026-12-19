# Row 6, stage 6c: the cell's slot `Tn`, `srvDfIn` widened, codex-1's run permit `P` (design only, 2026-12-19)

Read-only pass. Nothing in the repository was edited, built or pushed. Worktree
`/home/ubuntu/.claude-B/jobs/ca522f3a/tmp/defragproof/c6`, branch `defrag-6c/2026-12-19` at `eac7befca8b` (= 6b-2's tip; it
contains codex-1's `codex1-disk/2026-12-18` tip `94b246d8328`, so "the branch" and "codex-1 latest" agree on every m1 line
cited below). Read-only helper scripts: `scripts/row6c/m1grep6c.sh`, `m1show6c*.sh`, `m1lines6c.sh`.

## 0. The interface between the server's cell and codex-1's m1 adapters (#98 7859886926)

Paths: `etcdserver/` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/`, `m1/` and `skel/` =
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/{m1,skel}/`, `backend/` = `Proof/.../storage/backend/`.
Lines at `eac7befca8b`. "PROPOSED" = not written yet.

**Ownership (6d).** codex-1: `m1/DataBornSel`, `m1/DataBornSync`, `m1/FreshShareSel`, `m1/DataUSnapLend` (and the permit
files `m1/DataBornPermit*`, `skel/WalPinF`, the WAL pair). Server lead: the cell (`etcdserver/SrvDfCell.lean`,
`InvApplier`'s `srvDfIn`/`bemuP`) and the server producers (`NewServer*`, `SnapApplyWalk*`, `Cleanup`).

**Rule for the boundary.** The server package never names an m1 definition: `InvApplier`/`SrvDfCell` cannot import m1
(m1 imports them). Every m1 resource enters the cell as an abstract `IProp` (the slot `Tn`, the permit `P`), instantiated
by m1. The server's own ghost names (`γs`, the `γbe` quarter) never leave the cell.

### 0.1 What exists today

| item | definition (exact) | where |
|---|---|---|
| codex-1's ticket | `tmpCell L sd := ∃ R q qc J γ, osInv ∗ osSharedInv R ∗ osPathS R sd (own q) J ∗ osCallPerm (callKey R sd) qc ∗ inv defragTmpN (tmpRow L J γ) ∗ ghostVar γ ½ (none : Option (GoString × NamesH))` | `etcdserver/SnapDirTmp.lean:368` |
| the names' crash home | `tmpRow L J γ := ∃ st, ghostVar γ ½ st ∗ tmpContents L J st`; `tmpContents none = ∃ h, snapPart L J (.only defragTmpList) 1 h`, `some (b,h)` = half of `b`'s claim + the rest | `SnapDirTmp.lean:190–198` |
| the gate | `tmpGate L J γl γ := dghostVar γl ½ false ∨ dghostVar γl □ true ∗ tmpRow L J γ` | `SnapDirTmp.lean:291` |
| the publication | `tmpPublish L sd J γl` (consumes the prefix's half `γl ½ false` and the pinned names, gives `γl □ true ∗ tmpCell L sd ∗` the rest) | `SnapDirTmp.lean:376`; `= snapDirPublish … (tmpCell L sd)` by `snapDirPublish_tmp` (`SnapDirKeepR.lean:132`) |
| the prefix's end | `theorem snapDirPre_open … (C) … : snapDirPre sd γd img Rm C ⊢ \|={E}=> snapDirInvH sd γd img Rm ∗ C` | `rafthttp/Net.lean:513` (trusted text, approved in 6b-2) |
| marker `γl` | `snapDirOpen γl := dghostVar γl DFrac.discard true`; `snapDirPre` holds `dghostVar γl ½ false`, the gate the other half | `Net.lean:260`, `:391`; `snapDirOpen_excl` `:463` |
| the boxed reader | `snapDirKeepR … := ∃ γk γl γh, inv snapDirN (snapDirInvK …) ∗ token γk ∗ □ (snapDirOpen γl -∗ snapCrash.tmpAccess L sd)`; m1 stores it in `dirHB` | `etcdserver/SnapDirKeepR.lean:38`; `m1/DataBorn.lean:977` |
| plain names | `snap.defragTmpOwn sd := onFs (∃ R q qc J h n, osInv ∗ osSharedInv R ∗ osPathS R sd (own q) J ∗ osCallPerm (callKey R sd) qc ∗ osNames J (.only defragTmpList) 1 h ∗ osCommitLb n ∗ ⌜no name a dir in a crash cut⌝ ∗ ⌜len ≤ 255⌝)` | `api/snap/Defs.lean:252` (trusted, approved) |
| names → gate (crash first start) | `defragTmpOwn_cell L sd ne E : defragTmpOwn sd ⊢ \|={E}=> □ tmpAccess L sd ∗ tmpCell L sd` | `SnapDirKeepR.lean:188` |
| what the backend takes | `dfgDir path j h := onFs (∃ R d bn qd qr, ⌜path = child d bn ∧ NameOk bn⌝ ∗ osInv ∗ osSharedInv R ∗ osPathS R d (own qd) j ∗ osCallPerm (callKey R d) qr ∗ tmpNames j [] 1 h)` | `backend/DefragTmp.lean:79` |
| the lend | `dfLend γ md path L := □ (dfKey γ -∗ L -∗ £1 ={⊤}=∗ ∃ J j h, dfPathC γ md path J ∗ dfgDir path j h ∗ (dfPathOut γ md path J -∗ (∃ h', dfgDir path j h') -∗ £1 ={⊤}=∗ dfKey γ ∗ L))` | `backend/DefragOk.lean:71` |
| permit | `runPermPartB γf q a := ∃ p, ⌜pinAtF γf p⌝ ∗ ghostVar (gqOf p) q a`; `runPermitB γf := runPermPartB γf 1 none`; `runIdleB γf := runPermPartB γf ½ none`; `runReceiptB γf a := runPermPartB γf ½ (some a)` | `m1/DataBornPermitCore.lean:26,29,31`; `m1/DataBornPermit.lean:21` |
| permit laws | `alloc_gnAtB_permit` (Core:44); `runPermitB_split`/`_join` (Permit:27/36); `runIdleB_exclude` (:45); `runDbWindowB` (:150) with `_free` (:176: `runIdleB ∗ window ⊢ runPermitB ∗ settled parts`), `_settle` (:195: `runPermitB ∗ parts ⊢ runIdleB ∗ window`), `_rename` (:210: `runPermitB ∗ …  ==∗ window(pending) ∗ runReceiptB`), `_sync` (:227: `window ∗ runReceiptB ∗ nameAtFQJD … ==∗ runIdleB ∗ …`), `runPendingB_exclude` (:98: `runPermitB ∗ runPendingB ⊢ False`) | |
| WAL pair | `PreDB L γd := ∃ γf g, bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataTokB L g ∗ (walPinPend γf ∗ runPermitB γf) ∗ ∃ w0, walBootPin γf w0 ∗ ⌜…⌝`; `walPinPend γf := ∃ γp, ⌜pinAtF γf γp⌝ ∗ dghostVar γp 1 none` | `m1/DataBornFreshUI.lean:200`; `skel/WalPinF.lean:73` |

**Today nothing crosses.** The three adapters drop the ticket: `snapDirPre_open … with ⟨#Hdir, -⟩` at
`m1/DataBornSel.lean:909–912`, `m1/DataBornSync.lean:171–174`, `m1/FreshShareSel.lean:137–140`. `m1/DataUSnapLend.lean:923`
uses `snap.defragTmpOwn_access` (`SnapDirKeepR.lean:252`), which drops `defragTmpOwn_cell`'s ticket (`⟨#Ha, -⟩`). The
permit is dropped at `m1/WalP1Alloc.lean:109` (`⟨Hpend, -⟩`); `runIdleB`/`runDbWindowB` have no user outside
`DataBornPermit*`. The crash cell is `srvDfOff` (the `γbe` quarter only).

### 0.2 Server cell → adapter (what the cell gives m1)

1. **At a lend (crash mode, 6d), the permit `P`** out of the cell's free state, to the crash hook. m1 instantiates
   `P := runIdleB γf`; the hook joins it with the member's half (`runDbWindowB_free`), starts the pending rename
   (`runDbWindowB_rename` → `runReceiptB` to the hook's continuation). PROPOSED cell side (6c, below): the free state holds
   `P`; `srvDfCell_lend` hands `P` out with the pieces through a caller-chosen conversion (§2.4, `hTo`/`hFrom`).
2. **At a lend, the slot `Tn`** converted to `dfgDir path j h`. Plain: `Tn := snap.defragTmpOwn sd`. Crash: PROPOSED
   `Tn := tmpCell (atCtxD L) sd`; its conversion to the backend's crash-mode temp names (the gate's `some (b,h)` state)
   is codex-1's law, PROPOSED name `tmpCell_lend` (statement to agree in 6d; the backend's crash `dfgDir` form is not
   written).
3. **At a snapshot rename (writer), the permit `P`**: the writing state leaves `P` with the writer, which joins it with
   the member's half for `runPendingB_exclude`. PROPOSED (6d).
4. Never crossing: `γs` (cell-internal), the `γbe` quarter, `srvBeDf`, the path claim `bPathQ` (backend ↔ cell only).

### 0.3 Adapter → server cell (what the cell expects back)

1. **The ticket.** PROPOSED change to the three adapters (codex-1's files): `snapDirPre_open … with ⟨#Hdir, HC⟩` and
   return `tmpCell (atCtxD L) (config.snapDirOf c.dd)` in the post, so the restart producer (6d, mine) puts it in the cell's
   slot. For `DataUSnapLend:923`, PROPOSED `snap.defragTmpOwn_accessT` (mine, `SnapDirKeepR.lean`): `defragTmpOwn sd ⊢
   |={E}=> □ tmpAccess … ∗ tmpCellOn sd` (the ticket kept, over `onFs`), used in place of `defragTmpOwn_access`.
2. **The permit half.** PROPOSED (codex-1): `WalP1Alloc:109` keeps `runPermitB γf`, and the member's settle
   (`runDbWindowB_settle`) at the open/handover returns `runIdleB γf` to the server producer, for the cell's `P`. The WAL pin
   `walPinPend γf` stays with the WAL; the cell never sees it.
3. **At the return of a lend:** the member gives back `runIdleB γf` (`runDbWindowB_sync`) and the names as the crash slot's
   form (`tmpCell`, `ghostVar γ ½ none`, the gate back at `none`).
4. **At stop (6d):** plain only: the cell gives `snap.defragTmpOwn sd` back to the stop slot (`srvStop.imagePart`); crash: the
   ticket and `P` are dropped (the gate keeps the names; affine).

### 0.4 Open points to agree before either side crosses

- (I1) The crash slot is `tmpCell` (a ticket), not the names; the plain slot is the names. So `Tn` stays a parameter of
  `srvDfCell`, fixed per arm of `srvDfIn` (plain arm: `defragTmpOwn sd`; crash arm: abstract, m1's).
- (I2) `P` is existential in `srvDfIn` (`∃ P : IProp GF`), never named by the server. The crash arm's lend needs the hook to
  use `P`; that knowledge must ride in the cell with `P` (PROPOSED: the crash arm stores `P` together with a persistent
  `□ (P ∗ bPathQ … ½ J -∗ dfPathC γ md path J)`-style builder, written by m1). Agree in 6d.
- (I3) The no-directory facts (`snapNamesSafe`, `SnapDirTmp.lean:89`) after a defragmentation: the plain return needs them
  (finding F1, §2.6); the crash `tmpRow` needs them for every state too. One fact form for both.

## 1. Findings that shape 6c

- **F1. The plain slot cannot be refilled from what the backend returns.** `dfLend`'s return gives `∃ h', dfgDir path j h'`,
  which has no `osCommitLb` and no no-directory fact. `snap.defragTmpOwn` (trusted) needs both at the new history, and the
  plain stop must give exactly it to `bootstrapRestartContract`'s graceful arm. `createDefragTmpDB.spec`'s error arm gives
  `tmpNames j [] 1 h'` at an unknown `h'` (`Spec/.../backend__createDefragTmpDB.lean:99`), so nothing in the chain keeps
  the fact today. The length fact is free (`defragTmp_props`); the no-directory one is not. Fix (untrusted, backend):
  `dfgDir` carries `∃ n, osCommitLb n ∗ ⌜tmpSafe j h n⌝` (§2.6). **Risk:** if `os.CreateTemp`'s spec does not say its
  entries are file creations, this needs a stronger `CreateTemp` spec (Perennial, `notes/perennial-changes.md`).
- **F2. Module order.** `srvDfIn` is in `InvApplier`, `srvDfCell` in `SrvDfCell`, which imports `InvApplier`. Widening
  `srvDfIn` needs `srvBeDf`/`srvDfBody`/`srvDfCell` moved into `InvApplier` (before `srvDfIn`), with `InvApplier` importing
  `backend.DefragOk` and `api.snap.Defs` (mine; the lemmas stay in `SrvDfCell`).
- **F3. Widening `srvDfIn` breaks the swap lemmas' statements unless the writer path lands with it.** `srv_be_swapRead` /
  `srv_be_swap` (`SnapApply.lean:126`ff) open the cell and close it at the new backend in one step. In an open arm's free
  state they would have to produce the new backend's `srvBeDf d'` and path claim, which their inputs do not contain. They
  are called by `SnapApplyWalk.lean:1306` (plain, mine), `SnapApplyWalkCrash.lean:1254` (mine) and
  **`m1/WriterIncomingWalkCoreLinked.lean:1170`** (`srv_be_swapRead`, codex-1's crash consumer). A crash caller cannot
  refute the open arm from its inputs either. So the widening needs either (a) the plain install writer (6d's "feed on
  snapshot install") in the same landing plus a crash-arm witness the crash callers can produce, or (b) a new swap lemma
  for plain and a one-argument change at `m1/WriterIncomingWalkCoreLinked.lean:1170`. See D1.
- **F4. `srvDfIn` is trusted text.** `bemuP` holds it; `bemuP` is reached by `etcd_dist.Serve_dist.wp_proof` (POS, via
  `Serve_dist.spec → callerSupplied → memberUpL → srvRunPool`/`srvVerPool → isThreadPoolL → inv → poolInvL →
  srvBemuReader(At) → ownRWMutex → bemuP`, `scripts/walk6b1.out:221–223`) and `EtcdServer.monitorStorageVersion.implOk`
  (neg, via `implSpec → srvSVRes → srvBemuReaderAt → bemuP`, `walk6b1.out:49`; plan §6.8). No other of the 178 walked
  axioms reaches `bemuP`. Note: the walker stops at the first seed it meets, and 6b-1's seeds contained `bemuP`, so
  `srvDfIn` itself never showed. Every definition the new `srvDfIn` names becomes reached by these two axioms.

## 2. The design

### 2.1 The slot's states (`srvDfBody`; four states as 6b-1, `P` added to free)

- **free:** `srvBeDf d path ∗ γs 1 false ∗ (∃ J, bPathQ d.γB.db path 1 J) ∗ Tn ∗ P`
- **lent:** `srvBeDf d path ∗ γs ½ true ∗ dfKey d.γB ∗ s.be ↦{rfrac/2} d.be` (unchanged; `Tn` and `P` are with the lender)
- **writing:** `γs ½ false ∗ ∃ v, s.be ↦ v` (unchanged; the writer holds `Tn`, `P` and the old pieces)
- **closed:** `γlv □ true` (unchanged)

### 2.2 Exact new text (mine; `InvApplier.lean`, moved from `SrvDfCell.lean`; F2)

```lean
def srvBeDf (d : mvcc.KBReal) (path : GoString) : IProp GF := …   -- unchanged text, moved

def srvDfBody (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn P : IProp GF) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
    ((srvBeDf d path ∗ dghostVar γs (DFrac.own 1) false ∗ (∃ J : Fs.Ino, backend.bPathQ d.γB.db path 1 J) ∗ Tn ∗ P) ∨
     (srvBeDf d path ∗ dghostVar γs (DFrac.own (1 : Qp).half) true ∗ backend.dfKey d.γB ∗
        srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be) ∨
     (dghostVar γs (DFrac.own (1 : Qp).half) false ∗ ∃ v : GoInterface, srvBeAddr s ↦ v) ∨
     dghostVar γlv DFrac.discard true))

def srvDfCell (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn P : IProp GF) : IProp GF :=
  inv srvDfN (srvDfBody s γbe γlv γs path Tn P)
```

### 2.3 `srvDfIn` (trusted; exact old and new text)

Old (`InvApplier.lean:1026`):
```lean
def srvDfIn (_s : Loc) (γbe _γlv : GName) : IProp GF := srvDfOff γbe
```
New:
```lean
/-- … the closed-to-defragmentation cell (`srvDfOff`: crash mode until 6d, and any server before its producer opens it),
or the plain cell at the snapshot directory `sd` and the backend's file `path` in it: its temporary names
(`snap.defragTmpOwn sd`) in the slot and a permit `P` the server does not name (the member's half, `runIdleB`, in crash
mode; `emp` in plain mode). -/
def srvDfIn (s : Loc) (γbe γlv : GName) : IProp GF :=
  iprop(srvDfOff γbe ∨ ∃ (sd : GoString) (γs : GName) (P : IProp GF),
    srvDfCell s γbe γlv γs (child sd go!"db") (snap.defragTmpOwn sd) P)
```
(`path` is fixed to `child sd "db"`, the backend's file in the snapshot directory, `config.backendPath`'s shape, so the
lend's `dfgDir` directory is `sd`; check the existing lemma relating `config.snapDirOf dd` and the backend path before
writing.) `srvDfIn_alloc` keeps its statement (left arm), so none of the seven `NewServer*` callers changes.

**Polarity and producer.** Both axioms see `srvDfIn` only inside `bemuP`, a lock invariant inside `sync.ownRWMutex`.
- `Serve_dist.wp_proof`: `memberUpL` is caller-supplied (the axiom consumes it); the positive walk hit is inside the thread
  pools' invariants, which the proved `NewServer`/`Serve` allocate. The axiom produces no `bemuP`; Serve_dist's clients
  never reach `bemu`. Producer of every `srvDfIn`: `NewServer*`'s proof (`srvDfIn_alloc`, left arm) and, from 6d, the plain
  producers (right arm, from bootstrap's backend and the carved names). The right arm's free state asks for exactly the
  resources the plain server holds after `snapDirOwn_carve` (the names) and bootstrap (the path claim, `srvBeDf`).
- `monitorStorageVersion.implOk`: neg (pre), mixed inside `ownRWMutex`; the monitor's code takes `RLock` and returns what it
  got. It reads nothing of the cell. Consumes; no producer obligation.
- The existential `P` adds no claim: whoever opens the cell gets an unknown `P` and must return it.

Definitions that become reached by the two axioms (all trusted once the widening lands): `srvDfCell`, `srvDfBody`,
`srvBeDf` (and through it `backend.isBackendS`, `cmtInvMH`, `bModeTag`, `defragKeysOk`, `bFile`, most already reached
by the bootstrap axioms), `backend.bPathQ`, `backend.dfKey`, `snap.defragTmpOwn` (already trusted, approved 6b-2),
`dghostVar`. **`dfgDir`, `tmpNames`, `dfLend` are not named** by the new `srvDfIn`, so F1's `dfgDir` change stays untrusted.

### 2.4 The lend (mine, `SrvDfCell.lean`, untrusted)

`srvDfCell_lend` generalized from 6b-1's two `Tn` laws to one pair over the free state's movable pieces, so the crash
arm (6d) can route `P` to the hook:
```lean
theorem srvDfCell_lend (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn P : IProp GF)
    (md : backend.BMode HasLC.hasLC GF) (Back : Fs.Ino → Fs.Ino → IProp GF)
    (hTo : ∀ J, Tn ∗ P ∗ backend.bPathQ … path 1 J ⊢ |={⊤ ∖ ↑srvDfN}=> ∃ j h,
              backend.dfPathC d.γB md path J ∗ backend.dfgDir path j h ∗ Back J j)
    (hFrom : ∀ J j h', Back J j ∗ backend.dfPathOut d.γB md path J ∗ backend.dfgDir path j h' ⊢
              |={⊤ ∖ ↑srvDfN}=> Tn ∗ P ∗ ∃ J', backend.bPathQ … path 1 J')
    (d : mvcc.KBReal) (qg ql : Qp) :
    srvDfCell s γbe γlv γs path Tn P ⊢ backend.dfLend d.γB md path L
```
(`L` as 6b-1's.) Plain: `md := .plain`, `Back J j := P ∗ (the persistent part of defragTmpOwn: osInv, osSharedInv R, the
lower commit bound)`, `hTo` by unfolding `defragTmpOwn` into `dfgDir` (path and call shares whole; `(only l).diff [] = only
l`), `hFrom` needs F1. 6b-1's `srvDfCell_lend` becomes the instance (statement kept as a corollary).

### 2.5 The writers (mine, untrusted)

Two laws in `SrvDfCell.lean`, used by the plain install writer and `Cleanup` (6d, or 6c under D1(a)):
```lean
theorem srvDfCell_writeBegin … :   -- under Lock: s.be whole (bemuP 1's half + srvBeOwn's half), γlv ½ false
  srvDfCell s γbe γlv γs path Tn P ∗ dghostVar γbe (own qg) (bkKey d) ∗ dghostVar γlv (own ql) false ∗
    srvBeAddr s ↦ srvBeIface d.be ∗ £ 1 ={⊤}=∗
  srvBeAddr s ↦ srvBeIface d.be ∗ dghostVar γbe … ∗ dghostVar γlv … ∗ dghostVar γs ½ false ∗
    srvBeDf d path ∗ (∃ J, bPathQ d.γB.db path 1 J) ∗ Tn ∗ P ∗
    (∀ v, srvBeAddr s ↦ v -∗ |={⊤}=> srvDfW s γs)           -- deposit the field while the swap runs
theorem srvDfCell_writeEnd … :      -- after the swap, at the new backend d'
  srvDfCell … ∗ srvDfW s γs ∗ dghostVar γs ½ false ∗ srvBeDf d' path ∗ (∃ J, bPathQ d'.γB.db path 1 J) ∗ Tn ∗ P ∗ £1
    ={⊤}=∗ ∃ v, srvBeAddr s ↦ v
```
Refutations as 6b-1: lent by `s.be` over 1, writing by `γs` (the writer's own `true`/`false`), closed by `γlv`. `Cleanup`:
`writeBegin`, then leave the closed state with the live flag's flip (the old pieces to `backend.Close`'s `bPath` join; `Tn`
and `P` to the stop slot / dropped). The quarter of `γbe` stays in the invariant throughout; the swap's ¼+¼+¼+¼ gathering
is done by opening the same invariant in the writing state (it holds no `γbe` restriction beyond the quarter).

### 2.6 F1's fix (backend, untrusted; PROPOSED)

```lean
/-- No temporary name of `j` is a directory in any crash cut keeping the entries below `n`. -/
def tmpSafe (j : Ino) (h : NamesH) (n : Nat) : Prop :=
  ∀ b ∈ defragTmpList, ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J', h.valAfter j K b ≠ some (.dir J')

def dfgDir (path : GoString) (j : Ino) (h : NamesH) : IProp GF :=
  onFs iprop(∃ (R : Roots) (d bn : GoString) (qd qr : Qp) (n : Nat), ⌜path = child d bn ∧ NameOk bn ∧ tmpSafe j h n⌝ ∗
    osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qr ∗ tmpNames j [] 1 h ∗
    osCommitLb n)
```
`createDefragTmpDB.spec` and the `defrag*` specs keep `tmpSafe` (create: a file entry; finish: a rename away; error: a
`Remove`). Unify with codex-1's `snapNamesSafe` (`SnapDirTmp.lean:89`, which lives above the backend; `tmpSafe` would be
the backend-level fact it restricts to): I3.

## 3. Decision D1 (needed before editing)

`srvDfIn`'s widening cannot land alone (F3). Options:
- **(a) Recommended: the widening lands with the plain install writer (6d's "feed on snapshot install") and a crash-arm
  witness.** 6c then lands only untrusted text: F2's move, `P` in the free state, the generalized lend (§2.4), the writer
  laws (§2.5), F1's backend fix. The trusted widening (§2.3, text above) is approved now and applied in 6d together with
  its producers and the plain walk; the swap lemmas get a plain sibling `srv_be_swapDf` and the crash callers a persistent
  witness `srvDfOffW γbe` from crash `NewServer*` (mine), threaded to `SnapApplyWalkCrash` and to
  `m1/WriterIncomingWalkCoreLinked.lean:1170` (one call: the witness as an extra argument, from the crash server's facts;
  codex-1's file, to agree).
- **(b) Widen in 6c as briefed.** Then 6c also takes the plain install writer (SnapApplyWalk's swap through
  `writeBegin`/`writeEnd`, the path claim out of `srvSnapResM`: plan B5/B6's ripple through the plain walk, `applyAll`,
  `run`, `StopShutdown`), i.e. most of 6d's install producer, and the same codex-1 line.
- (c) Rejected: a fifth "parked" state the old swap could fall into. A lender cannot refute it, so `Defragment` becomes
  unprovable.

## 4. File boundary

| file | owner | 6c (D1 a) | 6c (D1 b) |
|---|---|---|---|
| `etcdserver/InvApplier.lean` | mine | move `srvBeDf`/`srvDfBody`/`srvDfCell` (+`P`), imports | + `srvDfIn` widened (trusted) |
| `etcdserver/SrvDfCell.lean` | mine | lend generalized, `writeBegin`/`writeEnd`, plain `Tn` laws | same |
| `backend/DefragTmp.lean`, `backend__createDefragTmpDB.lean`, `backend__defragBlocking.lean`, `backend__defragNonBlocking.lean`, their `Spec/` files | mine | F1 (`tmpSafe` in `dfgDir`) | same |
| `etcdserver/SnapApply.lean`, `SnapApplyWalk.lean`, `SnapApplyDefs.lean`, `SrvStore.lean`, `EtcdServer__Cleanup.lean`, `SnapApplyWalkCrash.lean` | mine | — | swap sibling, writer path, crash witness |
| `etcdserver/SnapDirKeepR.lean` | mine (6b-2's) | — (6d: `defragTmpOwn_accessT`) | — |
| `m1/WriterIncomingWalkCoreLinked.lean:1170` | codex-1 | untouched | one call: `srv_be_swapRead` gets the crash witness (or a renamed lemma); ask first |
| `m1/DataBornSel:909–912`, `DataBornSync:171–174`, `FreshShareSel:137–140`, `DataUSnapLend:923`, `WalP1Alloc:109`, `DataBornPermit*` | codex-1 | untouched | untouched (their changes are 6d, §0.3) |
| the six crash `NewServer*` | mine (6b-1 touched them) | untouched (`srvDfIn_alloc` unchanged) | + witness out of `srvDfIn_alloc` if (b) |

## 5. Fingerprints

- D1(a), 6c: **none move.** Nothing an axiom reaches changes: `srvDfIn` keeps its text; `srvDfCell`/`srvDfBody`/`srvBeDf`
  are reached by no axiom until named by `srvDfIn`; `dfgDir`/`tmpNames`/`dfLend` are reached only through proved specs
  (`Defrag.spec`, `defrag*`). To confirm: the walk below with those seeds should report 0 hits.
- At the widening (6d under (a), 6c under (b)): **2 CHANGED**, `etcd_dist.Serve_dist.wp_proof` and
  `EtcdServer.monitorStorageVersion.implOk`; no NEW/GONE; `axdiff`: no axiom text changes.

**The walk (VM; not run).** `scripts/mk_walk6c.py` from `mk_walk6b1.py` with seeds `srvDfIn`, `srvDfCell`, `srvDfBody`,
`srvBeDf`, `srvDfOff`, `backend.dfgDir`, `backend.tmpNames`, `backend.dfLend` (no `bemuP`, so the walk descends into it),
writing `c6/zz_scratch_walk6c.lean`; after the VM build of the branch, `vmlake lake env lean zz_scratch_walk6c.lean >
scripts/row6c/walk6c.out` (as `b62/walk6b2.out` was made). Run it on the built text of each landing, with
`etc/tcb-report.py --check` and `scripts/axdiff.py`.

## 6. Order and size

1. F2 move + `P` in the free state (`InvApplier`, `SrvDfCell`): ~60 lines. Build `SrvDfCell`'s importers (few: nothing
   uses `srvDfCell` yet).
2. Generalized lend + plain `Tn` laws (`hTo` now, `hFrom` after 3): ~120.
3. F1 in the backend: ~200–450 (risk: `CreateTemp`'s spec; check it first, before any other edit).
4. `writeBegin`/`writeEnd`: ~150.
5. Gates, walk (0 hits expected), ledger entry first (before 1), plan "as built", STATUS.

D1(a): **~550–800 lines, no trusted text, no codex-1 file.** D1(b) adds the widening, the swap sibling, the plain install
writer and the B5/B6 ripple (~700–1,200 more) and one codex-1 line.

## 7. As built (2026-12-19, D1(a))

- **`os.CreateTemp` (F1's risk): no Perennial gap.** `os.CreateTemp.spec` (this repository's, proved) said nothing of the
  claim's crash cuts; `specCreateExclS`'s `crOut` (also ours) logs each attempt's create of a regular file, so the fact is
  provable here. New pure `os.namesNoDir j N h n` (`Spec/os/CreateTemp.lean`: no name of `N` a directory after any crash
  keeping the entries below `n`); `CreateTemp.spec`'s and `os.wp_openExclIn`'s posts gain `∀ n, namesNoDir h n →
  namesNoDir h' n` (`os.namesNoDir_attempt`, `os.valAfter_log_or`); `createDefragTmpDB.spec`'s post carries it to the
  returned claims (both arms).
- **The cell** (`SrvDfCell.lean`, definitions not moved: F2 is needed only by the widening): `P` in the free state;
  `srvDfCell_lend` over a caller's conversion (`md`, `Back`, `hTo`/`hFrom` at `⊤ ∖ srvDfN`), `srvDfCell_lend_plain` (6b-1's
  statement); writer laws `srvDfCell_writeBegin` (free → writing, `s.be` whole deposited, the free pieces out at the
  cell's backend `d1`, `bkKey d1 = bkKey d`), `srvDfCell_writeEnd` (writing → free at `d'`, `γbe` moved with the writer's
  `q`, `q + ¼ = 1`, `s.be` out for the store), `srvDfCell_writeClose` (writing → closed, `γlv` flipped and discarded).
  §2.5's `srvDfW` deposit wand is not needed: the writer stores after `writeEnd` (still under `Lock`).
- **`dfgDir` NOT changed (F1's rest, to 6d).** Every producer of a returned `dfgDir` must keep the fact; on
  `defragBlocking`/`defragNonBlocking`'s success and cleanup paths the temporary name comes back through `finishDefrag`
  (`os.Rename`'s `fileFreeQ src`, from `nameAtFQ`) or `cleanupTmpDB` (`os.RemoveAll.specFileS`, post only `EntsSub`), whose
  predicates hide the name's history, so the fact cannot be stated across them without changing `os.Rename.spec`/
  `RenStep`, `finishDefrag.spec`, `cleanupTmpDB.spec` and `RemoveAll.specFileS` (some possibly reached by axioms: walk
  them first). Options for 6d: (i) a pure transfer in those posts with the source history exposed; (ii) `finishDefrag`
  keeps a share of the name's claim across the rename (`renStep`'s `s1`), so the caller sees the history; (iii) the
  directory sync after the rename (`finishDefrag` fsyncs the directory) gives an `osCommitLb` past every entry of the
  name, and `HistCoh` with `cur = none` gives the fact; needs `finishDefrag`'s post to expose it.
