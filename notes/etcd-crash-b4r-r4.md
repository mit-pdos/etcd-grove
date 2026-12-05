# B4-R R4, phase 1: blocker A (`srvFilesLent` with `notCrashed` and a later), 2026-12-05

Branch `b4r-r4/2026-12-05`, off `b4r-lean/2026-12-05` (`7fe545aaa9`). This answers item A of our v2 review
(#50 7430584424). It is a prototype and the decision point for R4. No trusted text, no axiom, no linked `sorry`.

## The decision

- **`srvFilesLent`'s opening takes `notCrashed` and gives it back.** It gives the timeless rows `RowsT o` now,
  and the persistent rows `RowsP o` under a later. It is generic in the phase type `Ph` (`[LE Ph]`) and in the
  witness `Wt : Ph → IProp`.
- **The witness must be generic.** v2's `ghost_var γp ½ o` alone is enough for the graceful instance, but not for
  the keep slot. The slot's body is `∃ ph, srvKeepPh γph ½ ph ∗ srvKeepAt … ph`. Only code's half of the slot's
  phase pins `ph` to the `.restart false _` arm that holds the rows. So the slot's witness is
  `srvKeepPh γph ½ (phOf o) ∗ ghostVar γp ½ o`, and the slot's phase steps with the rows' phase.
- **The callee updates need crash-aware (`…Nc`) forms**, in bbolt's `ncAU` shape (K-8c): `notCrashed -∗
  AU <{α}> @ M, ∅ <{β, COMM notCrashed ∗ Q}>`. A plain `AU` hands its accessor no `notCrashed`, and no opening of
  `inv (P ∨ crashed ∗ Q)` works without it. Code holds no other token that could stand in for it.
  - **`wal.Exist`'s form was cheap.** Its proof already holds the token at the start step. The changes:
    `walInv_stepNc` and `walInv_existStartNc` (ExistPin; the old `walInv_existStart` is now derived from the new
    one), `wal.Exist.wp_core`'s `hA` takes and returns the token. Step 0 (`ff8cdee506`): no twin spec, `wal.Exist.spec`
    itself is the crash-aware form (ledger 2026-12-05), plain callers pass `wal.Exist.au_nc` of their plain update
    (BootFsLaws, RestartWalProbe, the WAL tester's Boot: one line each); `specNc`/`ExistNc.lean`/`wp_proofNc` gone.
  - **The other callees should go the same way** wherever the commit is a ghost step under `wp_notCrashed_acc`.

## Phase type: parametric, with `RowPh` proposed

- **`srvFilesLent` takes any `Ph` with `[LE Ph] [Std.IsPreorder Ph]`**, as #50 7434781272 constraint 1 asks.
  `Std.IsPreorder` is from Lean core; this repository has no Mathlib, so there is no Mathlib `Preorder`.
  Reflexivity is what a step that leaves the phase unchanged uses (`wal.Exist.wp_filesLent`).
- **The proposed concrete type is in `SrvFilesLent.lean`**: `WalPh := files (dropped : Bool) | handle`,
  `BkPh := settled | open0 | stopped | renamed j | settledS j | open1 j`, and `RowPh := ⟨w, b⟩`.
  - The order is by rank, with the snapshot index agreeing between indexed `BkPh` phases.
  - The `Std.IsPreorder` and `Pos.Countable` instances are proved, and `RowPh.init := ⟨.files false, .settled⟩`.
  - This is the v2 order plus the review's drop bit. A later change to the constructor list touches only these
    instances, not the carrier or its lemmas.

## Before/after (`InvCrashImage.lean`)

```lean
-- before
def srvFilesLent (Nk : Namespace) (Rows : Bool → IProp GF) : IProp GF :=
  iprop(□ ∀ E : CoPset, ⌜(↑Nk : CoPset) ⊆ E⌝ -∗ |={E, E \ ↑Nk}=> ∃ o : Bool, Rows o ∗
    ∀ o' : Bool, ⌜o = true → o' = true⌝ -∗ Rows o' ={E \ ↑Nk, E}=∗ True)
-- after
def srvFilesLent {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF) :
    IProp GF :=
  iprop(□ ∀ (E : CoPset) (o : Ph), ⌜(↑Nk : CoPset) ⊆ E⌝ -∗ Wt o -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
    |={E, E \ ↑Nk}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ RowsT o ∗ ▷ □ RowsP o ∗
      ∀ o' : Ph, ⌜o ≤ o'⌝ -∗ RowsT o' -∗ ▷ □ RowsP o' ={E \ ↑Nk, E}=∗ Wt o')
```

## What is proved (`SrvFilesLent.lean`, `RestartWalProbeLent.lean`)

- **`srvFilesLent_of_acc`**: any accessor (`notCrashed` in and out, `▷ B` out and back) whose body lends the rows
  (`srvLentLens`) is a `srvFilesLent`.
- **Keep slot, `srvFilesLent_keep`**: `srvKeepInv` meets `srvFilesLent srvKeepN`, opened through
  `srvKeepInv_acc`. It takes one hypothesis, `srvArmLends (srvKeepAt …) phOf γp RowsT RowsP`: the arm at
  `phOf o` holds the rows' phase half, the rows, and a rest that takes back the rows of any later phase.
  - Today's `.restart false` arm does not meet it, because it holds no rows yet. 03's `srvKeepRF` restated with
    `ghostVar γp ½ o` will meet it.
  - `srvArmLends_template` shows an arm shape that meets it, so the hypothesis is not vacuous.
- **Graceful instance**: `srvFilesLent_own_alloc` (a fresh `inv Nk` over
  `∃ o, (ghostVar γp ½ o ∗ RowsT o ∗ □ RowsP o) ∨ ghostVar γp 1 o`) and `srvFilesLent_own_back` (it closes the
  invariant on the full variable and returns `RowsT o ∗ ▷ □ RowsP o`).
- **Both instances need `∀ o, Timeless (RowsT o)`.**
- **First consumer, `wal.Exist.wp_filesLent`**:
  - pre: `Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walFilesH a ∗ walAreaHeld a qp`;
  - hypotheses: `↑Nk ⊆ walAuMask`, and the row lens `walRowAt RowsT a iw o` (the WAL at the outer-binder
    incarnation `iw`, `d.H ≠ []`);
  - post: `b = true` and everything back;
  - it uses `wal.Exist.spec`, which the WAL Link proves (`wal.wp_Exist`); the lemma itself is not used yet.

## Open (for point 3/1/4 and 03)

- **`RowsP` comes back under a later** (`srvFilesLent_own_back`). A graceful caller that needs the invariants
  outright takes them from its own copy.
- **`phOf : Ph → SrvKeepPh`** ties the backend phase to the slot's `.restart false open` bit, so
  `settled → open0` also steps `.restart false false → .restart false true`.
- **`walFilesH`** is defined in `RestartWalProbeLent.lean`. It moves to `InvCrashImage.lean` with point 1.

## Plan for point 1: gap 3(a) (#50 7435042343, corrected by 7435121153/7435131565)

- **The fact is `⌜d.pur = 0⌝`, not `walPurBound`.** worker-b57933be found that the server never purges a WAL file:
  `MaxWALFiles ↦□ 0` is in `srvMonitorsOff`, so `pur = 0` holds in every generation and a crash's cut is forced
  to 0.
- **Point 1's `walFilesK`** (the server's rows only, never the generic WAL) carries `⌜d.pur = 0⌝` and the synced
  mark's slot.
- **No read-invariance lemma is needed.** `bootstrap`'s reads do not change. The graceful restart also stays as
  it is (`walFilesAt`, `cut = 0`).
- **What phase 1 shows.** The carrier does not mention the rows' contents. The first consumer's lens
  (`walRowAt`) asks only for `walDiskAtI a.dir iw d` and `d.H ≠ []`. So point 1's `walFilesK` changes neither
  `srvFilesLent` nor `wal.Exist.wp_filesLent`.
