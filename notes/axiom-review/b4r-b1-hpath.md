# `bootOkRK`'s `Hpath` at the mode tag, (G1) = (B1) (2026-12-06)

## The change matches the ledger

Compared with `git diff origin/lean...HEAD`; it matches the ledger entry dated 2026-12-06.
- **`Hpath`** (`InvRestart.lean:959-961`): now `match t with | none => backend.bPath … | some _ => ∃ J, backend.bPathQ … srvRowShare J`. Before, it was always `backend.bPath …`.
- **`Hnew`** (`:936`): an earlier commit of this branch (Q4) also moved this row to the tag, from `bootNewPool … d.be D` to `bootNewPoolM … d.be D t`.
- **`bootOkR`** (`:977-989`): defined as `bootOkRK … none …`, and `bootOkR_eq` is `rfl`.
- **`srvRowShare`** (`:698`): `(1 : Qp).half`, in namespace `Perennial.EtcdGrove`, as at its old place. Only a comment remains at `InvCrashImage.lean:602`.

## Q1. Which axioms reach `bootOkRK`, and at which tag

**No definition names `bootOkRK` except `bootOkR`, which fixes the tag at `none`.** A grep of the whole repository finds `bootOkRK` in:
- its definition (`InvRestart.lean:713`);
- `bootOkR` (`InvRestart.lean:982`, at `none`);
- one proof (`BootRestartR.lean:346`, `iunfold bootOkRK`);
- one comment (`InvCrashImage.lean:603`).

No notation or macro mentions it.

**What reaches `bootOkR`:**
- `bootstrapRestartContract` (`InvRestart.lean:1069`, its posts at `:1129` and `:1185`).
- `NewServerRAt.lean:105` and `:158`, and `Spec/.../bootstrapRestartBranch.lean:117`, `:208`, `:460`, `:549`. These all belong to proved theorems.

**What reaches `bootstrapRestartContract`:**
- the axiom's statement, `bootstrap.specRestart` (`Spec/.../bootstrapRestart.lean:65`);
- the preconditions of the `NewServer.specR`, `specC` and `specCanon` theorems (proved, not axioms);
- the premise `etcdstart.bootPremiseR` (`.../etcdstart/Restart.lean:46`), not an axiom.

| Axiom | Reaches `bootOkRK`? | Tag | Position |
|---|---|---|---|
| `bootstrap.wp_proofRestart` (`Proof/.../etcdserver/bootstrapRestart.lean:104`) | yes, through `specRestart` → `bootstrapRestartContract` → `bootOkR` | `none` only | post (positive) |
| `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist` | no (their posts use `bootOk`; `bootOkR` appears only in their docstrings) | — | — |
| every other axiom (`etc/tcb-baseline.txt` unchanged, 313) | no | — | — |

**At `none` the axiom's text is unchanged, by definition:**
- `match none …` reduces to the old `Hpath` row, word for word.
- `bootNewPoolM … none` is the old `bootNewPool` body with `isStopChansM … none` in place of `isStopChans`. On `lean`, `isStopChans` is already defined as `isStopChansM … none` (`InvStop.lean:166`).
- Nothing else in the body changed.

This confirms the author's reach claim.

## Q2. A counterexample through the `some` branch

None is possible.
- No axiom is instantiated at `some _`, directly or through any definition.
- The `some` arm is weaker than the `none` arm anyway:
  - `bPath γ P ⊣⊢ ∃ J, bPathQ γ P 1 J` (`RenStep.lean`, `bPath_bPathQ`);
  - `bPathQ … srvRowShare J` is the same assertion at ½ of the name's claim (`osNames … (DFrac.own ½)`).
- A weaker row in a post can only make fewer triples provable.

## Q3. Does the `some` branch match the Go code?

**Yes, for soundness.**
- In Go, `bootstrapBackend` (`server/etcdserver/bootstrap.go:255-305`, at `.lake/go-src/etcd`):
  - opens the backend at `cfg.BackendPath()` (`OpenBackend` → `backend.New` → `bolt.Open`);
  - then, when there is a WAL, `recoverSnapshot` may rename `<j>.snap.db` onto `db` and reopen it.
- What the server holds afterwards is an open bbolt on the inode that `db` names. That is exactly what `bPathQ` asserts (`boltIno γB.db i ∗ nameAtFQJ P q i J`).
- The fraction is ghost: Go has no exclusive ownership of a directory entry. Splitting it ½ to code and ½ to the rows (`InvCrashImage.lean:765-775`) claims no more than the whole.
- The later `OpenSnapshotBackend` rename adds the rows' half back inside the caller's update (`renStep … s2 = some srvRowShare`, `fracPlus`).

**Note (completeness only, not soundness):** two Go paths replace `db` while the server runs: the boot-time `maybeDefragBackend` (when `BootstrapDefragThresholdMegabytes != 0`) and a `Defragment` RPC. Both rename a temporary file onto `db` and would need the whole claim. In crash mode the code now holds only ½, so proving those paths would mean borrowing the rows' half the way `renStep` does. No axiom reaches this.

## Q4. Other changed text in the branch diff that an axiom reaches

**N1, a meaning change that axioms reach: the crash-mode commit invariant inside `isBackend`.**
- **What changed** (`InvBackend.lean:1835-1861` and `:2080`, `:2091`):
  - the running side now holds `recTokF`, a whole token, as before, but now a `Bool` ghost variable instead of a unit one;
  - the stopped side keeps `recTok`, now half of that token, beside the record;
  - after `Close` it holds `recClosed γ ∗ (file ∨ token γt)`.
- **How axioms reach it:** `isBackend` (`:2214`) is `∃ md, cmtInvM md ∗ bModeTag γ md.tagOf`, and its crash case is `cmtInvKc`. So every axiom that reaches `isBackend` reaches the change.
- **In posts (positive):** the four `bootstrap` axioms. No effect: the plain witness is unchanged. In `bootOkR` the crash case is also refuted, because `bModeTag γ none` comes from `isStopChansM … none`, and `bModeTag_agree` together with `tagOf (.crash i0 …) = some i0` (`:2111-2113`) rules it out.
- **In preconditions (negative):** `auth.NewAuthStore.wp_proof` (`Spec/.../auth/NewAuthStore.lean:190`). Probably also the server-level axioms (`EtcdServer.*`, `*_dist`) through the server's invariants; I did not trace those one by one.
  - The precondition also holds `bOpen`, so the backend is running. On the running side only the token's representation changed: it is still one whole exclusive token at the name `gk`.
  - The backend's own methods were re-proved against the new body on this branch (`CommitK`, `backend__Close`, `backend__Snapshot`, `RegSnap`, `InvNew`, `NewAlloc`). The diff adds no `sorry` or `axiom`.
  - I see no attack. Because an invariant's body is not monotone, this is an argument, not a proof.

**N2. `bClosedM` now takes `BNames`, and its crash arm gained `recClosed`** (`InvStop.lean:173`).
- At `none` it is `bClosed γ.db D`, as before, and callers were updated.
- It is reached only through proved specs (`backend.Close`, `EtcdServer.Cleanup`, `RecoverSnapshotBackend`, `recoverSnapshot`).

**N3. `newFileM`'s crash arm** (`InvNew.lean:454`): an `AU` became an `osAUnc` at the same mask. It only appears in the preconditions of proved specs (`backend.New`, `OpenBackend`, `OpenSnapshotBackend`).

**N4. `osAUnc`/`osAUncPre` gained a mask parameter** that defaults to `osAuMask` (`Proof/os/SharedAu.lean:133`, `:159`). Existing uses are unchanged.

**N5. Specs changed only for proved functions, with no axiom reaching them:**
- `os.Rename.spec`, `os.OpenFile.specCreateSnc`
- bbolt `Open.spec` and `Open.specC`
- `wal.Exist.spec`, `wal.ExistFalseOk`
- `backend.Close.spec`, `EtcdServer.Cleanup.spec`
- `OpenSnapshotBackend.spec`, `RecoverSnapshotBackend.spec` (and `rsbRecPreM`)
- `recoverSnapshot.specAt` (now `specAtM`)

**N6. Additions only:**
- `RenStep.lean` (`bPathQ`, `nameAtFQJ`, `renStep`)
- `wal.restartOkL` (`WalApi.lean:925`); the `wal.restartOk` that the axiom reaches is unchanged
- `bootstrapBackend.existNamed.law`
- in `GooseLang/Ext/Fs`, `dfracHalf` and proved theorems, including `Fs.gElem_op`; the extension's trusted `Impl` is untouched

**N7. Crash-image vocabulary** (`InvCrashImage.lean`'s `srvCrashImage*`, `bkImgRow`, `walImgRow`, `srvFilesLent`, `bkRenRow`; `examples/etcd/dist/crash/*`). Outside their own files these are named only by `bootstrapCrashContract`, the `NewServer` crash and canonical specs, `NewServerRAt`, `RestartWalProbeLent` and `SrvFilesLent`. Those are proved theorems or premises of proved ones, so no axiom reaches them.

## Axioms reached, with tags

| Axiom | Changed text reached | Tag / mode | Polarity | Effect |
|---|---|---|---|---|
| `bootstrap.wp_proofRestart` | `bootOkRK` (`Hpath`, `Hnew`) | `none` | + | none: the old text, by definition |
| the four `bootstrap` axioms | N1 (`isBackend`'s crash case) | crash case refuted in `bootOkR` | + | none |
| `auth.NewAuthStore.wp_proof` (and probably server-level axioms) | N1 | any mode | − | running side unchanged except the token's representation; backend specs re-proved |

## Not done

- No build, no `tcb-report` (including the `nomention` check), no Lean counterexample.
- The server-level axioms were not traced one by one to `isBackend`; N1's argument covers them as a class.

No bug in the verified Go code was found, so there is nothing for `issues/`.