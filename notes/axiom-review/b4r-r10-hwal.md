# `bootOkRK`'s `Hwal` at the mode tag, tied to a passed WAL handle, (W)+(H) of B4-R R10 (2026-12-06)

A fresh review by someone other than the author, of branch `b4r-r10/2026-12-06` at `d5b7efa9d7`, against `origin/lean`.
It checks coordinator-E's conditions (#50 7456282612). The form follows (B1)'s review, `b4r-b1-hpath.md`.

**Verdict: sound.** No axiom's meaning changes. The `some` arm is dead in the one axiom that reaches it. There is one
completeness note for the crash-mode users (Q3), which needs no decision before landing.

## The change matches the ledger

Compared with `git diff origin/lean...HEAD`. Only two Lean files differ: `InvRestart.lean` (13 lines) and the new
`CrashContractK.lean`, which no module imports. The change matches the ledger entry
(`notes/specs-only/ledger.md:22334`, 2026-12-06, "`bootOkRK`'s `Hwal` at the open's mode tag ...").
- **`bootOkRK`** (`InvRestart.lean:723`) gets a new last parameter, `(hw : Option (WalH GF) := none)`.
- **`Hwal`** (`:756-759`) becomes:
  ```lean
  match t with
  | none => wal.restartOk cfg id cid bw.w' σ Hs
  | some _ => ∃ h, ⌜hw = none ∨ hw = some h⌝ ∗ wal.restartOkL cfg id cid bw.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp)
  ```
  Before, it was `wal.restartOk cfg id cid bw.w' σ Hs` unconditionally. `hw` appears only in the `some` arm.
- **`bootOkR`** (`:996-1001`) is unchanged: `bootOkRK … b none Rw Lk Ir`. It has no `hw` parameter, so `hw` is
  elaborated at its default, `none`. `bootOkR_eq` (`:1003-1008`) is still `rfl`, and the branch builds on the VM
  (`vmlake -j 40 build`, 74455 jobs, exit 0).
- **`wal.restartOk`, `wal.restartOkL` and `wal.restartOkL_bundle`** (`WalApi.lean:925-945`) are not touched by this
  branch. `restartOkL` was added by R4, and B1's review (N6) already noted it.

## Condition 1. The `some` arm is unreachable through the axioms

**Scan.** I ran a scratch collection, not committed: `roots .`, `axioms ^$`, `nomention` of `bootOkRK`, `bootOkR`,
`wal.restartOkL`, `wal.restartOk` and `bootstrapCrashContractK`. It ran as `vmlake -j 40 env bash -c 'python3
etc/tcb-report.py --collection …'`, without `--reuse`, after the VM build. All 10259 roots matched. It found 4 pairs,
all on one axiom:

| Axiom | Name mentioned | Through | Tag, `hw` | Polarity |
|---|---|---|---|---|
| `bootstrap.wp_proofRestart` (`Proof/.../etcdserver/bootstrapRestart.lean:104`) | `bootOkR` | `specRestart` → `bootstrapRestartContract` → its two posts (`InvRestart.lean:1148`, `:1204`) | (fixed by `bootOkR`) | + |
| same | `bootOkRK` | `bootOkR`'s body | `none`, `hw` default `none` | + |
| same | `wal.restartOk` | `bootOkRK`'s `none` arm (live; it was there on `lean` too) | `none` | + |
| same | `wal.restartOkL` | `bootOkRK`'s `some` arm (dead at `none`) | `none` | + |

`bootstrapCrashContractK` is mentioned by no axiom. The author found three pairs, without `wal.restartOk` in the list.
This scan agrees with them and adds the fourth pair, which was already reached on `lean`.

**Polarity.** `bootstrap.specRestart` (`Spec/.../bootstrapRestart.lean:52-65`) has the form `premises → isPkgInit ⊢
bootstrapRestartContract …`. The contract's `bootOkR` occurs only in the success disjunct of each triple's RET,
`⌜err ≠ nil⌝ ∨ ⌜err = nil⌝ ∗ bootOkR …`. Line `:1129`'s mention is a comment. So every occurrence is in a post, which
is positive.

**Instantiation.** A grep of the whole tree (outside `.lake`/`old`) finds `bootOkRK` in only these places:
- its definition;
- `bootOkR` (at `none`, `hw` at its default);
- `BootRestartR.lean:346`, an `iunfold` in a proof;
- `CrashContractK.lean:160` and `:229`, at `some _` with `hw := some h`. Nothing imports that file, and no axiom
  mentions its definition (scan above);
- comments.

`bootOkR` takes neither `t` nor `hw`. `bootstrapRestartContract` quantifies over `Lk` and `Ir`, never over the tag. So
no axiom quantifies over `t`, passes `some _`, or uses a non-default `hw`.

## Condition 2. At `none`, the meaning is unchanged

- `match (none : Option Fs.Ino) with | none => A | some _ => B` reduces to `A` by iota.
- `A` is `wal.restartOk cfg id cid bw.w' σ Hs`, word for word `lean`'s row (the diff's `-` line).
- `hw` does not occur in `A`.
- Nothing else in `bootOkRK`'s body changed.
- `bootOkR` and `bootOkR_eq` read as on `lean`.
- `bootstrap.specRestart`, `bootstrapRestartContract` and the axiom's declaration are not in the diff.

So the axiom's statement unfolds to `lean`'s proposition, up to the iota step and the extra argument `none`. This is
the same situation as in (B1). I checked it by reading the text, not with a Lean `example` (rule: change no Lean).

## Condition 3. (H)'s binder

**For the axioms:** nothing changes. `hw` is a new argument that every axiom-reached use leaves at `none`, and it
occurs only in the dead arm.

**For the `some` users** (only `bootstrapCrashContractK`, unproved; none on `lean` yet):

- `⌜hw = none ∨ hw = some h⌝` does what it is meant to do. At `hw = some h0`, injectivity of `some` forces `h = h0`.
  At `hw = none`, `h` is untied, so a `bootOkRK … (some _)` without `hw` says nothing about which handle code holds.
  No use passes `some _` without `hw` today.
  - Suggestion: if every crash-mode use will pass a handle, the arm could be `match t, hw with | some _, some h =>
    … | some _, none => …`, or `hw` could be made non-optional for the crash form. Either way the loose case could
    not be written by accident. This is optional.
- **Completeness note.** The tie does not identify code's `h` with the keep slot's row handle.
  - `hw := some h` ties `Hwal`'s handle to the post's `∃ h`.
  - The post then ties `h` to the rows only through `h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid`
    (`CrashContractK.lean:160-161`).
  - The `.handle` row (`srvWalRowT`, `InvCrashImage.lean:731`) hides its own `∃ h` behind the same three facts.
  - But `WalH` (`WalRecs.lean:155`) also has `inj`, `w`, the rest of `γ : WalShN`, and `γh`.
  - So the two handles are not equal by these facts alone. `wal.restartOkL_bundle` needs `walHistH` at the same `h`,
    so it would apply only after equality is derived from ghost agreement, or after the row is stated at a handle
    the contract can name.
  - This is not a soundness issue: it can only make the crash contract harder to use, never let it prove more.
    The `.recover` post (`:229`) has the same shape.
  - Worth checking when `bootstrapCrashContractK` is proved and its consumer written (etcd-grove-03's restart-arm
    keep).

## The skill's method: a panicking program provable because of this change

None is possible.
- The only axiom that reaches the changed text, `bootstrap.wp_proofRestart`, has it in a post, at `t = none`, with
  `hw = none`.
- There its unfolding is `lean`'s proposition (conditions 1 and 2). So any triple provable from the axioms on this
  branch was provable on `lean`.
- The new text (`wal.restartOkL`, the `hw` disjunction, `walAreaHeld` in the arm) occurs only in a branch that iota
  removes. It also occurs in `bootstrapCrashContractK`, which is a definition that no axiom states.
- In any case the `some` arm is no stronger than the `none` arm:
  `wal.restartOkL ∗ walHistH h … ∗ walAreaHeld ⊢ wal.restartOk` (`wal.restartOkL_bundle`), and the arm lacks the
  history handle.

## Not done

- No Lean `example` checking the iota step mechanically (by text only; the rule was to change no Lean).
- No counterexample program, since no attack applies.
- The completeness note in Q3 was not pursued into the crash contract's proof.

No bug in the verified Go code was found, so there is nothing for `issues/`.
