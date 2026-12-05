# Review (c2b): re-check of D1/D2 as built, the four `bootstrap.wp_proof*` axioms

Reviewer: the author of review (c2) (`b1-c2-bootstrap-restated.md`). Requested by coordinator-E (#50 7444595127).
Date: 2026-12-05. Branch `b1rev-c2b/2026-12-05` off `origin/bootlk/2026-12-05` (`8659b4bcaf`).
Method: the `axiom` skill, on the text as built. No Lean was built and no Lean file changed. The worktree is under
the job's scratch directory, because the tool guard refused the path the coordinator named.

Texts read:
- d6 §13.10.7;
- `InvApply.lean:455-514`: `TLink`, `consLk`, `consInv`, `consLk_move`, `lkMove_boot`;
- `InvApply.lean:399-411`: `bootTok`, `bootEnded`;
- `CindexBackend.lean:344-350`: `metaTMR … (Ir : IProp GF := True)`;
- `InvBoot.lean:309-310, 450, 492-494, 535` (`bootOk`) and `InvRestart.lean:711-712, 838, 888-890, 931` (`bootOkR`);
- `InvRestart.lean:1046-1154`: both conjuncts of `bootstrapRestartContract`;
- `Spec/…/etcdserver/bootstrap{One,Unserved,Dist}.lean`: binders at `:55/:52/:65`, premises at `:78/:79/:94`.

## Verdict

**All four survive, with D1 and D2 as built (including the `bootEnded` guard). No counterexample.**

What each axiom does, now that the defects are fixed:
- The premise `Lk.B ∗ (∀ γB, Ir γB)` is the caller's.
- `Lk.B` goes into the invariant's link arm. `Ir γB` goes into the batch lock's `Pk` at the open's own names.
- `HmetaSnap`'s `∀ Ir'` is unchanged from (c2) and still only frames.

Both review (c2) defects are fixed as proposed:
- **D1:** the boot moves keep the state-free `Lk.B`.
- **D2:** `Pk` no longer names `d.be`.

The coordinator's question has a short answer, given next.

## 1. Can a caller's `Lk.B` make a post claim something false after bootstrap?

**No.** Take `B` that holds forever with `IL` that never holds, for example `B := True` and `IL := fun _ => False`.
- Then `consLk γ Lk s = B ∨ (bootEnded γ ∗ False)`, which is equivalent to `B`. The post's `#Hcons` says the invariant
  holds `B`, which is the resource the caller supplied.
- `IL` occurs only in the right disjunct. Nothing in any post asserts that disjunct:
  - `consInv` is existential in its state and holds only `consLk`;
  - no wand or triple in `bootOk`/`bootOkR` produces `Lk.IL`;
  - no axiom moves `consInv`'s state after bootstrap. §13.10.7's reach scan: `consInv`, `consLk`, `TLink` and `lkMove`
    reach only these four axioms. The proved `lkMove`/`consLk_move` are hypotheses of proved lemmas.
- So a `B` that never goes away only means the caller can never get the right disjunct back out. The server's
  `kbIcLaw_srvICF` would get the link only by refuting `B` (§13.10.4: `latePub` refutes the slot's `½ none`). A
  caller whose `B` cannot be refuted cannot prove the law. That makes the caller's untrusted proof fail; it is not a
  false claim by the axiom.

The same holds for other choices of `B`:
- **An exclusive `B`, taken back out by opening the invariant.** The caller gets back only what it gave, and the
  invariant must be closed again with `consLk` at the new state.
- **A duplicable `B`.** Then `consLk` is always free and the link carries nothing.
- **A `B` that names `γA`.** `γA` is the post's existential, made fresh inside, so the caller cannot have chosen `B`
  about it.
- `B` must be timeless (`tlB`). That is a restriction on the caller, not a claim by the axiom.

## 2. The `bootEnded` guard

- The guard only shrinks the right disjunct (`bootEnded γ ∗ Lk.IL s`).
- During the boot, the booting thread's `bootTok γ` refutes it (`bootTok_ended_false`, `:1759`). So every boot move
  keeps the left disjunct (`consLk_move`, `lkMove_boot`), which is D1's fix.
- `bootEnded γA` was already in the post (`#HbtEnd`) before §13.10, so the guard adds nothing new to what the axioms
  say of the boot's end.
- After the boot the right disjunct becomes possible, but nothing in any axiom forces or produces it.
- `bootEnded`/`bootTok` read only `γ.bt`, which `withPh` does not change, so `consLk γ` inside `consInv (γ.withPh π)`
  is the same predicate.

## 3. D2 as built

- `Ir : backend.BNames → IProp GF` with the premise `∀ γB, Ir γB`. `Hnew` is
  `fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))` (`InvBoot.lean:535`, `InvRestart.lean:931`).
- The function is applied at the open's names `d.γB`, which the open's update receives. So `Pk` no longer depends on
  the location returned later (`openPre`'s `∀ γ`).
- The one premise is used at most once:
  - the restart arm decides which open gets the row before the first open (`Ir0`/`IrN`: the first open if the
    backend is kept, the recovery's otherwise);
  - the torn revival in `recoverSnapshot.specAt` opens at `fun _ => True`.
- Each post holds `Ir` once, inside the lock. As in (c2), the hooks, reads and `Close` only frame it or hand it back
  once.
- `HmetaSnap`'s `∀ Ir'` text is unchanged from (c2) (`InvBoot.lean:492-494`, `InvRestart.lean:888-890`), so (c2) §2's
  argument applies to it unchanged.

## 4. Still true of Go

- (c2) §3 is unchanged. `Lk` and `Ir` are ghost parameters, and no Go step depends on them.
- What changed in the as-built texts is only where they sit: a disjunct with a guard, and an index by names.
- The Go-facing obligation is still the server's instance (`kbIcLaw_srvICF`). That is untrusted and not in any axiom.

## 5. Not covered

- **Whether the server can use the guard.** That is, whether `bootEnded` is available where the server publishes the
  link, and whether its `lkMove` frames are dischargeable at runtime. That goes to the fresh reviewer, as
  coordinator-E asked.
- **The proofs.** §13.10.7 records a full VM build at exit 0, and the retirement lemmas
  (`bootstrap.specOne_of_spec`, `bootstrapRestartContract_of_core`) proved at the parameters. I did not re-run either.
