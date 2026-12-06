# Review (g): the `bootEnded` guard and the other as-built deviations of the four `bootstrap.wp_proof*` axioms

Reviewer: non-author, 2026-12-05. Branch `b1rev-g/2026-12-05` off `origin/bootlk/2026-12-05` (`8659b4bcaf`).
Method: the `axiom` skill. No Lean was built and no Lean file changed.

Scope: only what d6 §13.10.7 changed beyond (P) plus review (c2)'s D1/D2
(`notes/axiom-review/b1-c2-bootstrap-restated.md` covers the main design). The changes are:
- the `bootEnded` guard in `consLk`;
- `lkMove` and its frame `M`;
- the restart arm's `Ir0`/`IrN` split;
- the torn revival at `fun _ => True`;
- `bootstrapBackend.metaSnap.law`'s `∀ Lk`/`∀ Ir'`;
- what else in the diff changes an axiom's meaning.

Go source: `.lake/go-src/etcd`, checked out at `8c28a4296`, not the pin `d60ae0595`. The tool guard refused both a
clone and a raw fetch of the pin. Review (c2) used the same checkout and found the functions cited here unchanged,
but `server.go` line numbers are one lower than at the pin. `bootstrap.go`, `storage/backend.go` and `cindex` lines
below are this checkout's.

Axioms: `bootstrap.wp_proofOne` (`bootstrapOne.lean:80`), `wp_proofUnserved` (`bootstrapUnserved.lean:91`),
`wp_proof_dist` (`bootstrapDist.lean:149`) and `wp_proofRestart` (`bootstrapRestart.lean:104`, both conjuncts of
`bootstrapRestartContract`, `InvRestart.lean:1042`).

## Verdict

**All four survive these deviations: no counterexample.**
- The guard, `lkMove`, the `Ir0`/`IrN` split and the torn revival's `True` are all inside proved lemmas and
  theorems, so Lean checks them. None of them is in an axiom's text except `consLk`, inside `consInv`.
- In the axioms' text the new meaning is:
  - the premise `Lk.B ∗ ∀ γB, Ir γB`;
  - `consLk γA Lk s := Lk.B ∨ (bootEnded γA ∗ Lk.IL s)` inside the post's `#Hcons`;
  - `Ir γB` inside `Hnew`'s lock resource.

  These only re-place the caller's own resources, and no choice of `Lk`/`Ir` lets a post say anything of Go.
- New ⊢ old still holds at `TLink.triv`, `fun _ => True`: `consLk γ TLink.triv s ⊣⊢ True` (`consLk_triv`).

**One provability remark, not a soundness finding:** `lkMove`'s `∀ s s'` shape (item 2) cannot serve the server's
future link at run time. B2 should narrow it.

## 1. The `bootEnded` guard

**Where it sits.** `consLk` (`InvApply.lean:472-473`) is the last conjunct of `consInv` (`:523-527`), at the
invariant's existential state `s`. It is a positive occurrence in the post's `#Hcons : inv applyN (consInv γA Rw Lk)`
(`InvBoot.lean:450`, `InvRestart.lean:838`). The premise is `Lk.B` (timeless: `TLink.tlB`).

**Who holds what.**
- `consInv_alloc`/`consInv_allocR` (`InvApply.lean:2006-2013`, `:2116-2122`) allocate a **fresh** `γbt`
  (`dghostVar_alloc false`, `:2018`). Half goes into `bootRest`, half is returned to the booting thread as `bootTok γ`,
  and `Lk.B` goes into `consLk`.
- `Lk` is a Lean binder chosen before the call. So it cannot name `γA.bt`, which does not exist yet, and the caller
  can neither forge `bootTok` nor know `bootEnded` of these names beforehand.
- During the boot only the booting thread holds `bootTok`:
  - the boot-only movers take it and give it back: `ci_reset_au` (`:994-1031`), `rs_wp_ci_reset`, `ci_swap_bootR`
    (`:1794-1855`, `bt = true`), `boot_mint`;
  - the shared ones take it as `M` (`wp_ci_getAt … (bootTok γA) (lkMove_boot γA Lk)`, `recoverSnapshot.lean:595`,
    `:784`; `bootstrapBackend.lean:266`, `:1352`).
- Exactly one allocation happens per run (first start `bootstrapBackend.lean:1254`, restart `:158`). The one `Lk.B`
  goes there, and nowhere is a second invariant allocated.
- Before returning, `bootstrap` ends the boot. `boot_end` (`InvApply.lean:2353-2369`) consumes `bootTok`, combines it
  with the invariant's half, and makes `true` discarded (`bootstrapBackend.lean:514`, `:747`, `:1360`). The posts
  carry `#HbtEnd : bootEnded γA` (`InvBoot.lean:449`, `InvRestart.lean:837`). After the post nobody holds `bootTok`,
  which no longer exists as a half at `false`.

**Can a choice of `Lk` make a post claim something false of Go?** No. Each attack and why it fails:
- *`B` true forever, `IL` never holds* (`B := True`, `IL := fun _ => False`). The invariant keeps `True ∨ (bootEnded ∗
  False)`, which is just `True`. The post holds the old invariant plus `True`, so nothing is claimed.
- *`B := False`.* The premise is unsatisfiable and the triple is vacuous.
- *`B` exclusive* (`token γ0`, or the server's `dghostVar γw ½ none`).
  - A caller who opens `consInv` gets `B ∨ (bootEnded ∗ IL s)` back, and must close it with `consLk` at the state it
    leaves.
  - It gets out only what it (or a later closer) put in. The axiom never mints `B` or `IL`.
- *Getting `IL s` for a state where it does not hold.* `IL s` is in the invariant only if some closer put it there at
  the then-current `s`. The state then has to move for `IL s` to go stale, and every state move needs the apply
  thread's half of `γ.st` (`applyThread`, `InvApply.lean:553`).
  - That half is the post's `Hthr`, owned by the caller after the call.
  - The goroutines `bootstrap` leaves running (the backend's commit timer) run the hooks. Those open `applyN` only
    through `commit_save_auR`/`commit_save_au` (`:1247-1440`), which update `γ.mt` and close with the same `s` and
    `HL` framed (`:1260`, `:1297`, `:1349`, `:1407`).
  - The runtime movers that change `s` (`hook_set_au` `:726`, `writes_doneR` `:1059`, `skip_doneR` `:1109`,
    `ci_advance_au` `:1175`) exist only at `TLink.triv` (they close with `consLk_triv`). So no lemma moves `s` under a
    non-trivial `Lk` without either the caller's own `consLk` at the new state (`ci_swap_bootR`'s `bt = false` arm,
    `:1799`) or an `lkMove` proof (item 2).
- *Keeping `Lk.B` after the server should have switched.* Nothing in the axioms forces the switch. The axioms make no
  claim about the link beyond containing it, so a caller that never switches only gets nothing from its link. The
  switch is the server's untrusted instance (§13.10.4): `srvLink`'s `B` is `dghostVar γw ½ none`, and once published
  (`some nm`, discarded) no one can rebuild the `B` arm.
- *The guard as a back door during the boot.* `bootEnded γA` is false while `bootTok` lives (`bootTok_ended_false`,
  `:1759`). The right arm is impossible during the boot, which is exactly what `consLk_move` (`:488-499`) uses.

**Direction.** The premise `Lk.B` is weaker than §13.10's `∀ s, Lk.IL s`, so it asks less of the caller. The post's
invariant holds `Lk.B` or something stronger than the boot gave. At `TLink.triv` it is the old post. This is
uniformity in a caller-chosen parameter placed only into the caller's own invariant. The retirement route makes it
concrete: `bootstrap.specOne_of_spec` (`BootOneDefs.lean:29-32`) instantiates the **proved** `bootstrap.spec` at
`Lk Ir`. So `wp_proofOne` follows from `bootstrap.wp_proof`'s pending callee hypotheses (the server Link's `?` entries)
at every `Lk`/`Ir`. `wp_proofRestart` likewise retires into `bootstrapRestartContract_of_core` over the proved
restart cores at the parameters (§13.10.7).

**True of Go:** yes. `Lk` and `B` are ghost resources, and no Go step reads them.

## 2. `lkMove γ Lk M`

**Where it sits.** It is a Lean `Prop` hypothesis (`InvApply.lean:505-506`, `∀ s s', M ∗ consLk γ Lk s ⊢ M ∗ consLk γ
Lk s'`) of the proved lemmas `ci_load_store_au` (`:933-990`), `ci_get_au` and `wp_ci_getAt` (`InvServer.lean`). It is
in no axiom: the reach scan of §13.10.7 lists `lkMove` as reaching none, and a `grep` of the four axioms' `Spec` files
finds it in none.

**Both uses are proved instances:**
- **Boot**, `M := bootTok γ`, `lkMove_boot` (`:514-515` = `consLk_move`). It holds because `bootTok` and `bootEnded`
  disagree (`dghostVar_agree` on `false` vs `true`). The boot thread holds the token exclusively (item 1), so the
  instance is sound.
- **Runtime**, `M := True` at `TLink.triv`, `lkMove_triv` (`:508-512`). It holds because `consLk_triv` makes the
  link's part trivially true. `wp_ci_get` and `wp_ci_unsafeGet` use the defaults (`InvServer.lean`, the diff's
  `ihave HM : True`).

**Sound at both uses:** yes. Lean checks it, and the frame `M` is returned unchanged.

**Remark (provability, for B2).**
- The runtime `M := True` instance exists only for links whose `IL` does not depend on the state: `∀ s s'` forces
  `IL s ⊢ IL s'`.
- The server's `srvLink` (§13.10.4) has `ixLinkAt γ nm s`, which depends on `s.eff`, `s.p` and `s.pending`. So
  `lkMove γ (srvLink …) True` is false.
- Yet `ci_load_store_au` moves only `k` (`{ s with k := γ.m0.1 }`, `:943`), and `srvLink` is stable under a `k`-only
  move. The runtime does reach that slow path: `ci = 0` after a snapshot swap's `SetBackend`, `cindex.go:123-129`.
- So once the server's invariant is at `srvLink`, `wp_ci_get` needs a narrower mover:
  `∀ s k', M ∗ consLk γ Lk s ⊢ M ∗ consLk γ Lk { s with k := k' }`.
- This is not a soundness issue, and no axiom is affected.

## 3. The restart arm's split (`Ir0`/`IrN`)

**Where it sits.**
- In the proof of `bootstrapBackend.wp_proofRestartAt` (`bootstrapBackend.lean:107-125`), a theorem. The one premise
  `∀ γB, Ir γB` is turned, by cases on `uint.Z m0.1 < uint.Z σ.base.index'`, into `Ir0 := Ir`, `IrN := True` or the
  reverse.
- `Ir0` goes to the first open (`:170`) and `IrN` to the recovery's `recSnapPre` (`:349-380`).
- Lean checks this. No axiom names `Ir0`/`IrN`, and `Ir` is never duplicated: one side is always `fun _ => True`.

**Against Go.** Is the decision known before the first open, and is exactly one backend kept?
- **Go decides after the open** (`backend.go:106-118`, `RecoverSnapshotBackend`). It keeps `oldbe` iff
  `snapshot.Metadata.GetIndex() <= consistentIndex`, where `consistentIndex` is `ReadConsistentIndex(oldbe.ReadTx())`
  if `beExist`, else `0` (`:107-111`). Otherwise it calls `oldbe.Close()` (`:116`) and `OpenSnapshotBackend` (rename,
  then `OpenBackend`, `:63-72`).
- **The value it reads is fixed before the open.** It is the opened file's stored index `m0.1`, a spec binder (the
  meta keys of the data `D`).
  - Between the open (`bootstrap.go:259`) and the read, the only writers of the meta keys are the hooks' `UnsafeSave`
    (`cindex.go:117-121`).
  - While `ci` is 0 they store nothing: `unsafeUpdateConsistentIndex` returns on index 0 (`schema/cindex.go:69-73`).
  - After `ci.ConsistentIndex()` loads `(m0.1, m0.2)` (`bootstrap.go:273`, `cindex.go:90-99`) they store the same
    pair.
  - `CreateMetaBucket` and `maybeDefragBackend` (`bootstrap.go:266-272`) do not change the keys.
  - This is `bootstrapBackend.metaSnap.law`'s argument (`BootBackendLaws.lean:74-85`).
  - With no file (`!beExist`), Go compares against 0, and the fresh open has `m0.1 = 0` (`recoverSnapshot.lean`, the
    `beExist = false` arm: `γA.m0.1 = W64 0`).
- **The snapshot index is fixed before the open too.** It is the newest valid WAL snapshot entry
  (`bootstrap.go:456-468`), which is `σ.base.index'` when the files are not torn (`specAt`'s premise
  `π0.m0.1 = σ.base.index'`).
- **So the Lean condition `¬ (m0.1 < σ.base.index')` is Go's "kept" condition, and exactly one backend survives:**
  - kept: `oldbe` returned, never closed, holding `Ir0 = Ir`;
  - recovery: `oldbe` closed (its `Pk` with `Ir0 = True` comes back through `bStopView` and is dropped), and the
    snapshot backend opened once, holding `IrN = Ir`;
  - error paths lose `Ir`, which is safe: the deferred `be.Close()` at `bootstrap.go:260-264`, the
    `kvindex < snapshot` error at `:491-494`, and `Logger.Panic` at `:482`.
- **Agreement with the axiom.** The restart contract's two conjuncts are split the same way: `σ.b ≤ i` is the kept
  case and `i < σ.b` the recovery case (`InvRestart.lean:1047`, `:1108`). So `bootOkR`'s `Hnew` at `Ir γB` names the
  surviving backend in each.
- **Torn files** (`nt = false`, only through the crash contract at the defaults, not an axiom). Go compares against
  the torn pair `p > σ.base.index'`, so for `σ.base.index' ≤ m0.1 < p` the split's `Ir` goes to a backend Go closes.
  The outcome only loses `Ir`, never duplicates it (item 4).

**Verdict:** consistent with Go, and Lean checks it in any case.

## 4. The torn revival at `fun _ => True`

**Where it sits.** In the proof of `recoverSnapshot.wp_proofAt` (`recoverSnapshot.lean:437-505`): `Hrd`'s new `Ir1`,
equal to `Ir` on the caller's arm (`p = basePair σ`) and `fun _ => True` on both torn arms (the revival above the old
index, and the skip at or below it). `recSnapPre … Ir1` takes it. The torn outcome's post drops the new backend's
resources (`bootstrapBackendRestartAt.lean:51-53`, `:103-104`).

**Direction.** The caller's `Ir` is lost on a torn incarnation, never given twice. Lean checks it.

**Where it is used.** Only through the restart cores with `nt = false` (`walFilesRT`). That is the crash contract,
whose `bootstrapCrashContract.*_of_core` use the defaults (§13.10.7). `wp_proofRestart`'s contract is at `nt`
(`walFilesR`), where the torn arm is refuted (`hntb`, `recoverSnapshot.lean:574`, `:735`).

**Verdict:** sound, and no axiom is involved.

## 5. `bootstrapBackend.metaSnap.law` at `∀ Lk`, `∀ Ir'`

**Where it sits.** `BootBackendLaws.lean:89-100`, an `abbrev … : Prop`. Its users:
- the hypothesis `hMS` of the proved `bootstrapBackend.wp_proofRestartAt`/`wp_proof`/`wp_proofRestartT`
  (`bootstrapBackend.lean:91`, `:1203`, `:1490`);
- `bootstrapBackend.metaSnap.rows` (`:103`).

**Reach.** It is pending in the server Link (`etc/link-lean-first-server.txt:1171`,
`etcdserver_bootstrapBackendMetaSnap: ?`), so it is a hypothesis of `wp_bootstrap`. No axiom statement names it:
`grep` of `Spec/` finds no `metaSnap.law`, and §13.10.7's scan finds that `bootBackend*`/`srvMetaSnap` reach no
axiom. The axioms carry only its consequence `#HmetaSnap` (with `∀ Ir'`), which review (c2) covered.

**Its strengthening.** It is now asked at every `Lk` and `Ir'`. That makes the linked results' hypothesis stronger,
which is the safe direction for trust. It matters only for the retirement, which needs it to be true. It is true
uniformly, by the same argument as before:
- `Lk` adds a conjunct to `consInv` and no transition: state moves still need `applyThread`;
- `Ir'` is framed by every hook and read;
- the conclusion `bootMetaAt` is about the hook keys' reads.

It is not a cross-world statement: its conclusion is an `IProp` about reads under the invariant, not a pure equation
about an opaque function.

**Verdict:** no axiom reaches it. Confirmed.

## 6. Other changes to an axiom's meaning beyond (P) + D1 + D2

I checked the diff `git diff origin/lean...HEAD` of the four `Spec` files, `InvBoot.lean`, `InvRestart.lean`,
`InvRunRes.lean` and `InvServer.lean`:
- **Quantifier scope.**
  - `Lk`/`Ir` are outer Lean binders in the three first-start specs. In `specUnserved` they come before `addrs`, which
    does not matter because they are independent.
  - In the restart they are inside each conjunct's `□ ∀`, so they are chosen per call. Each use needs its own
    `Lk.B ∗ ∀ γB, Ir γB`, so the persistent contract's reuse duplicates nothing.
- **Premises.** The two added resources are at the end of each precondition. Nothing was moved or removed, and no
  pure premise changed.
- **Posts.** Exactly three spots per `bootOk`/`bootOkR`: `#Hcons` at `Lk`, `#HmetaSnap`'s `∀ Ir'` (c2's), and `Hnew`'s
  `metaTMR … (Ir γB)`.
  - `consInv` occurs once in each, so the post has no second invariant at `applyN` with another link.
  - `Ir` occurs only in `Hnew`.
- **Type change `Ir : backend.BNames → IProp GF`** (D2). The premise is `∀ γB, Ir γB`, so the caller cannot target the
  fresh names. Taken at the open's own `γB`, it is one resource placed once.
- **`Rw`** is still `TRow.triv` in all four, and `srvMetaSnap` and the `specSnapM` premises reach no axiom.

**Verdict:** nothing beyond (P), D1 and D2.

## What was not tried

- No Go program or Lean counterexample was written. No gap survived step 3 of the skill, so step 4 had nothing to make
  real.
- No reach scan was rerun. §13.10.7's scan (21 pairs, all four axioms and no other) was taken as given; this review
  only grepped.
- Go was read at `8c28a4296`, not at the pin `d60ae0595`.
