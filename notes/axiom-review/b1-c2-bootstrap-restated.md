# Review (c2): the four `bootstrap.wp_proof*` axioms restated by d6 §13.10 (caller's `Lk`/`Ir`), in-depth

Reviewer: non-author, 2026-12-05, branch `b1rev-c2/2026-12-05` off `origin/imgrow4/2026-12-05` (`5e3208e36e`).
Method: the `axiom` skill. I read the claims in §13.10.1-2 against the current Lean definitions, read the Go, and
tried to build a counterexample. Go: `.lake/go-src/etcd`, which is checked out at `8c28a4296` and not at the pin
`d60ae0595`. The functions cited are the same there, but its `server.go` line numbers are one lower than the pin's
(`mvcc.New` is at `:366`, not `:367`; `SetTxPostLockInsideApplyHook` at `:409`, not `:410`). No Lean was built and no
Lean file changed. The texts reviewed are the proposed ones (§13.10.2), not the tree's, because nothing is applied yet.

Axioms: `bootstrap.wp_proofOne` (`bootstrapOne.lean:80`), `wp_proofUnserved` (`bootstrapUnserved.lean:91`),
`wp_proof_dist` (`bootstrapDist.lean:116`) and `wp_proofRestart` (`bootstrapRestart.lean:100`, both conjuncts of
`bootstrapRestartContract`, `InvRestart.lean:1041`).

## Verdict

**All four survive: no counterexample.** No choice of `Lk`, `Ir` or `Ir'` makes a post say something false of real
etcd, and none makes a no-panic triple provable for a program that panics. The new parts of each post are either
taken directly from the new premises or quantified over in a wand that only frames them. None of them is about what
Go does.

**But the texts as written cannot be proved by the proofs these axioms are meant to retire into.** I found two
defects. Both are about provability, not soundness, and both make §13.10.3's reasoning ("framing makes them generic
in `Lk`"; "`Hnew`'s `Pk` at `Ir d`… nothing of Go") wrong:

- **D1: a single `∀ s, Lk.IL s` is used up once, and bootstrap moves `consInv`'s state at least twice after
  allocating it.**
- **D2: `Ir d` names the backend's location `d.be`, but `OpenBackend` fixes `Pk` before the location exists.**

The retirements are real, not hypothetical:
- `bootstrap.wp_proofOne` retires into `bootstrap.specOne_of_spec` of the proved `bootstrap.wp_proof`
  (`BootOneDefs.lean`).
- `wp_proofRestart` retires into the `Link`'s `wp_bootstrapRestartContract` (`bootstrapRestartContract_of_core` over
  the proved `bootstrap.wp_proofRestartBranchAt`/`RecoverAt`) once its `links_pending` entries are proved
  (`bootstrapRestart.lean:90-93`).

Landing §13.10 as written would leave those proofs unable to reach the restated statements. Each defect has a fix
that keeps (P) and stays monotone (below).

## 1. Where each piece sits (the same in all four)

| piece | position | who chooses |
|---|---|---|
| `Lk : TLink GF`, `Ir : mvcc.KBReal → IProp GF` | outer Lean `∀`. In the restart they sit inside each conjunct's `□ ∀ …`, so they are chosen per call. | caller |
| `(∀ s, Lk.IL s) ∗ (∀ d, Ir d)` | precondition, top level, consumed (not persistent) | caller supplies |
| `Lk` in `#Hcons : inv applyN (consInv γA Rw Lk)` | post, success arm. Inside an invariant, as `∗ Lk.IL s` at the invariant's existential state `s`. `Hthr`'s half pins that state to `⟨m0.1, m0.1, 0, false⟩`; in `bootOkR` the first field may also be `0`. | caller's `Lk`; the axiom's `s` |
| `Ir d` in `Hnew` | post, success arm. Under `newPostK`/`bootNewPool`, inside `isBackend`'s batch-lock invariant `batchLockInv γA (metaTMR … (Ir d))`, at the post's own `∃ d` | caller's `Ir`; the axiom's `d` |
| `∀ Ir'` in `#HmetaSnap` | post, under `□`, in a wand. `Ir'` is the parameter of the wand's left side `isBackend … (metaTMR … Ir')` | whoever uses the wand (the server, later) |
| `srvMetaSnap`, `specSnapM` `∀ Ir'` | proved specs' premises (no axiom; the reach scan in §13.10.6 agrees) | — |

On the error arm both premises are lost. That is harmless, because they are ghost resources.

## 2. Direction

- **New ⊢ old: checked.**
  - At `Lk := TLink.triv`, `Ir := fun _ => True` the premises are free.
  - `consInv … triv` is `consInv … ∗ True`, and `metaTMR … True` is `metaTMR … ∗ True`. Both are equivalent to
    today's, so the invariant's and the lock's contents agree up to `⊣⊢`. `inv_iff`, and non-expansiveness of the
    definitions in their `IProp` argument, carry this through `inv`/`isBackend`.
  - At `Ir' := True`, `HmetaSnap` is today's.
- **So the restatement claims more.** The extra claim is uniformity in `Lk`, `Ir` and `Ir'`.
- **Can a choice make the post claim something false?**
  - *`Lk`.* The post states `Lk.IL` only at the invariant's current state. When the post is reached, that is `Hthr`'s
    state, and the premise covers every `s`. Afterwards no axiom moves `consInv`'s state. Every name that can is
    mentioned only by these four axioms (§13.10.6, and a `grep` of `Spec/`: besides them only the proved
    `recoverSnapshot.spec`). The hook and read predicates in the post (`isBackendHooks`, `isCI`, `applyMeta`,
    `applyMetaAt`'s `isMetaBackend … (bootView γ)`) take their atomic updates from the caller. They do not open
    `applyN` themselves: `bootView` (`InvApply.lean:790`) is supplied by `read_boot_au`, a proved lemma. So every
    later state change is the caller's proof, which has to re-establish `Lk.IL` itself.
    - An `Lk` that is not stable under bootstrap's own steps cannot falsify the post, because the post never claims
      `Lk.IL` of an intermediate state.
    - Semantically, the resource `r` the caller gives (`r ⊨ Lk.IL s` for every `s`) can sit in the invariant
      throughout, and it satisfies every intermediate state too. This is exactly D1: true in the model, not derivable
      in the logic.
  - *`Ir`.* `Ir d` is held once, as part of the batch lock's resource. Nothing in the post reads it:
    - the hooks get `Pk` under the lock and give it back;
    - `applyMetaAt`'s unlocked reads hold `token γ.pend ∗ metaSlot`, not `Pk`;
    - `Close` returns `W ∗ Pk` once (`bDBOutM`).

    `Ir` is not required to be timeless. That is not new exposure: `backend.New`/`OpenBackend` already take any
    `Pk : BNames → IProp GF` (`InvOpen.lean:127`), so any client can already put an arbitrary proposition into a batch
    lock.
  - *`Ir'`.* The wand's conclusion is about reads of committed meta keys. In the model it holds uniformly:
    - it depends on `metaTMR`'s `hkOwn`/`metaIs` rows and the mirror, which are still present beside `Ir'`;
    - a backend whose `Pk` has an unsatisfiable `Ir'` has a lock that is never free, so no commit changes the keys.

    `Ir' := False` gives nothing. Such an `isBackend` needs `Pk` produced at the open (`openPre`'s fresh-names
    update), which no caller can do.

## 3. Still true of Go?

These are checked against `bootstrap.go` in the checked-out source.
- **`bootstrapBackend` (`:255-305`):**
  - `ci := NewConsistentIndex(nil)`, then `NewBackendHooks(…, ci)`;
  - `be := OpenBackend(cfg, beHooks)`, whose commits run the hooks, and the hooks save `ci`;
  - `ci.SetBackend(be)`;
  - `CreateMetaBucket`, then `ci.ConsistentIndex()` (the load).
- **The restart recovery:**
  - `recoverSnapshot` (`:449`) runs `RecoverSnapshotBackend` (`storage/backend.go:106-118`);
  - if the snapshot index is at or below the stored index, it returns the old backend; otherwise it calls
    `oldbe.Close()` and `OpenSnapshotBackend`;
  - `recoverSnapshot` then calls `ci.SetBackend(be)` again, and `ConsistentIndex()` only if `beExist`.
- **What none of these do.** None of them reads or writes anything the caller's `Lk`/`Ir` could describe: they are
  ghost parameters. The only Go-facing question is the one review (c) §4 settled: whether the server's instance can
  prove `kbIcLaw_srvICF`. That is the server's untrusted proof, as §13.10.3 says.
- **The post-lock hook.** It is installed after `mvcc.New` (`server.go:409/366` here, `:410/:367` at the pin), so it is
  not run during `bootstrap`. `bootstrap`'s own commits run `beHooks` only.
- **The recovery's choice of which open gets `Ir`.** `i < σ.b` decides it in advance: Go takes the snapshot branch
  (`snapshot index > ci`, with `ci = 0` when there is no file). So the proof can give `Ir` to the second open and `True`
  to the first.

**A counterexample was attempted and not found.** I tried three kinds of attack:
- **An `Lk` that depends on the state.** Example: `Lk.IL s := if s.k = 0 then token γ1 else token γ2`, supplied as
  both tokens. The post claims only `Lk.IL` at the final state, and the caller covered that.
- **An `Ir` that the post would duplicate.** The post never holds two copies: the recovery's old backend is not at
  `Ir`.
- **An `Ir'` that unlocks extra reads.** `applyMetaAt` returns no part of `Pk`.

None of them gives a provable triple for a panicking program. No program was written: no gap survived to step 4 of
the skill.

## 4. The defects (provability)

### D1: `∀ s, Lk.IL s` is consumed once, but bootstrap moves `consInv`'s state at least twice after allocating it

- **What the proved `bootstrapBackend.wp_proof` does** (`bootstrapBackend.lean:140-250`):
  - It allocates `consInv` at `⟨0, 0, 0, false⟩` (`consInv_alloc`, `:140`). This has to come *before* `OpenBackend`,
    because the hooks proof `hooksOk_server_fut` takes `#Hinv` (`:161-163`). Go's hooks hold `ci` from the start.
  - It moves the state to `⟨0, m0.1, 0, false⟩` at `ci.SetBackend` (`wp_ci_swapBoot`, `:189-192`).
  - It moves it to `⟨m0.1, m0.1, 0, false⟩` at the load (`wp_ci_getAt`, `:247-250`).
  - The restart's recovery path moves it again (the second `SetBackend`/load, `:718-745`).
- **Why that breaks the restated text.** Each move closes `consInv` at the new state (`consInv_close`), so the proof
  needs `Lk.IL s'`. The restated precondition gives one non-persistent `∀ s, Lk.IL s`. The logic lets the proof
  instantiate it once, at allocation, and nothing turns `Lk.IL s₀` into `Lk.IL s₁`.
  - With the `token γ1`/`token γ2` link above, the proof cannot get `token γ2` after giving `token γ1` to the
    invariant, although the model would allow it.
- **Where §13.10.3 goes wrong.** It says the steps "only frame `Lk.IL`, and only at states the caller has covered".
  Framing keeps `Lk.IL s₀`, which is not what the close needs. It also says allocation is at `⟨0, m0.1, 0, false⟩`; it
  is at `⟨0, 0, 0, false⟩`.

**Fix (keeps (P), monotone): a state-free boot part of the link.** The server's `srvLink` already has this shape:
`dghostVar γw ½ none ∨ published-arm s`.
```lean
structure TLink (GF) where
  B  : IProp GF                    -- the boot part, state-free
  IL : ApplyState → IProp GF       -- the live part
  tlB : Timeless B
  tl : ∀ s, Timeless (IL s)
-- consInv keeps `(Lk.B ∨ Lk.IL s)`; the four preconditions take `Lk.B` instead of `∀ s, Lk.IL s`
```
- Bootstrap's moves keep the left disjunct.
- At `B := True`, `IL := True` it is today's.
- The server takes `B := dghostVar γw ½ none` and `IL := latePub ∗ ixLinkAt`.
- `kbIcLaw_srvICF` refutes `B` by `latePub`, as §13.10.4 step 4 already does.

An alternative that keeps `TLink` unchanged is a guard the caller lends and gets back. The precondition becomes
`G ∗ □ (∀ s s', G -∗ Lk.IL s -∗ G ∗ Lk.IL s') ∗ (∀ s, Lk.IL s)`, and the post returns `G`. The server takes
`G := dghostVar γw ½ none`, its own half, which refutes the published arm. This is heavier; I prefer the
`TLink` field.

### D2: `Ir d` names `d.be`, but `OpenBackend` fixes `Pk` before the backend's location exists

- **Why the open cannot supply it.** `Hnew`'s lock resource is `fun γB => batchLockInv γA (metaTMR … γB d.P (Ir d))`,
  with `d : mvcc.KBReal` and `d.be` the backend's location (`Hbe`). The open's specs take
  `Pk : BNames → IProp GF` together with a fresh-names update `∀ γ, hkOwn ∗ bFresh ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗ …`
  (`openPre`, `InvOpen.lean:127`; `OpenBackend.lean:71-77`, `newBackend.lean:39`; the same in `RecoverSnapshotBackend`).
  The location is returned only afterwards (`bootstrapBackend.lean:165-170`, `as %b %γB`). So `Pk` cannot mention
  `d.be`.
- **Why the post cannot be adjusted afterwards.** `isBackend`'s lock and hooks are invariants over `Pk`, fixed at the
  open, so there is no adjusting `Pk` once `b` is known.
- **The other fields are not a problem.** `d.gx` is allocated before the open (`hWA`, `:144`), and `d.P` is
  `bootP …`.
- **Not a soundness issue.** In the model the lock invariant is made after Go allocates `b`.
- **Where §13.10.3 goes wrong.** It says the batch-lock resource "is made at `boot_create`, from the open's fresh-names
  update". That is exactly where `d.be` is not yet available.

**Fix: index the row by the backend's names.**
- Take `Ir : backend.BNames → IProp GF`, precondition `∀ γB, Ir γB`, and post `fun γB => batchLockInv γA (metaTMR … γB
  d.P (Ir γB))`. This fits inside `Hnew`'s existing `fun γB`.
- The server's `srvRow` then quantifies the backend in its published arm, `∃ bk, ⌜bk.γB = γB⌝ ∗ …`. That arm is built
  at the first `writes_done`, when `bk` is known. Its pending arm already ignores the backend (`fun _ => γp0`).
- Monotone at `fun _ => True` as before.

## 5. The alternatives (§13.10, the candidates table)

I agree that (1), (2) and (3) fail for the stated reasons:
- (1): `kv`, `γm` and `d` exist only after `bootstrap`. D2 shows that even `d.be` is not available at the open.
- (2): saved propositions agree only under `▷`, and the law takes no step.
- (3): the row's contents are not timeless, and `γ.st`'s halves are owned by `consInv` and the apply thread.

(N) works but puts server content into the axioms. (P) is the right choice once D1 and D2 are fixed.

## 6. Before landing

1. Apply D1's and D2's fixes to §13.10.1-2. These are the posts' texts and the preconditions `Lk.B`, `∀ γB, Ir γB`.
2. Restate the proved `bootstrap.spec`, `bootstrapBackend.spec` and `recoverSnapshot.spec`, and the restart cores,
   alongside the axioms. Check that `bootstrap.specOne_of_spec` and `bootstrapRestartContract_of_core` still reach the
   restated statements. This is the check that would have caught D1 and D2.
3. The fixes change no other axiom. `TLink` and `metaTMR` still reach only these four (§13.10.6), so this review
   covers the fixed texts too, provided the fixes are as above.
