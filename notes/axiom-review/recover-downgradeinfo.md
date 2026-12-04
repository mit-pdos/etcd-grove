# Axiom review: `membership.RaftCluster.Recover.wp_proof` with the cluster lock's downgrade slot (`rcDgSlot`)

Date: 2026-12-04. Reviewed by the `axiom` skill, fresh, on branch `i85-dgver/2026-12-04` (helper h7 of the #85
lead), for condition 3 of coordinator-E's approval (#85 7398828516, "Q1"). Go code: the etcd fork at the pin of
project `etcd` (`d60ae05`, `.lake/go-src/etcd`): `server/etcdserver/api/membership/cluster.go:256-302`
(`UnsafeLoad`, `Recover`), `:798-819` (`DowngradeInfo`, `SetDowngradeInfo`), `NewCluster`'s literal (`:105-119`),
`server/storage/schema/membership.go:203-232` (`DowngradeInfoFromBackend`), `server/etcdserver/version/downgrade.go:42-55`
(`MustDetectDowngrade`), `server/etcdserver/apply/backend.go:298-304` (`DowngradeInfoSet`).

- Axiom: `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`; its triple
  `membership.RaftCluster.Recover.spec`, `Spec/.../membership/RaftCluster__Recover.lean` (text unchanged by the change
  but for a docstring sentence).
- What changed under it: `membership.rcLockInv` (and `rcLockInvG`), `Proof/.../membership/Defs.lean`, the invariant
  of `isRaftCluster`'s mutex, in the axiom's precondition, gained a last conjunct

  ```
  membership.rcDgSlot c := ∃ dp, c.downgradeInfo ↦ dp ∗ (⌜dp = null⌝ ∨ ∃ d : version.DowngradeInfo, dp ↦□ d)
  ```

  so `Recover`, which writes `c.downgradeInfo` under the lock, now owns the field while it holds the lock (until
  then it wrote a field no invariant owned: the caveat of `recover-translated.md`) and must give the slot back at
  `Unlock`.

## Verdict: SURVIVES

The new conjunct adds one obligation to the axiom (at `Unlock`, `c.downgradeInfo` is nil or points to a record no one
writes again) and one fact to its users (inside the lock, the same). Both are true of the Go code.

## Claims and the attacks tried

1. **`UnsafeLoad` re-establishes the slot.** `c.downgradeInfo = c.be.DowngradeInfoFromBackend()`
   (`cluster.go:259`). `DowngradeInfoFromBackend` returns `nil` when the `cluster` bucket has no downgrade key
   (`membership.go:209-211`), else `&d` of a local `var d version.DowngradeInfo` filled by `json.Unmarshal`
   (`:219-222`): a fresh heap object of type `DowngradeInfo` that only `c` holds. Either is a slot (`dp = nil`, or
   `dp ↦ d` persisted). Attack: make it return a pointer something else keeps writing. None exists: the object
   escapes only through the return.
2. **Nothing writes a record once it is in the slot (`↦□`).** Every write of a `DowngradeInfo` field or of
   `c.downgradeInfo` in `server/` (non-test) was searched: the only writes are the two pointer stores
   (`cluster.go:259`, `:817`); no `.Enabled =`/`.TargetVersion =` on a stored record. `DowngradeInfo()` returns a
   fresh copy (`:805`), so no reader gets the stored pointer; `Recover`'s log reads `Enabled`/`TargetVersion`
   (`:271-275`); `SetDowngradeInfo`'s `MustSaveDowngradeToBackend(d)` reads. Attack "too strong a persistent fact"
   (change the record through the API, read the old value): no API writes it.
3. **The other writers keep the slot** (not part of the axiom, but the invariant must be true of the whole program
   for the axiom's precondition to be satisfiable by the real cluster): `NewCluster`'s literal stores
   `&version.DowngradeInfo{Enabled: false}` (fresh; proved: `bootstrappedCluster.Finalize`, fresh path,
   `rcDgSlot_fresh`); `SetDowngradeInfo(d, _)` stores its argument under the lock, and the cluster contract's row
   for it (`apply.isClusterRest`, `Contracts.lean:625-629`, in the pending law `bootClusterRows`) takes `d ↦ di`
   whole from the caller, which the real method can persist; its one caller, `DowngradeInfoSet`
   (`apply/backend.go:298-304`), passes `&d` of a local. So the law stays provable for the real method.
4. **No new panic path.** The slot changes no premise of `Recover`: the downgrade-record decode panics
   (`membership.go:213-230`) are still excluded by `clusterImageOk` (unchanged, `membership-alarm.md`), and
   `Recover`'s `c.downgradeInfo != nil && c.downgradeInfo.Enabled` (`cluster.go:271`) dereferences only a non-nil
   pointer, which the slot (and Go) make a valid record. `MustDetectDowngrade` reads `c.version`, not
   `c.downgradeInfo` (`cluster.go:278`, `downgrade.go:42-55`).
5. **Interleavings.** All readers and writers of the field hold `c`'s mutex (`Recover`, `DowngradeInfo`,
   `SetDowngradeInfo` each `Lock`/`defer Unlock`); the slot is in the mutex's invariant, so a concurrent
   `DowngradeInfo()` sees either the old or the new slot, both valid.
6. **Cross-world.** `rcDgSlot` is spatial (a points-to of the field), with no pure equation about an opaque function
   of a pointer: the `crossWorld` shape does not apply.
7. **A client-built `isRaftCluster`.** A program can make the mutex with any invariant contents it owns; to put a
   record in the slot it gives up its points-to (persisted), so it cannot write the record afterwards, matching Go.
8. **The folded spec** (`Recover.specFolded`, PROPOSED, not an axiom): its owned case ends with `c.downgradeInfo ↦
   null` (images without a downgrade key: `clusterImageOk`), which `rcDgSlot_null` turns into the slot
   (`bootstrappedCluster.Finalize`, restart path); its shared case is `Recover.spec` (`specFolded_shared`), unchanged.

Not tried: a Go counterexample run (no gap was found to aim it at); the earlier attacks of `recover-translated.md`
and `membership-alarm.md` on the rest of the body, which this change does not touch (their verdicts stand: survives
since AR-8's fix).

## Effect on the trust base

The axiom's statement text is unchanged; the definition it reaches, `rcLockInv` (through `isRaftCluster`), gained
`rcDgSlot` (above; `rcDowngradeInfoAddr` a new address abbreviation). No axiom or `sorry` added or removed.
