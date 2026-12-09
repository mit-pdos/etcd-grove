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
- **`WalAbs.saved` carries the pending batch** (`Abs.lean`): a crash keeps the synced contents or the written,
  unsynced batch; the plan's `walReadCrash` at batch granularity.
- **Pending (coordinator, 2026-12-09):** the coupling may become an iProp CSL coupling (as xv6iris's log layer), the
  plan's §§2.3-2.5 under revision; `couple`/`couple_crash` in `Abs.lean` are provisional.

## `Abs.lean` (pure): no `sorry`
