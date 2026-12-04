# apply-viewrow: the configuration view's membership row (2026-12-04)

Branch `apply-viewrow/2026-12-04`, off lean `9806a2a3de` (pin `e50b44ef2`). For raft-bootpend
(#50, the 2026-12-04 12:33 post, (D); `/shared/tmp/coord-03/pm-c1-review.md` point 4, `notes/etcd-crash-pm.md` §2.2):
the etcd side now **stores** the raft view's membership instead of deriving it from `confAt`.
No statement of a top-level result, axiom, `sorry` or opaque changed; the prefix arm (`bootPfx`)
is not here.

**The row** (`InvCfgView.lean`), in the view the raft loop and the apply thread hand each other
(`srvCfgView` = `nodeConfig n … v ∗ ⌜srvCfgOk γs.raft.cfg (pre ++ L) v⌝`):
```lean
def srvCfgOk (V : GSet w64) (D : List EntryModel) (v : ConfigView) : Prop :=
  v.applied ≤ D.length ∧ v.membership = Membership.simple V ∧ ∃ W, … -- (the old dynamic part)
```
and it travels with the view: `dvCCPre`'s `some` arm gains `⌜v.membership = Membership.simple γs.raft.cfg⌝`
(from `srvCfgOk` in `dvView_cc`); `raftApplyCC` takes `⌜v.membership = Membership.simple γs.raft.cfg⌝`
after `⌜srvCCPre …⌝` and returns `⌜m' = Membership.simple γs.raft.cfg⌝` after the `*ConfState`.
`srvCfgOk_cc` (the dynamic mode's `RemoveNode`, unused, false with the row) was deleted.

**The four sites** now:
- `NodeBridge.raftApplyCC_of_isNode` (was :390): `confAt k v.membership` from the row (`Hrow0`) and
  `srv_confAt_simple` at `k`; no `nodeConfig_confAt`. The row after: `confAt_decided` at `k` with
  `confDecided k (apply o')`, `srv_confAt_simple` at `k + 1`, `confAt_agree` (`Hrow'`).
- `isRaftNodeIfc_of_isNode`, `Advance` without a snapshot (was :516): when `v.applied ≤ |delivered|`,
  the row and `srv_confAt_simple` at the delivered length; otherwise still `nodeConfig_confAt`'s `Hca`
  (the view's own index; with raft-bootpend this is the `none` arm's `confView`: use `nodeConfig_confView`).
- the same, `Advance` after a snapshot (was :626): `W = cfg` from the row; no `nodeConfig_confAt`.
- `EtcdServer__applyConfChange`'s `raft_cc` (was :153): `Hmb` is `raftApplyCC`'s row after.

**For raft-bootpend:** after merging, at `raftApplyCC_of_isNode` the row gives
`v.membership = simple cfg`, which is `bootPfx γ γ.bootLen` (to prove raft-side from
`bootVoters_bootLog`), so `bootPend_ne_full` refutes the boot disjunct
of `confView`/the new `ApplyConfChange` pre: pass the `confAt` disjunct with `Hck`. The `Advance`
`none` arm's second case takes `nodeConfig_confView`. When the prefix arm (§2.2) lands, the row
becomes `simple V` outside it and `bootPfx γ (max i |G|)` inside, in `srvCfgOk` and the two
`raftApplyCC`/`dvCCPre` copies.

**State (2026-12-04, ROW-2): built and gated, green.** Two fixes after the first build: the
no-snapshot `Advance` passes the row on (`⟨Ho1, Ho2, Ho3⟩`), and `dvView_cc` proves the row and the
delivered log as one frame goal (after `iframe` they are grouped). Full build on fk-lean2 at Perennial
e50b44ef2, build `20261204-162446-740745` (commit `64d368b513`): green. `etc/gates.sh` there: all passed
(trust base and collections equal to the baseline, tier 204 known, bounds 384, mode 462). Not merged
with lean: its pin moved to ce844c5f4 (lean 3ad3301c28); the merge and a rebuild at that pin come next.
