# k8s-dist K11: the compactor protocol on the shared cluster

Design: `/shared/tmp/k10/DESIGN-K11-0.md` (K11-0, paper), Scope `/shared/tmp/k10/SCOPE.md` (K11 part). Revision law R-a
(user, 2026-11-29); `k8s.casOk` takes the round's `⧗ 1` (applied, approved).

## K11-1 (2026-11-30): `cinvD` and its laws

File: `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/CmpInv.lean` (defs tier).

### `keyHist_of_V` on paper (the design's one real pure lemma)

Statement (as proved; the design's had `KVExt σ₀ σ`, `σ₀.kvs = []` and empty start changes as premises, which the
proof does not need, and lacked the discipline, which it does):

    PfxChOk cmpP okC σ.changes → KeyHistV (pfxVH cmpP σ) C → KeyHist σ C

with `cmpP = compactRevKey`, `okC ch := ∃ val l, ch = .put compactRevKey val l`, and
`KeyHistV v C := (∀ s, keyValueV v.1 = some s → ∃ c ∈ C, s = fmtInt c 10) ∧
 (∀ rc ∈ v.2, ∀ ch ∈ rc.2, ∀ val l, ch = .put compactRevKey val l → ∃ c ∈ C, val = fmtInt c 10)`.

1. Current value. `keyValue σ k = keyValueV (pfxView cmpP σ)` (`keyValue_view`): `pfxView` filters `σ.kvs` by
   `cmpP <+: key`, `keyValueV` then by `key = k`; since `cmpP = k`, the conjunction of the two filters is the
   second (`k <+: k`). So the first conjunct of `KeyHist` is the first of `KeyHistV`.
2. Events. Let `r ≤ σ.rev`, `ev ∈ σ.revEvents r = evsOfRevM r (σ.at (r-1)).kvs (σ.changesAt r)`,
   `ev.kv.key = k`. By `evsOfRevM_mem` there is `c ∈ σ.changesAt r` with `c.key = ev.kv.key = k` and
   `c = .put k' v l → ev.kv.value = v`. `changesAt r` is `[]` or an element `cs` of `σ.changes`
   (`mem_changesAt`), so `c ∈ cs ∈ σ.changes`. `cmpP <+: c.key` (it is `k`), so the discipline makes `c` a put
   `.put k val l`, and `ev.kv.value = val`. And `c ∈ pfxOf cmpP cs`, a nonempty list, so some
   `rc ∈ chsFrom cmpP σ.compacted σ.changes = (pfxVH cmpP σ).2` has `c ∈ rc.2` (`mem_chsFrom`, induction on the
   list). `KeyHistV`'s second conjunct gives `val = fmtInt c' 10` with `c' ∈ C`. ∎

Revisions at or below `σ.compacted` have `changesAt = []`, hence no event: the base needs no hypothesis.

Kept by a round (`KeyHistV_cas`, `C ↦ rev :: C`): a lost round is the identity; a won one is the identity or
`σ.commit [put k (fmtInt rev) 0]`, whose view's key value is `fmtInt rev` (`casTxn_win_value`, `keyValue_view`) and
whose history is `pfxChs σ ++ chsFrom … [[put …]]` (`chsFrom_append`), the new entry's only change that put.

## START HERE (K11-3 handoff, 2026-11-30)

- Merged k12a at its green `807d11615b` (K10-21: R-a receipts in `kvPfxInvP`, `au1H`/`readAuH`, `kInvD`'s bound):
  merge commit `9bdb4a09ea`, no conflicts; rebuild of K10-20's 11 leaves: see "Builds" below.
- Receipts threaded (R-a), `dist/CmpInv.lean`:
  - `casAuD`: pre gains `⧗ 1`, passed to `kvPfxP_au1H` with `h1 := etcd_authlease.kvOpStep_rev_le_succ _`; the
    step's surplus `⧗ (σ.rev + 1 - (f σ).rev)` is dropped (the firing commits or is the identity).
  - `casOk_of_cinvD`: `casOk`'s round receipt goes into the conjunction's common `P` (each member's update of the
    `[∧list]` uses the same `⧗ 1`).
  - `putAuW`: `writerShare γk γ ∗ ⧗ 1 ⊢ kvOpAu1 …` (h1 discharged inside, the op is concrete).
  - new `clientKvOkNR cl γk` (`k8s.clientKvOk` at `dup = false`): at `dup = true` the client's `Put` needs its
    update persistent (`□?dup`), which a receipt-carrying update cannot be. The dist clients are `dup = false`
    (`EtcdClientDist`'s `kvAt`).
- `compactor/WriterAt`: Spec's client fact `clientKvOk cl γk` → `k8s_dist.clientKvOkNR cl γk` (internal spec, not
  linked: Forms decided); the proof takes each round's receipt at `Itoa`'s resolution (`wp_take_receipt`).
- New, CheckLog (design §4.1): `compactor/LogDefs.lean` (defs: `MonoFrom`, `LogM`, `LogOk`, `logAt`),
  `Spec/.../compactor/CheckLog.lean`, `Proof/.../compactor/CheckLog.lean`: checks (`-a`, 0 errors, no sorry).
- Checking (`lean-check -a`, kernel on): `dist/CmpInv`, `compactor/WriterAt`, `compactor/CheckLog`. Builds: merge
  rebuild 20261130-011533-3490984 (11 leaves, 14608 jobs, exit 0, `/shared/tmp/k11/build3-merge.log`); end build
  20261130-022113-3944490, 5364 jobs, exit 0, `/shared/tmp/k11/build4.log` (leaves `compactor.WriterAt`, `compactor.CheckLog`, `dist.CmpInv`).
- Next: `Sample.spec` (port `check.lean`: dist `Get` through `kv.Get.spec` on
  `isKv api Γ.kv false`, `revOk_lbD`, `readAu_checkD`; pre needs `kvInv γr Γ.kv`; its post `logAt v m ∗ ⌜LogOk m⌝`
  is what `compSvc`'s `Q` needs); then the Link entries (`WriterAt`, `CheckLog`, `Sample`) with RunCompactor (K12).

## K11-2 handoff (superseded by K11-3), 2026-11-30

- Done and checking (`etc/lean-check.py -a`, kernel on): `dist/CmpInv.lean` (all of K11-1: the laws listed in the
  K11-1 section below, plus `keyValue_viewH`, `cinvD_alloc`, the writer's prefix `cwP = "/k8sdist-compactor/"`
  with `okW` (none), `WNamesD`, `winvD` (`kvClientN.@"k8sw"`), `writerShare`, `winvD_alloc`, `putAuW`);
  `compactor/WriterAt.lean` (Spec and Proof: `writer`'s proof, the put through `putAuW`). Commits 4d93309fd2,
  4db2ceb868, 1bb397a5dc. Build of record 20261130-011328-3490026 (5359 jobs, exit 0, log `/shared/tmp/k11/build2.log`; leaves `compactor.WriterAt`, `dist.CmpInv`).
- Neither module is imported yet (tier cone 0): `WriterAt.wp_proof` goes into a Link (K11-3 / K12, with
  `RunCompactor`'s writer arm); `CmpInv` is reached through it.
- Forms decided in K11-2: `WriterAt.spec` takes `kvSame γk γkS` (client at a member's names, share at the
  cluster's), `cwP <+: key` and `key.length ≤ 2^20` (the put's size, `opSizeOk_opPutModel` at `K := 2^20`);
  `putAuW`'s post is `fun _ => True`; `cinvD_alloc` takes `σ₀`, `γh` as arguments and allocates only the flag.
- R-a (unchanged): `casOk_of_cinvD` drops `casOk`'s `⧗ 1`; when K10's receipts land in `kvPfxInvP`, pass it there
  (merge note). `putAuW` likewise takes no receipt.
- Next: K11-2's `CheckLog.spec` (design §4.1: `LogOk` pure, through `ParseInt` as `check.lean`), then `Sample.spec`
  (`check.lean`'s proof with `revOk_lbD` and `readAu_checkD`; needs `kvInv γr Γ.kv` in the pre), then K11-3.

## K11-1 handoff (superseded by K11-2), 2026-11-30

- State: paper proof of `keyHist_of_V` above (done). The Lean draft of all of K11-1's laws is written but **never
  checked**: `/shared/tmp/k11/CmpInv.lean.draft` (copy it to
  `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/CmpInv.lean`). It holds `cmpP`, `okC`, `keyValueV`,
  `KeyHistV`, `keyValue_view`, `mem_chsFrom`, `mem_changesAt`, `keyHist_of_V`, `KeyHistV_cas`, `pfxLocal_cas`,
  `cas_new_okC`, `CNamesD`, `seenOkD`, `keyOkV`, `histOkV`, `Wc`, `cinvD` (`kvClientN.@"k8scmp"`), `cmpShare`,
  `casAuD`, `casOk_of_cinvD`, `keyHistOk_of`, `keyReadOk_of_cinvD`, `readAu_checkD`, `revOk_lbD`.
- First: the initial build finished (build 20261130-001436-3101296, 12624 jobs, exit 0, log `/shared/tmp/k11/build1.log`; leaves k8s `dist.Results`, `compactor.Results`); then
  `etc/lean-check.py --packages=/shared/tmp/manifest-f5be.json <CmpInv.lean>` and fix errors top-down. Likely
  spots: `keyValue_view`'s `congr 3`, `pfxLocal_cas`'s `simp [tOpOf, txn.srvOps, txn.srvOp]` (mimics
  `kvOpStep_cas_win`), `cas_new_okC`'s `simpa`, the `kvPfxP_au1H`/`kvPfxP_seen` instance unification under
  `HeapGS` (see `StoreFire.kvPfxP_au1HG`).
- Forms decided (report them): `keyHist_of_V` takes `PfxChOk cmpP okC σ.changes` instead of the design's
  start premises (none needed; the discipline is, to make a key event a put); `KeyHistV`'s first conjunct is over
  `keyValueV` (transfers through `keyValue_view`); `cmpShare` omits `kvInv γr Γ.kv` (`revOk_lbD` takes it
  separately; K12's `cN` carries it in its cluster facts); own `seenOkD` on `CNamesD`.
- R-a: `casOk`'s `⧗ 1` is dropped in `casOk_of_cinvD` (as `casOk_of_cinv` does): `kvPfxP_au1H` on this branch
  takes no receipt. When K10's receipts land in `kvPfxInvP`, pass it there.
- Not started: `cinvD_alloc`, writer's `putAuW`, K11-2 (`Sample`, `CheckLog`, `WriterAt`), K11-3.
