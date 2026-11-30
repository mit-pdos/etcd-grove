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

## START HERE (K11-5 handoff, 2026-11-30)

- Done (the K12 plan's steps 0-2 below; commits 51f19f5c90, e30844f1a5, 31cdfc5f4a; each `lean-check -a`, 0 errors,
  no sorry, no axiom):
  - `NewOwn.spec`/`NewShared.spec` (`Spec/.../compactor/New{Own,Shared}.lean`) with proofs: pre the compactor package's
    init, `k8sClient K cl` with `∀ x ∈ K.kvs, kvSame x γk`, `clientKvOk`, `clientWatchOk`, `k8s_dist.cmpShare γk γ`
    (it gives the callee's `casOk`/`keyReadOk` at `recorded := True`: `casOk_of_cinvD`, `keyReadOk_of_cinvD`),
    `γk.cmp`, `γk.cret = 0`; `NewShared` also `levelTok 0` and `[∗list] ep ∈ K.eps, epOf ep γk True`. Post: the
    interface value `interface.mkOk (PointerType compactor.ty) #c` with `isCompactor c cl γk True γc ∗
    compactRevLb γc 0` (`NewShared`: of some `cl'`), what `Sample.spec` takes.
  - `k8s_dist.clientKvOkNR_of_kvClientAt` (`dist/CmpInv.lean`, new section `client`): `Γ.auth = false →
    kvClientAt cl api eps V Γ ⊢ clientKvOkNR cl Γ.kv`.
  - `compactor/DistLinked.lean` (linking by its name, `tier-check --check` ok, not in tier-linking.txt):
    `k8s_compactor.wp_{WriterAt,CheckLog,Sample,NewOwn,NewShared}` as the plan says (`client.v3.kv.wp_Get`).
- Forms decided: `NewOwn`/`NewShared` take `cmpShare` (the dist arms' fact) instead of `casOk`/`keyReadOk`; `NewOwn`
  takes no `levelTok` (as `NewCompactor`).
- Open for S7: `CompactorNode`'s arms must produce `clientKvOk`/`clientWatchOk`/`k8sClient K cl` from `ConnectRetry`'s
  spec (K12 S4) and the registry claims from the machine's `regAuth` (`epOf_alloc`).
- Build of record 20261130-030658-159247, 11714 jobs, exit 0, `/shared/tmp/k11/build6.log` (leaf `compactor.DistLinked`, the
  one `importers.py --leaves` gives for `CmpInv` and `DistLinked`; no warning in K11's modules).
- Next: K12 S7/S8 (not started here).

## K11-4 handoff (superseded by K11-5, 2026-11-30)

- Done: `Sample.spec` and its proof (`Spec/.../compactor/Sample.lean`, `Proof/.../compactor/Sample.lean`), commit
  805e9a90a5. Checks (`lean-check -a`, kernel on, 0 errors, no sorry); `LogDefs` gains `MonoFrom.mono`/`.snoc`.
  - Spec: pre `clientKvOkNR cl γk ∗ cmpShare γkS γ ∗ kvInv γr γkS ∗ isCompactor c cl' γkS (fun _ => True) γc ∗
    compactRevLb γc 0`, `kvSame γk γkS` (as `WriterAt`: client at a member's names, share at the cluster's); post
    `∃ m, logAt v m ∗ ⌜LogOk m⌝`. Callees: `CompactRevision`, `Stop`, `Background`, `WithTimeoutBackground`,
    `ErrAny`, `kv.Get.spec` (no ParseInt: `Sample` compares nothing).
  - Proof-local helpers (proof tier, names unique in `k8s_compactor`): `kvReadAu_same` (read update across
    `kvSame`), `wp_cliGetNR` (the client's `Get` with no options through `kv.Get.spec` at `dup = false`, post as
    `client_Get_st`'s), `LogM.ofLog`/`logAt_ofLog`, `Sample.len_pos(_nat)`.
- Build of record 20261130-024700-4116737, 5370 jobs, exit 0, `/shared/tmp/k11/build5.log` (leaves `compactor.Sample`,
  `compactor.CheckLog`, `compactor.WriterAt`; no warning in K11's modules).
- Next: the Link plan below ("K12: linking WriterAt, CheckLog, Sample"), starting with its step 0 (`NewOwn`/`NewShared`
  specs, the one K11-2 item not done) and step 1 (`clientKvOkNR_of_kvClientAt`).

## K12: linking WriterAt, CheckLog, Sample (plan, K11-4; no Lean yet)

No generated `Link.lean` covers `k8s/dist` or the compactor package's export.go: both link by hand in `*Linked.lean`
modules (linking tier by name), as `compactor/MainLinked.lean` and `dist/RunStoreLinked.lean` do.

0. **`NewOwn.spec`/`NewShared.spec`** (`compactor/export.go`'s wrappers, design table row K11-2, not done): from
   `k8s.NewCompactor.spec`/`k8s.StartCompactorPerEndpoint.spec` (as `apiserver.lean` calls them), post the
   interface value `interface.mkOk (PointerType etcd3.compactor.ty) #c` with `isCompactor c cl γk (fun _ => True)
   γc ∗ compactRevLb γc 0`, what `Sample.spec` takes. Spec/Proof pair each under `compactor/`; the shared arm's
   registry claims (`epOf`, from the machine's `regAuth`) as `apiserver.lean` threads them.
1. **`clientKvOkNR_of_kvClientAt`** (defs, `dist/CmpInv.lean` beside `clientKvOkNR`): `Γ.auth = false →
   kvClientAt cl api eps V Γ ⊢ clientKvOkNR cl Γ.kv` (the field from `kvClientAt`'s third conjunct,
   `isKv_of_kvClientAt`). With it, `CompactorNode`'s arms meet `WriterAt`/`Sample` at `γk = γkS = Γ.kv`
   (`kvSame_refl`).
2. **`compactor/DistLinked.lean`** (new, linking tier by its name; imports `WriterAt`, `CheckLog`, `Sample`, the
   NewOwn/NewShared proofs, `etcd3/Link`, `client/v3/Link`, `ClientPutGet`, `strconv.{Itoa,ParseInt}`, `time.Link`):
   - `k8s_compactor.wp_WriterAt := WriterAt.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof
     context.wp_ErrAny strconv.Itoa.wp_proof client.client_Put_kv_law_holds` (`wp_writer`'s callees);
   - `k8s_compactor.wp_CheckLog := CheckLog.wp_proof strconv.ParseInt.wp_proof`;
   - `k8s_compactor.wp_Sample := Sample.wp_proof k8s.compactor.wp_CompactRevision k8s.compactor.wp_Stop
     context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny v3.kv.wp_Get`
     (`client/v3/Link.lean:983`, needs `[HasExt reflectExt]`);
   - `wp_NewOwn`, `wp_NewShared` over `k8s.wp_NewCompactor`, `k8s.wp_StartCompactorPerEndpoint`.
   To check when writing it: the instances the three proofs' sections take (`HasExt idIssueExt`,
   `k8s.CompactorRegistry`, `compactor.Assumptions`, `sync.Assumptions`, `raft.v3.Assumptions`, `v3rpc.Assumptions`)
   are all in the dist assembly's context (K12 S8; `RunStoreLinked.lean`'s variable list is the model: it has
   `v3rpc`/`client` but no `compactor.Assumptions`, so S8 adds it).
3. **K12 S7 proofs take the specs, not the linked theorems** (import tiers): `CompactorNode.wp_proof` takes
   `WriterAt.spec`, `Sample.spec`, `NewOwn.spec`, `NewShared.spec` (and `ConnectRetry.spec`, `remote.Serve.spec`,
   `CallAll`'s); `RunCompactor.wp_proof` takes `CheckLog.spec`. The service's `Q i o := ⌜∀ l ∈ o, LogOk l⌝`
   (design §4.1) is what `Sample`'s post gives per log; `Wc.ovAt v o` must carry `logAt` of each element of the
   `[]comp.Log` (the decoded slice, `DecOut`), so `CheckLog.spec`'s `logAt v m` comes from the codec's decode spec
   (`compactorCodec.spec`, K12) and `LogOk m` from `Q`.
4. **S8** (`dist/CompactorLinked.lean` or the dist `Results`): `wp_CompactorNode := CompactorNode.wp_proof
   k8s_compactor.wp_WriterAt k8s_compactor.wp_Sample wp_NewOwn wp_NewShared …`, `wp_RunCompactor :=
   RunCompactor.wp_proof k8s_compactor.wp_CheckLog …`; then `MainReady`/`NodeMain`'s `cN`/`cO` hypotheses.
- Trust: none of this adds an axiom; `etc/tcb-report.py --check` should be unchanged until S8 links into a result.

## K11-3 handoff (superseded by K11-4, 2026-11-30)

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
