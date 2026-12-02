# One spec per function for `NewServer` and `Serve`: the plan (for #50)

From etcd-grove-03 (agent CS-1), branch `etcd-crash-t7/2026-12-01` @ `511e011716`, 2026-12-02. This answers Upamanyu's
ask (via coordinator-E, #50 08:42Z): one canonical spec each for `NewServer` and `Serve` instead of approving the twins
`NewServer.specC_dist`, `NewServer.specG_distK` and `Serve_distR.spec` (`notes/etcd-restart-axioms-packet.md`). It is
design and estimate only. No Lean changed. The pattern is bbolt's 2026-11-28 fold (G1, `notes/etcd-dist-d6.md` "G1"):
one spec generic in the mode, the old texts kept as instances, and one restated axiom (`storage.OpenBackend`, its plain
instance `OpenBackend.spec_plain` word for word).

## 1. Inventory

Spec paths are under `Spec/go_etcd_io/etcd/server/v3/etcdserver/` (in process) and `Spec/.../examples/etcd/dist/` (dist).

| Spec | Written out? | Status | Parameters | Users |
|---|---|---|---|---|
| `specGAtA on cmp` | yes, ~100 lines | **proved**: `wp_proofGAtA`, the first-start core (`Proof/.../NewServer.lean`, ~2.6k lines) | fresh dir; auth `on`, `cmp`; the caller's `γl` and `γa`; `bootstrapContractF R` | `specAtA`; restartN's first boots (`newServerMode.specF`) |
| `specGAt on cmp` | yes, a copy | proved: `wp_proofGAt`, from `GAtA` (`R = emp`, allocates `γa`) | as above, without `γa` | `specAt`, `MemberLessor` |
| `specG on cmp` | yes, a copy | proved: `wp_proofG`, from `GAt` (allocates `γl`) | as above, without `γl` | `spec`, `specM`; the diff source of `NewServer_dist` (`etc/dist-axiom-diff-allow.txt`) |
| `spec`, `specAt`, `specAtA` | no: `∀ cmp, specG* false cmp` | proved; each linked (`wp_NewServer{,At,AtA}`) | auth off | etcdstart's `newServerMode`, putget/k8s in process |
| `specM on` | no: `specG on false` | proved (`wp_proofM`) | compactor off | auth, auth3, authN, `StartMemberAuth` |
| `specR` / `specRAt` | yes (`NewServerR.lean`) | **proved**: `wp_proofRG`, the restart core (~2.9k lines); linked | graceful-stop image `srvDiskImageAt`; auth off, `cmp = false` | restartN, restart1 (`BuildServer.specRestart`) |
| `specC` | yes (`NewServerCrash.lean`) | **`sorry`, not linked**: `wp_proofC`, over `specRAt`. The `sorry` covers the image windows `i < σ.b`, `i < bootLen`, `σ.commit < i` | crash image `srvCrashImageAt`; auth off, `cmp = false`; post adds `nodeCrashTok`, `srvSnapKeep` on every path | `MemberCrashBoot` (a hypothesis) |
| `specG_dist on cmp` | yes, `specG` plus the diff | **axiom `NewServer_dist.wp_proof`** (approved) | as `specGAt` plus the network change | `BootDist`, `MemberNames`, `MainLogger` → `etcd-dist`, `putget-dist`, `k8s-dist` |
| `specG_distK on cmp` | yes, proposed (D3-2/3) | spec-tier draft; AR-3 refuted it, fixed by T1 | `specG_dist` plus the first-start keeps, loop in keep mode (`srvBuiltGK`) | none yet (P4) |
| `specC_dist` | yes, proposed (D3-1) | spec-tier draft; AR-1 SOUND WITH CAVEATS | `specC` plus the network change | none yet (P4) |
| `etcdstart.Serve.spec` | — | **proved** (`Serve.wp_proof`), in process | one text for both auth modes, incarnation-agnostic (takes views) | every in-process `Main` |
| `Serve_dist.spec` | — | **axiom `Serve_dist.wp_proof`** (approved) | `memberUp(On)L … (Γ.ls mid)`, so first incarnations only (Condition C) | putget/putgetk/server `Member` and adequacy (the same three collections) |
| `Serve_distR.spec` | — | proposed; AR-2 SOUND WITH CAVEATS (Condition L) | auth off, `.none`, any `γl` | none yet (P4) |

So there are four independent `NewServer` texts in process (`GAtA`, `GAt`, `G`, `R`/`RAt`) plus `C`. The other five
are abbreviations. There are two independent proofs, the first-start core and the restart core, matching Go's two
branches of `bootstrap` (`haveWAL`). The dist setting has one approved axiom per function, and the D3 line proposes
two more (`NewServerC_dist`, `Serve_distR`) plus a restatement (`specG_distK`).

## 2. The canonical `NewServer` spec

**The data-directory state** (new, in a defs module beside `InvCrashImage`): the image's witnesses are today's
binders of `specC`.
```lean
inductive DataDir (GF) | fresh
  | crash (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
          (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec)
```
**The statement** is `specGAtA`'s binders, pure premises and post. The arm-specific pieces are three dispatch
definitions (rows of one spec: PRINCIPLES "one spec, a gated row") and one keep row:
```lean
abbrev NewServer.spec (ds : DataDir GF) (on cmp : Bool) : Prop :=
  ∀ cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa R, <specGAtA's common pure premises> →
  dsCfgOk ds cfg U γ ρ on cmp →           -- fresh: bootCfgFresh, the bootKV start, noSnap→catch-up≥2^48;
                                          -- crash: on = false ∧ cmp = false, restartNames ρo ρ, ¬clusterNoSnap,
                                          --   ¬ForceNewCluster, the dedicated WAL dir the default
  {{ <common rows: Hpkg Htok Hfg Hlcp Hzlg Hvoff Hcfgro Hsrl Hidc … Hkvinv Hnet Hγn Haufit Hbuq Hdisk …> ∗
     dsBoot ds cfg U γ id ctxs N dir R ∗   -- fresh: bootstrapContractF R; crash: bootstrapCrashContract
     dsPre ds cfg γ id γd γl γa }}        -- fresh: wal.bootRes cfg (T1: walCrashTok inside walAreaFresh),
                                          --   nodeBoot ∗ raftState init ∗ nodeVacant, γd's empty map, Hlslot, Hγa;
                                          -- crash: srvCrashImageAt γ ρo id cfg.DataDir' S σ i A D mb M
    NewServer cfg
  {{ srv err, dsErrKeep ds γ id cfg ∗ R ∗  -- fresh: emp (B4 (ii) later: the areas back); crash: specC's tokens
     ((⌜srv = null ∧ err ≠ nil⌝ ∗ threadTok) ∨ ⌜err = nil⌝ ∗ threadTok ∗ ∃ … γrn …,
        dsBuilt ds … (rnWalTokLK γrn.wal (srvRAddr srv)) ∗   -- fresh: srvBuiltG on + srvBuildGap + leaseTTLRowR
                                                            --   + lease.srvInv; crash: srvBuiltR + srvInvAt recs
        <common post rows: srvServeStock … srvNetMember … srvStop.keep> ∗
        -- the keeps, ONE row for both arms (the generation's next crash):
        ∃ νk h cid jd J, ⌜γrn.node = γ ∧ γrn.id = id ∧ νk = γrn.walK ∧ h = γrn.wal.h ∧ <geometry>⌝ ∗
          srvSnapKeep γ id cfg.DataDir' ∗ srvDurKeep γ id νk h ∗ srvWalKeep h ∗
          osSpineDur jd [member, snap] J) }}
```
- **The keeps are always in the success post, in one text.** It is `specG_distK`'s row with AR-3's ties and T1's token:
  `srvWalKeep h` holds `walCrashTok (W := h.W)`, which the fresh arm gets from `walAreaFresh` through `bootOk`, and
  the crash arm from the image's crashed `walInv`. The token has one owner, as in the packet. The loop runs in keep
  mode in both arms (`srvBuiltG`/`srvBuiltRC` at `LW := rnWalTokLK`, G2-3's parameter); the stop's token is in
  `srvDurKeep`. **This strengthens the crash arm:** `specC` gives only `nodeCrashTok`/`srvSnapKeep`. The generation's
  keep slot (`srvKeepAt … (.restart o)`, `SrvKeep.lean`) asks for all four pieces, so a restarted generation's next
  crash needs them.
- **The variants are instances, or are deleted** (corollaries by instantiation and weakening, `<fn>.spec_X`):
  - `specGAtA on cmp` is `spec .fresh on cmp`. Its post's `srvBuiltG` comes from `srvBuiltGK` plus the stop's token,
    split off `srvDurKeep` (a separate conjunct `token νk.ν.stop`; then `rnWalTokL_keep` backwards), and the rest of
    the keep is dropped (affine).
  - `specGAt` and `specG` follow as today (allocate `γa`, `γl`). `spec`, `specAt`, `specAtA` and `specM` stay
    abbreviations.
  - `specR` is `spec (.crash …) false false` through `srvDiskImageAt ⊢ srvCrashImageAt` (stated in `specC`'s header,
    to be proved). `specRAt` is deleted (it becomes an internal lemma of the restart core).
  - `specC` is the crash arm with the keep weakened; it is deleted (its one user, P4, moves to the dist spec).
  - **Deleted with nothing in their place:** `specG_distK`, `specC_dist` (proposals only).
  - Goal: one written-out text instead of five. The four abbreviations stay as names, or are inlined where they are used (about 70
    code mentions of the variants' names and `wp_NewServer*`), whichever is cheaper.
- **The one proof:** `NewServer.wp_proof (ds) (on cmp) (hC : ds.isCrash → crashWindow.law) : NewServer.spec ds on cmp`,
  by cases on `ds`. These are Go's two `bootstrap` branches, the two cores becoming internal lemmas, not specs. The
  fresh arm is `wp_proofGAtA` plus the keep exports AR-3 listed (`token νk.tk` from
  `rnDurK_alloc_fresh`/`newRaftNode`, `nodeVacant_arm`, `osSpineDur` from `bootOk`). The crash arm is `wp_proofC`,
  whose `sorry` becomes the gated law `crashWindow.law` (its exact statement: the image outside the graceful window).
  A fresh-arm user discharges `hC` vacuously, so **no linked result gains a `sorry`**. `specR`'s corollary also needs
  the law, so restartN keeps `wp_proofRG` as its proof until the window is proved (T10/T4). That is a schedule
  constraint, not a second spec.
- **The dist axiom: ONE**, `NewServer_dist.wp_proof : ∀ ds on cmp, NewServer.spec_dist ds on cmp`. It restates the
  approved `NewServer_dist` as `NewServer.spec`'s text plus today's listed network deviations (`[π]`, `∃ γn` in the
  post, `Hpeers` + `noProxyEnv` for `netHttpOk`). The `pair` line in `etc/dist-axiom-diff-allow.txt` moves to
  `NewServer.spec`, so the gate checks that the axiom adds nothing but the network. It replaces `NewServer_dist`
  and the proposed `NewServerC_dist`/`specG_distK`. **Not zero:** the in-process proof cannot cover the dist setting
  until phase 7 S5 (rafthttp over the net extension), so the network rows stay a trust boundary. Its crash arm's
  in-process pair still rests on `crashWindow.law` (AR-1's caveat (a), unchanged).
- **Mode coverage:** the crash arm is `on = false ∧ cmp = false` (`dsCfgOk`), as `specC` and `etcd_safe`'s class
  (`ClusterStartC.lean`: auth off, `.none`, no compaction). Widening it later is a premise deleted, not a new spec.

## 3. The canonical `Serve` spec

In process, `etcdstart.Serve.spec` is already one spec: proved, both auth modes, and incarnation-agnostic (it takes
the member's views, and `srvLeaseRd` has the restart branch). No change.

In the dist setting there is ONE axiom, `Serve_dist.wp_proof`, restated: `Serve_dist.spec` with the binder `γl` and the
lessor tie **gated** where an axiom can read it:
```lean
  (Γ.auth = true ∨ Γ.kv.lm ≠ .none → γl = Γ.ls mid) →        -- lessor-name option (3)
  {{ … ⌜… ∧ (Γ.auth = true → grpcRepliesFit) ∧ …⌝ ∗          -- k8s KC-9's guard (§4)
     (if Γ.auth then memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm γl
      else memberUpL s ρ E₀ lg γn mid Γ.kv.lm γl) ∗ etcdAddrAt a Γ mid }} Serve s a {{ True }}
```
- Today's `Serve_dist` is the instance `γl := Γ.ls mid`. `Serve_distR` is the instance at auth off and `.none`
  (deleted). A first start other than the very first, and every restart, serves at its own `γl` (option (3), AR-2:
  no refutation).
- **Condition L** goes into the docstring verbatim: no axiom may read `Γ.ls`/`Γ.au` at auth off and `.none`. Any
  change that would (a lease axiom at `.none`, mode-agnostic lease axioms, `kvCongr` dropping `lm`) re-reviews the
  gate. **Condition C** stays: auth-on serving needs `memberUpOnL … (Γ.au mid)`, so restarted auth-on members remain
  outside it (`authNamesFreshD` needs the history at `[bootState]`). That is a scope edge, stated in the docstring.
- The graceful-stop route (`serve_dist`, `GracefulStop_dist`, the Go change) stays out (packet §4, route (c)).

## 4. Effects

- **P4 (`member_crash_boot`) and `clusterStartDCC`:** P4 takes two hypotheses instead of four: `NewServer.spec_dist`
  at `.fresh` and at `.crash …` (memberGen's two cases select `ds`), and `Serve_dist.spec` with or without the tie.
  The proof is the same; the instances are definitional. `clusterStartDCC`'s statement is unchanged. Its proof (P3 +
  P4) waits on C-I1 as before.
- **T1** (done, `f731c4ca70`): unchanged. Its `walAreaFresh`/`bootOk`/`Create.specSrv` texts become part of the fresh
  arm's precondition and contract. Upamanyu reviews them once, in the restated `NewServer_dist`, instead of in
  `specG_distK`.
- **G2** (done, G2-1..G2-3): unchanged. The canonical post states the keep-mode `LW` in both arms; the
  in-process users take `K = false` after recombining the token (above).
- **k8s's premise changes** (`k8s-crash-scope/2026-12-01`, KC-8/KC-9): the canonical dist texts carry both,
  `"%Haufit" ∷ ⌜on = true → authRecordsFit⌝` in `NewServer.spec_dist` and `Γ.auth = true → grpcRepliesFit` in
  `Serve_dist`, with AR-4's/AR-5's caveats in the docstrings. **Observation:** on that branch `NewServerDist.lean`'s
  `Haufit` changed but `etc/dist-axiom-diff-allow.txt` did not, while in-process `specG` keeps it unconditional. So
  `etc/dist-axiom-diff.py --check` (in `etc/gates.sh`) should flag it. The fold needs either a listed deviation or the
  same guard in process (only if the in-process proof does not use `authRecordsFit` at auth off; not checked).
  Whichever lands second rebases onto the other; the edits are a few lines each.
- **Trust base:** `NewServer_dist.wp_proof` and `Serve_dist.wp_proof` are restated (their names stay, and their texts
  change: the user's approval). Two axioms before and after; with the twins it would have been four. `etc/tcb-baseline.txt`
  and the three collections change only by text. One re-review (`axiom` skill) of the two restated texts replaces
  AR-4 on `specG_distK` and the planned reviews of `NewServerC_dist`/`Serve_distR`.

## 5. Estimate (agent sessions; riskiest first)

1. **The fresh arm's keeps proved in process** (risk: the construction must hand out `srvDurKeep`/`osSpineDur`; AR-3's
   internal exports; `wp_proofGAtA`'s post at keep-mode `LW`; the backend's crash record `dbCrashKeep` is **not** in
   the keep and waits on C-I1, as today): **1.5-2.5**. A first scratch check that the token split
   (`srvDurKeep ⊢ token νk.ν.stop ∗ …`, `rnWalTokL_keep` backwards) gives `specGAtA` from the new post: **0.25**.
2. **The statement:** `DataDir`, `dsCfgOk`/`dsBoot`/`dsPre`/`dsBuilt`/`dsErrKeep` (defs), `NewServer.spec`,
   `Serve_dist` restated, and the two axioms' texts and docstrings, as spec-tier drafts (as the D3 drafts): **0.5**.
   The axiom review (one `axiom` skill run on both): **0.5**.
3. **The crash arm in process:** `wp_proofC` over the canonical post (the stronger keep: `srvDurKeep`/`srvWalKeep`
   from the image's crashed `walInv` and the loop at keep mode in `srvBuiltRC`), with the `sorry` turned into
   `crashWindow.law`; `srvDiskImageAt ⊢ srvCrashImageAt`: **1-2**.
4. **The fold:** `wp_proof` by cases; the variants as corollaries (`specGAtA`/`GAt`/`G` instances, `specR` once the
   window law is proved, otherwise kept on `wp_proofRG`); the deletions; the Link and `etc/link-lean-first-server.txt`;
   the `pair` line; the users: **1**.
5. **The dist side:** the axioms restated; P4 over the two (with P3, after C-I1): **0.5** for the switch alone.

Total: **5-7 sessions**, about the same as completing the twins route (G2 is already done, `specG_distK` would still
need AR-4, and the crash arm's keep would still be owed), with one text left to maintain.

**What can proceed before Upamanyu answers:** step 2 as drafts (spec-tier `abbrev`s, no axiom, as D3's), the 0.25
scratch check of step 1, and step 1 itself (internal lemmas and a stronger internal post, no trust change). Steps 3
and 4 change no trust either, but they delete approved names' users, so they wait for the decision. Step 5 is the
restatement itself: his.

## CS-2: drafts (2026-12-02, agent CS-2 of etcd-grove-03)

Spec-tier and defs-tier drafts of steps 1 (scratch check) and 2; no existing spec, axiom or trusted text changed, no
`axiom`/`sorry`/`opaque`. Statements are in the files (generated from today's texts by `/shared/tmp/cs2/gen_ns.py`,
`gen_nsd.py`, `fixserve.py`, so they are the originals with only the listed edits).
- **Scratch check (§5 step 1): holds.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/DataDir.lean` (defs): `DataDir`
  (`fresh` | `crash ρo S σ i A D mb M`), `srvKeepRow γ id dd γrn` (the one keep row: `srvSnapKeep` and `∃ νk h cid jd J`,
  AR-3's ties, `srvDurKeep`, `srvWalKeep`, `osSpineDur`), and proved: `srvKeepRow_stop` (keep row ⊢ `token
  γrn.wal.stop ∗ (∃ x, nodeCrashTok γ.cl id x) ∗ srvSnapKeep`), `rnWalTokL_unkeep`, `srvBuiltGK_unkeep` (stop token ∗
  `srvBuiltGK` ⊢ `srvBuiltG`), `srvBuiltRK_unkeep` (stop token ∗ `srvBuiltRC .off … rnWalTokLK` ⊢ `srvBuiltR`).
- **Canonical in-process `NewServer`:** `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerCanonical.lean`:
  `NewServer.specArmF on cmp` (`specGAtA`'s text, `srvBuiltG` → `srvBuiltGK`, `∗ srvKeepRow γ id cfg.DataDir' γrn` after
  `srvStop.keep`), `NewServer.specArmC ρo S σ i A D mb M` (`specC`'s text at the image's witnesses, `srvBuiltR` →
  `srvBuiltRC .off … (rnWalTokLK γrn (srvRAddr srv))`, the keep row on success, `specC`'s two tokens moved into the
  error arm), `NewServer.specCanon (ds : DataDir) on cmp` (`match ds`: fresh arm; crash arm under `on = false → cmp =
  false →`). **Proved corollaries:** `NewServer.specCanon_GAtA : specCanon .fresh on cmp → specGAtA on cmp` and
  `NewServer.specCanon_C : (∀ ρo S σ i A D mb M, specCanon (.crash …) false false) → specC`. `specGAt`/`specG` follow
  from `specGAtA` by the existing `wp_proofGAt`/`wp_proofG` (proof tier). Left: the arms are two texts under `match`,
  not yet factored into dispatch rows (`dsCfgOk`/`dsBoot`/`dsPre`/`dsBuilt`/`dsErrKeep`; the common rows are verbatim
  the same); `specR`'s corollary (needs `srvDiskImageAt ⊢ srvCrashImageAt`). The in-process fresh arm keeps
  `authRecordsFit` unconditional (whether the in-process proof needs it at auth off is unchecked; §4).
- **Canonical dist `Serve`:** `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDistCanonical.lean`:
  `etcd_dist.Serve_dist.specCanon` = `Serve_dist.spec` with binder `γl`, premise `(Γ.auth = true ∨ Γ.kv.lm ≠ .none →
  γl = Γ.ls mid)`, `Γ.kv.lm γl` in both `memberUp(On)L`, and `(Γ.auth = true → grpcRepliesFit)`; Conditions L and C in
  the docstring. **Proved:** `Serve_dist.specCanon_inst : specCanon → Serve_dist.spec` (at `γl := Γ.ls mid`, `K := false`).
  **Changed 2026-12-02 (P4-9, decided by etcd-grove-03):** a binder `K : Bool` (the run's keep mode), the auth-off row
  `etcdstart.memberUpLK K … Γ.kv.lm γl` instead of `memberUpL`: after a keep-mode `Start` (a crash boot, `K = true`)
  the stop right is at `srvStopReqK true` (`srvStopReq ∗ token w`), which no lemma turns into `memberUpL`'s
  (`srvStopRight` sealed; P4-8's finding). `memberUpLK`, `memberUpLK_false`, `memberUpLK_req` and the converse
  `memberUpL_K` are in `MemberLessor.lean` beside `memberUpL`. A definition asserted by no axiom (P4's hypothesis
  only), so no trust change; the axiom `Serve_dist.spec` stays on `memberUpL` (= `memberUpLK false`).
- **Dist `NewServer` (fresh arm only):** `Spec/.../examples/etcd/dist/NewServerDistCanonical.lean`:
  `NewServer.specArmF_dist on cmp` = `specG_distK`'s text with `"%Haufit" ∷ ⌜on = true → authRecordsFit⌝`. Not done:
  its crash arm (`specC_dist` with the keep row), the `DataDir` dispatch, and `specArmF_dist → specG_dist` (the same
  proof as `specCanon_GAtA`). The k8s guards were written from the plan's §4 text, not re-read from
  `k8s-crash-scope/2026-12-01` (not fetched: CS-2's budget); check them against that branch.

## CS-3 (2026-12-02, agent CS-3 of etcd-grove-03)

CS-2's "Not done", with AR-6's caveats (`/shared/tmp/ar6/verdict.md`: both dist drafts SOUND WITH CAVEATS) folded
in. Drafts only: no `axiom`/`sorry`/`opaque`, no existing spec, axiom or trusted text changed. Checked by `etc/lean-check.py -a` (0 errors, all three files); build 20261202-150946-1990777 green.
- **Guards vs `k8s-crash-scope/2026-12-01`** (fetched, `19c56e5151`): the two guard expressions were already the
  branch's (`"%Haufit" ∷ ⌜on = true → authRecordsFit⌝`, `(Γ.auth = true → grpcRepliesFit)`); their comments (KC-8 with
  AR-4's C2; KC-9 with AR-5's C1-C3) are now copied verbatim into `NewServerDistCanonical.lean` and
  `ServeDistCanonical.lean` (checked by `diff` against the branch). The branch changed no `specC_dist` and no
  `etc/dist-axiom-diff-allow.txt` line.
- **The dist crash arm and dispatch** (`NewServerDistCanonical.lean`): `NewServer.specArmC_dist ρo S σ i A D mb M`
  = `specC_dist` with exactly `specArmC`'s edits of `specC` (keep-mode `srvBuiltRC .off … rnWalTokLK`, `srvKeepRow`
  on success, the two tokens on the error arm), `authRecordsFit` unconditional (AR-6 N2); `NewServer.specCanon_dist
  ds on cmp` (`match`, crash arm under `on = false → cmp = false →`). `specArmF_dist` now ends in the named
  `srvKeepRow` (AR-6 N1) instead of the inline row. **Proved:** `NewServer.specCanon_dist_G : specCanon_dist .fresh
  on cmp → specG_dist on cmp` (AR-6 N3) and `NewServer.specCanon_dist_C : (∀ …, specCanon_dist (.crash …) false
  false) → specC_dist`.
- **`Serve_dist.specCanon`** (AR-6 S1, S2, S4): Condition L moved into the spec's docstring with its dependencies
  (`kvCongr` keeps `lm`; `lease.bootCfg` forces `lm = m`; `etcdSvcRest` has no law; no ungated reader of `Γ.ls`),
  Condition C beside it; a comment after AR-5's verbatim block extends the guard's argument to auth-off restarts
  and later first starts. **Open, AR-6 S4 (concerns the approved `Serve_dist`):** mixed clusters (an auth-off and
  an auth-on member sharing raft names): an auth-on member's committed `AuthEnable` would falsify the auth-off
  member's never-refusing KV entries; AR-6 believes `kvInv` and `kvInvOn` cannot both hold over one log's ghost
  state, unverified. A future review should settle it.
- **Factoring the arms' shared rows: not done (not cheap).** The arms differ in binder order (`ctxs`, `γd`, `γl`,
  `γa`, `R` in the fresh arm only), premise lists (32 vs 38 in process) and post shape; dispatch rows would mean
  rewriting four texts and re-proving the four corollaries. Leave for step 2's final form.
- **In-process `authRecordsFit` at auth off: needed.** `NewServer`'s proof passes `Haufit` to
  `auth.NewAuthStore.wp_proof` (an axiom, premise `⌜authRecordsFit⌝` unconditional) at either mode
  (`Proof/.../etcdserver/NewServer.lean:1021`, `NewServerR.lean:1156`): `NewServer` builds the auth store whatever
  the mode. So `specArmF` keeps it unconditional, and the fold of KC-8 needs a listed `dev` line in
  `etc/dist-axiom-diff-allow.txt` for the `NewServer_dist` pair (or a mode-indexed `NewAuthStore` premise: a trust
  change). Note: the guarded dist text is then not an instance of anything provable in process at auth off; it
  rests on AR-4's argument (an auth-off store stays at its boot contents).
- **Plan step 1 (the fresh arm's keeps in process): not started** (budget).

## CS-4 (2026-12-02, agent CS-4 of etcd-grove-03): step 1's survey, STOPPED at an unsourceable keep

Survey first, as briefed: where each piece of `srvKeepRow γ id cfg.DataDir' γrn` (`DataDir.lean`) comes from in
`NewServer.wp_proofGAtA`'s fresh run, and the internal change it needs. No Lean changed.

| Piece | Source today | Change needed |
|---|---|---|
| `srvSnapKeep γ id dd` | `snapDir_init` (`NewServer.lean:1276`) makes `snapDirKeep (snapDirOf dd) γd γn.N.img (snapRmM γt)`; `snapDirKeep_handle` at `:1280` keeps the handle and **drops** it (`-`) | keep it; `snapRmM γt` unfolds to `fun j => monoNatLbOwn γt …`; `γn.N.img = srvImageM γ.authOn γ` and `γ.snapLoc id = some γd` (`Hsloc`, `:1268`) to check. Internal. |
| `rnDurInvK γ id νk h` | `bootstrappedRaft.newRaftNode`'s post (`rnDurInvK γr cv.ID' γw.walK h`) | none |
| `token νk.tk` | `rnDurK_alloc_law_holds` returns it; `rnDurK_alloc_fresh` **drops** it (`InvWalCrashSteps.lean:741`, the last `-`) | `rnDurK_alloc_fresh`'s post gains `token νk.tk`; `newRaftNode`'s join and post gain a fresh-only row (the restart's `rnRestartAllocK.law` drops it too: e.g. `rnBootKeep bt γr id νk := match bt with fresh => token νk.tk ∗ nodeCrashTok γr.cl id νk.x | restart .. => emp`, the crash arm's later). Internal. |
| `nodeCrashTok γ.cl id νk.x` | `nodeVacant_armD` (`bootstrappedRaft__newRaftNode.lean:88`) **drops** it; `nodeVacant_arm` gives it at the same `x`, and `νk.x = x` (`rnDurK_alloc_fresh`'s pure post) | use `nodeVacant_arm`; same row as above. Internal. |
| `token νk.ν.stop` | `newRaftNode`'s `token γw.wal.stop`; in the post it is inside `srvBuiltG`'s `rnWalTokL` | `srvBuiltG_keep` (`ServerOnK.lean`) splits it off: the post states `srvBuiltGK`. Internal. |
| `srvWalKeep h`: `walInv`, `osSharedInv h.R` | persistent, inside `storage.walOpen h 1`'s `walAreaOk` (`WalRecs.lean:167`, `wal/CreateDefs.lean:119`) | a persistent copy before `NewStorage` takes the share. Internal. |
| `srvWalKeep h`: `walCrashTok` | `wal.bootOk_startK`'s last conjunct (T1); `NewServer.lean:473` **drops** it | keep it. Internal. |
| geometry `h.dir = srvWalDirOf dd`, `h.md = walMetaEnc id cid` | `⌜h.dir = cfg.DedicatedWALDir'⌝` (bootOk_startK) with `wal.bootRes`'s equation (sealed; a law to export, or `bootCfgFresh`); `walMetaIs h id cid` | small laws. Internal. Not checked further. |
| geometry `(h.r, h.jr) ∈ h.R`, `IsUnder h.r h.dir` | `walAreaFresh`'s `InArea a.r a.dir "wal"`; whether `walOpenedH`/`wal.bootOk` carries it through `wal.Create.specSrv` is **not checked** | possibly a `wal.bootOk` fact (trusted-ish: `Create.specSrv` is an unproved hypothesis). |
| **`(dd, jd) ∈ h.R`, `h.r ≠ dd`, `osSpineDur jd [member, snap] J`** | **none.** `bootOk` holds no spine. Worse: `memberAreasFresh d = walAreaFresh (srvWalDirOf d) ∗ dataAreaFresh d` (`storage/WalAreaFresh.lean:76`), and the two halves choose **independent** file-system instances and roots (`walAreaFresh`'s `a.ext, a.R`; `dataAreaFresh`'s own `∃ S ok has R j h`), and `dataAreaFresh` says only `osPathS R d (own 1) j`, not that `d` is a root. So from `NewServer`'s precondition the data directory is not provably among the WAL's roots, its spine is not at `h`'s instances, and `specArmF`'s `osSpineDur` (at the spec section's ambient `[ExtSemantics Fs.fsExt]`, tied to neither area) is not derivable at all. | **A design step false in Lean: hard stop.** Options below. |

Even with the instances tied, the spine itself needs `bootstrap`'s proof to export it: `TouchDirAll(cfg.MemberDir())`
(`bootstrap.lean:159`) and `TouchDirAll(cfg.SnapDir())` (`bootstrapSnapshot.lean:87`) sync the parent, and
`crash/MemberCrash.lean`'s `osPathDur_root`/`osPathDur_child`/`osSpineDur_snoc` (proved, but in the dist crash
directory: they move down to a defs module) build `osSpineDur` from their posts; `bootOk` gains the row. Internal, but
`bootstrap`'s proof and `bootOk` (approved `NewServer_dist` premise through `bootstrapContract`) are touched: same
review as T1.

**The adequacy does tie them**: `lib/etcdstart/WalAreas.lean`'s `walAreasFresh_boot` builds both halves at the one
`R` and the ambient instances, with `hrjd : (d, jd) ∈ R` (the data directory a root) and `hrj` the WAL root's. So the
tie is true where the areas are made; only the precondition forgets it.

**Options** (recommended (B)):
- **(A) Weaken the keep row**: the spine at the data area's own instances and roots (`∃ S ok has Rd jd J, ⌜(dd, jd) ∈
  Rd⌝ ∗ osSpineDur (S…) jd [member, snap] J`), drop `(dd, jd) ∈ h.R` and `h.r ≠ dd`. Still needs `dataAreaFresh` to say
  `d` is a root (`(d, j) ∈ R`, which the adequacy has), a text change of the same kind, and pushes the tie onto the
  generation's crash law (`MemberBoot`/`MemberCrash` use the spine at the WAL's `R`: `snapClaims_new`, `notInArea`), which
  then has no source either. Not recommended.
- **(B) T1-like restatement of `memberAreasFresh`** (inside `wal.bootRes`, so the approved `NewServer_dist`'s `Hwdf` text
  changes, as T1 did): `memberAreasFresh d := ∃ a : WalA GF, walAreaFresh' a (srvWalDirOf d) ∗ ∃ jd, ⌜(d, jd) ∈ a.R ∧ d ≠
  a.r⌝ ∗ dataAreaFresh' at a's instances and roots`; the keep row's `osSpineDur` at `h.ext/h.semOk/h.has` (a draft-only
  change to `srvKeepRow`/`specArmF`, which today quantify the ambient instances). Adequacy: `walAreasFresh_boot` already
  has every fact (one `R`, `hrjd`, `hrj`, the roots distinct by `RootsOk`). Then `bootOk` gains the spine row (and the
  WAL root facts if `walOpenedH` lacks them), exported by `bootstrap`'s proof. Estimate: the restatement and adequacy
  0.5 session; `bootstrap`'s spine export 0.5-1; then the in-process keeps (the internal rows above) 1-1.5.
- **(C) Drop the spine from the keep** and have the generation re-derive it at the crash from `bootOk`-free facts: none
  exist (the crash law needs the names durable before the crash). Not viable.

**What can proceed without the decision** (all internal, no trust change): the token exports (`rnDurK_alloc_fresh` +
`token νk.tk`, `nodeVacant_arm` in `newRaftNode`'s fresh case, the fresh-only post row), keeping `walCrashTok` and the
`walAreaOk` copy and `snapDirKeep` in `wp_proofGAtA`, and stating its post at `srvBuiltGK` with the stop's token beside
it. `specArmF` itself cannot be proved until (B) (or another option) is decided.

## CS-5 (2026-12-02, agent CS-5 of etcd-grove-03): the token exports done; `wp_proofGAtA`'s keeps handed on

Done (internal, no trust change, no statement of a top-level result):
- `rnDurK_alloc_fresh`'s post gains `token νk.tk` (`InvWalCrashSteps.lean`).
- `rnBootKeep γr id νk bt` (`InvNodeStart.lean`): `token νk.tk ∗ nodeCrashTok γr.cl id νk.x` at `fresh`, `emp` at a
  restart. `bootstrappedRaft.newRaftNode.spec`'s post gains `rnBootKeep γr cv.ID' γw.walK bt` (a stronger post);
  its proof's fresh case arms with `nodeVacant_arm` (the token kept; `νk.x = x`).
- `NodeStartSpec`'s post (`NodeStart.lean`, the fresh composition) gains `token γw.walK.tk ∗ nodeCrashTok
  γw.node.cl γw.id γw.walK.x`, passed through by `NodeStartLinked.lean` (`NodeStartSpecR` drops the restart's `emp`).
  `NewServer.wp_proofGAtA` drops both at its `hNS` call (`NewServer.lean:543`, the last two `-`): item 3's sources.

Item 4 (geometry), checked: `h.md = walMetaEnc id cid` is `walMetaIs` (`Hwmeta`, definitional). `h.dir = srvWalDirOf
dd` is **not** in `wp_proofGAtA`'s context: only `h.dir = cfg.DedicatedWALDir'` (`HwDir`); the equation
`cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'` is `BootParts.lean:304`'s, inside the sealed `wal.bootRes`, not
handed to `NewServer`: an export from `bootstrap`'s contract (same review as (B)), or the keep row states
`h.dir = cfg.DedicatedWALDir'`. `(h.r, h.jr) ∈ h.R` and `IsUnder h.r h.dir`: **not** in `wal.bootOk` (its body is
`walOpenedH`, `walPurgeRight`, `walCrashTok`; `walAreaOk` has no geometry): a `bootOk` row, so with (B).

Item 3 (not started: the proof is 2.6k lines; the insertion points, for the next agent):
- statement: `NewServer.wp_proofGAtA_keeps` = today's theorem renamed, conclusion an inline copy of `specGAtA` whose
  success arm has, right after the pure conjunct, a partial keep row `srvKeepRowP γ id cfg.DataDir'
  cfg.DedicatedWALDir' γrn` (new def in `DataDir.lean`: `srvSnapKeep` ∗ `∃ νk h cid, ⌜γrn.node = γ ∧ γrn.id = id ∧
  νk = γrn.walK ∧ h = γrn.wal.h ∧ h.dir = wd ∧ h.md = walMetaEnc id cid⌝ ∗ rnDurInvK ∗ token νk.tk ∗ nodeCrashTok ∗
  srvWalKeep h`), `srvBuiltG` unchanged (its stop token split by the consumer with `srvBuiltG_keep`); then
  `wp_proofGAtA` the corollary (same hypotheses, the post's keep conjunct dropped: `icases` the success arm `⟨%Hn,
  Htk, %γA, …, %Hp, -, Hrest⟩`).
- sources: `walCrashTok` at `:473` (the last `-` of `bootOk_startK`'s pattern); `walInv`/`osSharedInv` from
  `Hwalo : storage.walOpen hw 1` (unfold, `walAreaOk` persistent) before `hNS` takes it at `:540`; `token tk` and
  `nodeCrashTok` at `:543`; `snapDirKeep` at `:1280` (`snapDirKeep_handle`'s `-`: duplicate `Hsdk` first or split
  it so the handle stays), with `γn.N = srvNet γ` (`Hγn`) for `γn.N.img = srvImageM γ.authOn γ` and `Hsloc`;
  `γm := γt` (`snapRmM γt j = monoNatLbOwn γt (j+1)` by `unfold snapRmM`).
- provide it at `:2196` (after `isplitr · icases HM …`): `isplitl [Hkeep]`. Carry `Hkeep` (assembled once all
  pieces exist, after `:1280`) through the 900 lines in between; watch every `isplitr [..]`/`rotate_left` whose
  continuation is the left goal.

## CS-6 (2026-12-02, agent CS-6 of etcd-grove-03): `NewServer.wp_proofGAtA_keeps` proved, `wp_proofGAtA` its corollary

Done (internal, no trust change, no statement of a top-level result; `NewServer.specGAtA`'s text unchanged):
- `srvKeepRowP γ id dd wd γrn` (`DataDir.lean`, defs tier, section `keepP`, free of the file system extension's
  instances): `srvSnapKeep γ id dd ∗ ∃ νk h cid, ⌜γrn.node = γ ∧ γrn.id = id ∧ νk = γrn.walK ∧ h = γrn.wal.h ∧
  h.dir = wd ∧ h.md = walMetaEnc id cid⌝ ∗ srvDurKeep γ id νk h ∗ srvWalKeep h`: `srvKeepRow` without the spine
  and the root geometry, the WAL directory as the proof has it (`wd := cfg.DedicatedWALDir'`). The stop's token is
  in it (`srvDurKeep`'s), so the post's built part is `srvBuiltGK`.
- `srvKeepRowP_row`: `srvKeepRowP γ id dd (srvWalDirOf dd) γrn ∗ ⌜(dd, jd) ∈ h.R ∧ (h.r, h.jr) ∈ h.R ∧ h.r ≠ dd ∧
  IsUnder h.r h.dir⌝ ∗ osSpineDur jd [member, snap] J ⊢ srvKeepRow γ id dd γrn` (at `h := γrn.wal.h`): what (B)
  supplies, plus `cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'` (`BootParts.lean:304`, sealed in `wal.bootRes`).
  `srvKeepRowP_stop` (the stop's token out), `storage_walOpen_keep` (an open share's `walAreaOk` with
  `walCrashTok` gives `srvWalKeep`, the share kept). The three `*_unkeep` lemmas moved into `keepP` (they never
  used the extension's instances; `NewServer.lean` has none).
- `NewServer.wp_proofGAtA_keeps` (`NewServer.lean`): the old proof, its conclusion an inline copy of `specGAtA` with
  `srvBuiltGK` and `srvKeepRowP γ id cfg.DataDir' cfg.DedicatedWALDir' γrn` after the arm's pure conjunct. Changes:
  `bootOk_startK`'s `walCrashTok` kept and `storage_walOpen_keep` applied to `Hwalo`; `Hwmeta` persistent;
  `hNS`'s two crash tokens kept; the loop's share built as `rnWalTokLK` (the stop's token not spent there);
  `snapDirKeep_handle`'s keep kept; `Hkeep` assembled right after it and framed at the post.
- `NewServer.wp_proofGAtA` (same hypotheses, same statement): from `_keeps`, `srvKeepRowP_stop` then
  `srvBuiltGK_unkeep`.

Build: full 20261202-155441-2323276 green; TCB `--check` matches (370/0/89).

Next: decision (B) (spine, root geometry, the WAL directory's equation from `bootstrap`'s contract), then
`specCanon`'s fresh arm from `_keeps` with `srvKeepRowP_row`.


## CS-7 (2026-12-02, agent CS-7 of etcd-grove-03): (B) STOPPED before any Lean change: the area's roots do not reach `h`

Briefed: implement (B) (`memberAreasFresh` with the data area at the WAL area's instances and roots, `(d, jd) ∈ a.R ∧
d ≠ a.r`), then `bootOk`'s spine row and root geometry, then `specCanon .fresh`. Checked first whether (B) actually
delivers `srvKeepRow`'s facts at the server's `h := γrn.wal.h`. It does not:

- `srvKeepRow` (`DataDir.lean:51`) needs `(dd, jd) ∈ h.R`, `(h.r, h.jr) ∈ h.R`, `h.r ≠ dd`, `IsUnder h.r h.dir`, all
  about **`h`**, the WAL `wal.Create.specSrv` returns. Its post (`Spec/.../storage/wal/CreateSrv.lean`) ties `h` to the
  precondition's area only by `h.dir = dir` (in `walOpenedH`) and the crash token at `h.W`: the area is inside
  `walAreaFresh`'s `∃ a`, so `h.R = a.R`, `h.r = a.r`, `h.jr = a.jr` are not stated, and T1's own record says so
  (packet §3, "T1, as done", item 2: "`h.toWalA = a` cannot be stated across them"). `wal.bootOk`'s docstring too:
  "a faithful `bootstrap` hands on `walAreaFresh`'s, though the post ties only `h.dir` to it".
- The instances are not the problem: `HasExt.sem_eq` pins `ExtSemantics fsExt` (`FsCtx.eq`, `backend/InvBbolt.lean:164`;
  `FsSemOk`/`HasExt` are proofs), so `h.ext = a.ext` = the data area's, whatever they are.
- The roots are: `Fs.Roots` is data, and two `osSharedInv R`, `osSharedInv R'` (the same namespace `osShN`) cannot be
  opened together to compare `R` with `R'`. So with (B) alone `(dd, jd) ∈ a.R` and the spine (in `a.R`'s tree) hold,
  but nothing says `a.R = h.R`; `(h.r, h.jr) ∈ h.R` and `IsUnder h.r h.dir` have no source at all (`walOpenedH`,
  `walAreaOk`, `walPurgeRight` carry no root geometry).
- `wal.Create.specSrv` is an unproved hypothesis of the server's `Link.lean` (`h_wal_Create_Srv`, #15's): changing its
  post is a trust-base change beyond (B) and T1. Hard stop; nothing implemented, no Lean changed.

**Proposed (B'), for the decision** (the smallest change that makes (B) deliver; true of Go, provable by #15):
1. `walAreaFreshA (a : WalA GF) (dir)` := today's `walAreaFresh` body at `a` (T1's text, unchanged), and
   `walAreaFresh dir := ∃ a, walAreaFreshA a dir` (definitionally today's).
2. `wal.Create.specSrv` quantifies the area outside the triple and returns it: `∀ lg dir mp id cid (a : WalA GF),
   {{ … ∗ walAreaFreshA a dir }} Create … {{ … ∃ h, ⌜h.w = w ∧ h.toWalA = a⌝ ∗ walOpenedH … ∗ walPurgeRight h ∗
   walCrashTok (W := h.W) }}`. Stronger than today's (today's follows by eliminating the pre's `∃ a`). True of Go: `Create`
   opens the WAL over the area; `h` is a ghost choice, and #15's proof picks `h := {a with w, γ, md, γh, inj}`.
3. (B) as approved, written with `walAreaFreshA`: `memberAreasFresh d := ∃ a, walAreaFreshA a (srvWalDirOf d) ∗ ∃ jd,
   ⌜(d, jd) ∈ a.R ∧ d ≠ a.r⌝ ∗ <dataAreaFresh's body at a.ext, a.semOk, a.has, a.R, jd>`.
4. Internal from there: `bootFs.walPart`/`bootstrapNewWAL.spec` carry `a` (stronger post `h.toWalA = a`); `wal.bootOk`
   gains `⌜(cfg.DataDir', jd) ∈ h.R ∧ cfg.DataDir' ≠ h.r ∧ (h.r, h.jr) ∈ h.R ∧ IsUnder h.r h.dir ∧
   cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝` (from `walAreaFresh`'s `InArea`, `RootsOk` via `osPathS`) and the
   spine row from `bootstrap`'s two `TouchDirAll`s (plan as CS-4). Adequacy: `walAreasFresh_boot` has every fact.
   Packet §3 then records three before/afters: `memberAreasFresh`, `wal.Create.specSrv`, `wal.bootOk`.

Alternative without touching `Create.specSrv`: (A) of CS-4 (the keep row's spine and data root at the data area's own
roots, no `h.R` facts), which pushes the tie onto the generation's crash law (`MemberCrash`'s `snapClaims_new`,
`notInArea` use `h.R`), where it has no source either. Not recommended. Recommended: (B').

## CS-8 (2026-12-02, agent CS-8 of etcd-grove-03): the arms parameterized by their keep rows; the crash-aware law as their slot instance

Decision (etcd-grove-03): P4-2's option (ii), one `NewServer` text. Done:
- **The arms over the keep rows.** Each canonical arm is now a `K` form whose keep-dependent rows are parameters
  `(Pre Ok Err)`: the fresh arms `NewServer.specArmFK on cmp Pre Ok Err` (in-process, `NewServerCanonical.lean`) and
  `NewServer.specArmF_distK` (dist, `NewServerDistCanonical.lean`), with `Pre cfg γ id ρ γd` (in place of `Hwdf`,
  `Hnboot`'s raft rows and `Hsdir`; `Hnboot` is now `nodeBoot` alone), `Ok cfg γ id γrn` (the success post's last row,
  was `srvKeepRow`), `Err cfg γ id` (an error-arm row); the crash arms `specArmCK`/`specArmC_distK … Pre Ok Err` with
  `Pre cfg γ id` in place of `Himg`'s `srvCrashImageAt`, the same `Ok`, and `Err` the error arm's two tokens.
  `specArmF`/`specArmC`/`specArmF_dist`/`specArmC_dist` are the instances at today's rows (`abbrev`s); the four
  corollaries (`specCanon_GAtA`, `specCanon_C`, `specCanon_dist_G`, `specCanon_dist_C`) stay proved.
- **`srvKeepInv` carries the two credits** (decision (2)): its body is `£ 2 ∗ ∃ ph, …` (it had no users).
- **The law** `NewServer.crashAware_dist.law ds on cmp` (`NewServerDistCanonical.lean`, spec tier, an `abbrev …
  : Prop`): `∀ L γph kr Kb Kbc`, the dist arm at `ds` with the slot's rows: fresh `Pre` = `⌜kr = srvKeyF ρ⌝ ∗
  wal.bootResK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗ srvKeepInv … kr γph L ∗ srvKeepPh γph ½ (.first false false
  false)`; crash `Pre` = `∃ νk h γm γd, ⌜kr = srvKeyR ρo νk h γm D ∧ γ.snapLoc id = some γd⌝ ∗ srvCrashImageRest …
  γm ∗ srvKeepInv … ∗ srvKeepPh γph ½ (.restart false)`; both `Ok` = `srvKeepPh γph ½ (.restart true) ∗
  srvKeepRowF γ id dd γrn` (`srvKeepRow`'s pure facts), `Err` = `∃ ph, srvKeepPh γph ½ ph`. New helper definitions
  beside it: `walAreaFreshK` (the fresh WAL area without its crash token), `wal.bootResK`, `srvCrashImageRest`
  (`srvCrashImageAt` without `nodeVacant`, `raftState S` and `snapDirKeep`, at the key's `γm`), `srvKeepRowF`.
- **Open, for whoever discharges the law (A):** (a) the fresh arm's WAL area in `wal.bootResK` and the slot's
  `srvWalKeep h` are not tied (`a.W`/`a.R` vs `h`): the slot's `.first` content says only `h.dir = srvWalDirOf dd`;
  a proof needing the tie strengthens `srvKeepAt`'s `.first` rows or the law's `Pre`; (b) the crash arm's split of the
  image (`srvCrashImageRest` drops `raftState S`/`nodeVacant`, assuming the boot moved raft's durable state into the
  slot's `srvDurKeep`, P4-2's reading) is P4-2's text made definite, not yet checked against a restart proof; in
  particular `srvFilesCH` stays in the image while the slot holds `srvWalKeep` (WAL file ownership to check);
  (c) `Ok` keeps only `srvKeepRow`'s facts, so the success post's stop token (in `srvDurKeep`) is in the slot: the
  plain canonical triple from the law needs the slot opened at the end (B4 §3.1).
