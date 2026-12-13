# `auth.NewAuthStore.wp_proof` after #89 steps 1d.0 and 1d.1

**Retired (2026-12-10):** the axiom `auth.NewAuthStore.wp_proof` was deleted (dead: nothing used it; branch
`nas-delete/2026-12-10`, coordinator-E #92 7591800611; ledger 2026-12-10).

Review by the `axiom` skill, 2026-12-05: fresh, by a non-author, of branch `i89-1d01` (`3aa54eb233`, the
one commit after `7cc3369eb3`), at the etcd pin of `.lake/go-src/etcd.proph` (`server/auth/store.go`).
Reading only: no Lean run, no new Go test (both changes only remove claims, so there is nothing new
to run against Go; the earlier reviews' tests cover what is left).

Changes reviewed (`git diff 7cc3369eb3..HEAD`):

1. **1d.0** `apply.adminAdmitted (_M) : Prop := False` (`etcdserver/apply/Contracts.lean`; was
   `M.isOn = false`, so only the mode `off` changes: `isOn .any = isOn (.on _) = true` already made it
   `False` there). It is the first conjunct of the pre of every admin clause of `apply.isAuthStore`
   and `isAuthStoreAdmin` (`AuthEnable`, `AuthDisable`, `Authenticate`, the 13 user/role requests via
   `authReqContract(N)`), which the axiom's post reaches through `authApplyOk stl RD` =
   `authApplyOkM .off` (`etcdserver/SnapRO.lean`).
2. **1d.1** the pre's write-back budget `ownToks d.γB.wb 2` -> `ownToks d.γB.wb 4`
   (`Spec/.../auth/NewAuthStore.lean`); the server's `authKitIn M d` now holds two `wbTok`s in the
   modes other than `on` too (`etcdserver/AuthSrv.lean`), and `authStoreKit_off` joins them to the kit's
   two.

## Verdict

**Survives; both changes only remove claims.** No trusted statement became stronger, and no closed
result loses a case it used. Nothing false found.

## (a) Polarity: every user of `adminAdmitted`

`grep -rn adminAdmitted Proof Spec` (non-comment uses):

| where | position | effect of `False` |
|---|---|---|
| `Contracts.lean` `authReqContract`, `authReqContractN`, `isAuthStore`'s `AuthEnable`/`AuthDisable`/`Authenticate` clauses; `AuthDerive.lean` `isAuthStoreAdmin` (same clauses) | first conjunct of a triple's **pre**, the triple inside a persistent predicate | the triple is trivially true. In `NewAuthStore`'s **post** (via `authApplyOk`) this makes the axiom claim less. |
| `Spec/.../apply/applierV3backend__{AuthEnable,AuthDisable,Authenticate,User*,Role*}.lean`, `authApplierV3__{UserGet,RoleGet}.lean` | pre of **proved** specs (`theorem … .wp_proof`, none in `etc/tcb-baseline.txt`) | those specs become vacuous; no soundness effect. |
| `apply/Chain.lean` `reqFacts` (the admin methods' request facts), the `resp0Methods` clause of the applier contract (line 2414) | premise of proved applier clauses | vacuous; the applier's admin dispatch is never entered with a satisfiable pre. |
| `AuthDerive.lean` `isAuthStoreAdmin_on`, `Contracts.lean` `adminAdmitted_on` | proved lemmas | still proved (now by `False`). |

No occurrence is in a negative position of a post (no `¬ adminAdmitted → …`, no disjunction).

**Axioms and trusted premises that reach it.** The four auth axioms (`etc/tcb-baseline.txt`:
`NewAuthStore`, `AuthInfoFromTLS`, `newTokenProviderJWT`, `redactToken`): only `NewAuthStore`'s spec
reaches `isAuthStore`. Every other `Spec` file naming `isAuthStore`/`authApplyOk(M)`
(`authStore.WithRoot`, `EtcdServer.applySnapshot`, `apply.{CheckTxnAuth, checkLeasePuts(Keys),
checkPutAuth, checkTxnPermission, checkTxnReqsPermission, newAuthApplierV3}`) is the spec of a proved
theorem: where `isAuthStore` is in their pre, the weaker predicate makes them claim more, and the
build re-checks them. The axioms whose text could reach the server's views, `etcd_noRefusal` and
`etcd_noOtherRefusal` (`v3rpc/NoRefusal.lean`, `isServerReq`/`isServerReqM` on the left of `⊢`, where
a weaker conjunct would be a stronger claim): traced by hand, their views do not reach `isAuthStore`
or `reqFacts`: `srvReqFieldsAt(M)` holds `isReqAuth` (no admin clause), `waitInv(M)` (`reqWaitR` ->
`resultΨ` -> `resultIsW`, `entryWit`: result shapes, no store contract), `srvIndexInvs(M)`
(`srvAppliedBody(M)`: indices and logs), `srvRaftNode`, `kvInv`, `kvCertInv`, `srvMintInv`,
`idGen`/`srvFloorFact`; `srvAuthBound` holds `isReqAuthBound` (the request side). The named premise
`authSchemaSrv` (`AuthSnapKit.lean:155`) names none of `authKitIn`, `isAuthStore`, `authApplyOk`. The
`Auth_*_dist` axioms of `examples/etcd/dist` are at `Γ.auth = true` and do not name `adminAdmitted`.

**Do closed results lose content?** No. In the modes `on` and `any` the definition was already
`False`, so nothing changes there (the auth-on admin path, `AdminOn`/`AdminChain`/`AuthSteps`, uses its
own step contracts, not these clauses). In the mode `off`, the server's per-request premise `rqOk`
admits no auth request (`Chain.lean:356-370`, every `.auth*` kind `False`), so no closed result applied
an off-mode admin clause; the build confirms it (the diff's only proof change is
`authApplierV3.RoleGet`'s dead branch, now `False.elim`). The one environment with `RW := True`,
etcdstart's `env₀` (`examples/lib/etcdstart/Defs.lean:271`), is a stand-in read only by `envAgree`.

## (b) Is the axiom, as now stated, true of Go?

The post's text is unchanged; its only change is through `adminAdmitted`, which deletes the off-mode
admin clauses (the ones the earlier reviews A–D attacked). What is left — the permission checks,
`IsAdminPermitted` (message and `nil`), `IsAuthEnabled`, `Revision` with their mode-`off` verdicts,
`isReqAuth`, `authRecoverOk`, `authCloseOk`, the buckets after construction, the reader slots — is
what `newauthstore-1c-a.md` reviewed and found to survive (Go tests, `examples/axiomcx/newauthstore1ca`).
The pre is strictly stronger (`ownToks γ 4 ⊢ ownToks γ 2 ∗ ownToks γ 2`, `ownToks_add`, and Iris is
affine, so a triple true at two tokens is true at four). So the axiom stays true of Go as far as
1c-A's review established; no new attack surface is opened by either change.

Side note: the docstring says Go does two write-backs (`CreateAuthBuckets`'s `Unlock`, then
`authBatchTx.Unlock` + `ForceCommit`; `store.go` `NewAuthStore`), and the pre asks for four "as the
proved backend specs charge them". That is accounting in the pre, not a claim about Go; harmless.

## (c) The budget at the call site

- The tokens are real resources: `ownToks γ n` is a fragment `◯ n` of an `Auth Nat` counter
  (Perennial `Proof/TokSet.lean`), not persistent, combined by `ownToks_add`.
- `authKitIn_take` (`AuthSrv.lean:801`) takes `bOpen ½ ∗ authRdSlots d ∗ wbTok ∗ wbTok` in every mode;
  its callers `NewServer.lean:1142` and `NewServerR.lean:1241` mint those two from two time receipts
  (`wp_take_receipt`, `Hsup`, the write budget's stock, lines 1111-1118 / 1216-1223) in every mode.
  Until 1d.1 the mode-`off` branch dropped them (`iintro ⟨Ho, -⟩`); now it frames them into
  `authKitIn`, so nothing that used them before is starved.
- `authStoreKit_off` (`AuthSrv.lean:313`) takes the kit pre's `ownToks d.γB.wb 2` (`Hwb`) and
  `authKitIn`'s two (`HkIn`, until then `-`) and builds `ownToks 4` with `ownToks_add` before applying the
  axiom; nothing else in the proof consumes `HkIn`.
- Other consumers of `authKitIn`: the mode-`on` kit (`AuthSrv.lean:596`, unchanged branch) and the kit's
  definition `authStoreKit` (line 162, its pre). `authStoreKit` at `M = .any` now asks for two more
  tokens in its pre (a stronger pre of a proved/derived kit, no trusted claim). `NewAuthStore.spec`'s
  only user is `authStoreKit_off` (`h30`, threaded through `NewServer`/`NewServerR`; `Link.lean:3830`).

Not run: Lean (no build here; the author reports the branch built). If it did not build, the
token-accounting claim above is unverified.

## Observation (not a finding)

With `adminAdmitted := False`, `isAuthStoreAdmin` holds of any store in every mode, by the same proof
as `isAuthStoreAdmin_on`. So `isAuthStore_of_authInv` (`AuthDerive.lean:324`) gives
`isAuthStore … (auth.authRd st R .off) .off RW` from `auth.authInv st R .off` alone, and the
`authApplyOk` conjunct of the axiom's post could be derived from the real store's invariant the way
`authApplyOkM_on` is (`AuthApplyOn.lean`), if `NewAuthStore`'s post or a proved constructor gives that
invariant at `.off`: a route to shrink the axiom further.
