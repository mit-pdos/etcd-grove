

## pg74 (2026-12-11, promise ghost session 74: pg70's steps 1-2 green; the grant arm's producer)

- **Read:** pg73; ledger pg68, pg70 (approved). No new text needed (no ledger entry): the producer proves 3′/4′/(B′)
  and readings 1-2 as approved. (Checked on the way: `grantEv`'s premise is only `grantIdsOk`, not the chain's
  `grantGoes`; the server's chain is `alarmChain true false false` (`kv_applied_step_on_ns`'s `Hch`), which lets every
  grant through, so the table after the entry holds it.)
- **Done:**
  - `apply/Chain.lean:3061`, `InvApplier.lean:1014`: (B′)'s binder `∀ id : w64, ∀ ttl : w64,` (a binder group inside
    `iprop` falls back to the term-level `∀`). `Chain` green.
  - `SnapApplyOpts.lean:153`: `simp only [snapE_γ]` before the TTL pin (`snapE`'s `γ` is `E.γ` by `rfl`).
  - `GrantFresh.lean`: `entries_snoc_ind`; `lastIsClaim_pfx` (a log at claim `ε ≠ 0` has a prefix with `lastIsClaim
    γk Pc ε`; reverse induction with `claimStep_cases`, the move to `ε ≠ 0` does not wrap); `gsInvK_stamp` (a revocable
    grant id's stamp out of `gsInvK`, kept); `kv_grantPfx_on` (`kv_claimPfx_on`'s split at the grant's entry: the
    committed prefix `P` at the claim `kvClaim γk A` (`kvClaim_snoc_grant`, `kvClaim_eqv`), `kvLeases γk P = kvLeases
    γk (A ++ [m])` (`kvModel_eqv`), `Nodup`, and at `ε ≠ 0` the claim's prefix `Pc` with `id ∉ (kvLeases γk Pc).ids`
    (`kvLeases_grant_fresh`, from the grant ids distinct); the stamp); `kv_grantEvs_on` (`srvGrantEv` at `kvClaim γk A`
    and `srvGrantTtlEv`, given the table after `m` holds `(g.id, g.ttl)` in a revocable deployment).
  - `EtcdServer__applyEntryNormal.lean` (grant arm): `Hge` from `kv_grantEvs_on` (`srvLpFix.gev`/`.gtev`), the table's
    membership by `hTt0` (`dispatchTable` → `chainTable_grant`, `grantGoes` of the server's chain, `leaseGrantOk_iff`
    from `grantIdsOk` at `srvIds_lg`).
- **Builds:** VM narrow green (Chain and its 10 dependents; then GrantFresh, SnapApplyOpts, SnapApplyPost,
  EtcdServer__applyEntryNormal). Cone (106 leaves, base `a8d72eba1c`) red once at `NewServer.lean:3096`, `NewServerR.lean:2988` (the TTL pin at `γl`, `rw [Hγl]` added), then green. `etc/tier-check.py --check` ok
- **Next:** pg70's steps 3-5 (real `srvWlg`, `Grant.spec`'s TTL wand, `isApplyLessor`'s wand, `LessorDerive`, mvccfull's
  `Grant`), per pg73.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).
