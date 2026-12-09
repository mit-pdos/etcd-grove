# hNS H7: land checklist

Before the H7 land request (`etc/land.sh` from the H7 worktree), in order:

1. Merge `origin/lean`; rerun `python3 etc/clock-generic-sweep.py`; STATUS header at ten entries.
2. **Rerun every `nomention` scan after all review nits are applied** (coordinator-E #84 7508272217): the T3
   collection (`etc/tcb-collections/h7-t3-bootOkK.txt`), Gap 1's (`WalAbsD`), N1-b's (`PhOkS`), `urlHostOk`'s (with
   `urlHostByte`, `plainHostPort`, `plainPeerURL`), and the `TopLevelRobustness`-rooted one; compare with
   `notes/n3/h7-moved-axioms.md`. Any axiom not in that list: stop.
3. Full VM `lake build`; `TCB_CACHE= etc/tcb-report.py --check` against `lean` then: the CHANGED set equals
   `h7-moved-axioms.md`'s union exactly (and `gone: opaque http.urlHostOk`); then `--check --update` (approved at
   landing: T3 #90 7504984964; Gap 1 and N1-b #84 7507805415; `urlHostOk` #84 7507725931; `wp_proof_dist`'s
   `plainHostPort` move #84 7508272217), and the collections' baselines likewise.
4. If `lease-s5b` (lease-timing) landed first: list the moved hashes against `lean` then, old and new; coordinator-E
   checks the set is the union of what was reviewed.
5. `VM_CMD='TCB_CACHE= etc/gates.sh' /shared/tmp/vm-build.sh`.
5b. N4/T4 condition (#84 7516066221): no fingerprint beyond the approved 37 moves, and `SrvKN`, `srvKeyF`,
   `bootstrapContractK` appear in no exported result's statement (tcb-report's exported results; grep the
   `Results`/`TopLevelRobustness` statements); record "no fingerprint moved by N4/T4" in `h7-moved-axioms.md`.
6. The land request names #90 7504984964 and lists every moved hash (old → new) with its approval, and the removal of
   the opaque `http.urlHostOk` from `etc/tcb-baseline.txt`.
7. STATUS: the H7 entry; `notes/n3/h7-specs.md` superseded sections; delete merged helper branches and worktrees.
8. (2026-12-09) Landing order and gates: `bootstrap.specDist`'s `∃ H, bootNetOk H cfg U` approved by Frans (#84 7551598797,
   via 03), the last external gate. H7 lands after lease-timing's ceilpin and 03's (B): when ready, merge `lean` then,
   re-measure the full `tcb-report --check` row by row (the 37 may move where (B) touched them; table in
   `h7-moved-axioms.md`, old = lean then), send the table to the coordinator for E, then steps 3-7. Open items recorded at
   landing (ledger + STATUS): the `.lent` bootstrapSnapshot arm's proof, B2 (`RemoveMatchFile` variant), and
   `h_etcdserver_bootstrapSnapshot` / `h_wal_Create_Srv` (R6).
