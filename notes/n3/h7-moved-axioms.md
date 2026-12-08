# hNS H7: axioms whose fingerprints move (running list)

For the land request (coordinator-E #84 7507725931, "Sequencing"): every axiom whose deep fingerprint H7 moves,
with the reason and the approval. Whoever lands second (H7 or lease-timing's `lease-s5b`) lists the moved hashes
against `lean` at that time; coordinator-E checks the set equals the union of what was reviewed. Fingerprints are
`etc/tcb-baseline.txt`'s (before) and the H7 branch's `etc/tcb-report.py --check` (after); "pending" = not yet built.

| Axiom | Before | After | Reason | Approval |
|---|---|---|---|---|
| `bootstrap.wp_proofOne` | 10784110933042678611 | 16622670992682038933 | T3 (`bootOkK`/`dataHalfK`) | #90 7504984964 |
| `bootstrap.wp_proof_dist` | 3555044729874584963 | 13915039719521139865 | T3 | #90 7504984964 |
| `bootstrap.wp_proofUnserved` | 11416474617985732576 | 12909296776862915334 | T3 | #90 7504984964 |
| `bootstrap.wp_proofOne`, `wp_proofRestart` (10179259843022269713), `wp_proofUnserved`, `wp_proof_dist`; `etcd_dist.Serve_dist.wp_proof` (18092375743758645478) | (as above / listed) | `wp_proofOne` 11244525524152036055, `wp_proofRestart` 7560608808477970475, `wp_proofUnserved` 15861926168868669188, `wp_proof_dist` 6390995092242554323, `Serve_dist.wp_proof` 15564509578137572028 (built on `nomode-n3-h7-n1`, with T3; nothing else moved) | Gap 1: `WalAbsD.nameZero` | #84 7507725931 item 1; `axiom` review passed #84 7507805415 |
| 35 axioms (list: ledger "hNS H7 N1-b") | listed there | pending | N1-b: `PhOkS` `.reading` gains `∀ b, u b → s b` | #84 7507725931 item 2; `axiom` review passed #84 7507805415 |
| `http.NewRequest_ok` | 4353193181945161566 | 8494133907997385840 | `http.urlHostOk` opaque → definition | #84 7507725931 C |
| `http.ClientGet_ok` | 13601320828094871223 | 10628138849691052093 | the same | #84 7507725931 C |
| `types.NewURLs.wp_proof` | 7871495194403947367 | 12086854144772096467 | the same | #84 7507725931 C |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | 3599459752192904282 | 14027464976856456130 | the same | #84 7507725931 C |
| `etcd_dist.Serve_dist.wp_proof` | 18092375743758645478 | 8677096451112217192 | the same (and Gap 1, above) | #84 7507725931 C; Gap 1 #84 7507805415 |
| `bootstrap.wp_proof_dist` | 3555044729874584963 | 3016819842623947871 | T3, Gap 1, and the `types.plainHostPort := http.urlHostOk` redefinition (it reaches `types.plainPeerURL`; the accepted strings are unchanged, `types.plainHostPort_former`) | T3 #90 7504984964; Gap 1 #84 7507805415; redefinition #84 7508272217 |

**Combined measurement** (n5, 2026-12-08, `nomode-n3-h7-n5` with `nomode-n3-h7` 87d23fcbe3 merged: T3, Gap 1 and the
urlHostOk change together; `TCB_CACHE= etc/tcb-report.py --check` on the VM): exactly these nine CHANGED, baseline → branch:
`bootstrap.wp_proofOne` 10784110933042678611 → 11244525524152036055, `bootstrap.wp_proofRestart` 10179259843022269713 →
7560608808477970475, `bootstrap.wp_proofUnserved` 11416474617985732576 → 15861926168868669188, `bootstrap.wp_proof_dist`
3555044729874584963 → 3016819842623947871, `etcd_dist.Serve_dist.wp_proof` 18092375743758645478 → 8677096451112217192,
`etcd_dist.NewPeerHandler_dist.wp_proof` 3599459752192904282 → 14027464976856456130, `http.ClientGet_ok`
13601320828094871223 → 10628138849691052093, `http.NewRequest_ok` 4353193181945161566 → 8494133907997385840,
`types.NewURLs.wp_proof` 7871495194403947367 → 12086854144772096467; and "gone: opaque http.urlHostOk". Nothing else.

The opaque `http.urlHostOk` leaves `etc/tcb-baseline.txt` (`etc/tcb-report.py --check --update` at landing, against `lean`
then; named in the land request).

Not moved (checked): N3, N8, N6, N5 step 1 (option (A)), N1 (c), N1-e, N1-d, `Unsaved`'s `DirFits` premise.
