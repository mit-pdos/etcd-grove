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
| `bootstrap.wp_proofOne`, `wp_proofRestart` (10179259843022269713), `wp_proofUnserved`, `wp_proof_dist`; `etcd_dist.Serve_dist.wp_proof` (18092375743758645478) | (as above / listed) | pending | Gap 1: `WalAbsD.nameZero` | #84 7507725931 item 1 (review pending) |
| 35 axioms (list: ledger "hNS H7 N1-b") | listed there | pending | N1-b: `PhOkS` `.reading` gains `∀ b, u b → s b` | #84 7507725931 item 2 (review pending) |
| `http.NewRequest_ok` | 4353193181945161566 | 8494133907997385840 | `http.urlHostOk` opaque → definition | #84 7507725931 C (review passed) |
| `http.ClientGet_ok` | 13601320828094871223 | 10628138849691052093 | the same | #84 7507725931 C |
| `types.NewURLs.wp_proof` | 7871495194403947367 | 12086854144772096467 | the same | #84 7507725931 C |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | 3599459752192904282 | 14027464976856456130 | the same | #84 7507725931 C |
| `etcd_dist.Serve_dist.wp_proof` | 18092375743758645478 | 13947924239237696826 | the same | #84 7507725931 C |
| `bootstrap.wp_proof_dist` | 3555044729874584963 (T3: 13915039719521139865) | 11165928964888246357 | **not in the reviewed set**: also moves with the urlHostOk change (n5 build 2026-12-08); STOPPED, reported to the lead | none yet |

Not moved (checked): N3, N8, N6, N5 step 1 (option (A)), N1 (c), N1-e, N1-d, `Unsaved`'s `DirFits` premise.
