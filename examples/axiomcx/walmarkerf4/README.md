# walmarker

The evidence that the R3-38 marker contract's reader (`walLive`, `walRead`, `walCommitLe`, `walNeedsDrop`,
`walRestartHist`; `notes/axiom-review/r3-38-marker-contract.md`) matches Go's WAL at the etcd fork's
`fc5c79be47b2` (the examples' `go.mod` pin), restarted as bootstrap's `openWALFromSnapshot` does. It is the
review's differential harness (2026-11-30), with assertions added: `TestRandom` (random sessions; `go test`
runs a short one, `-walmarker.n 600 -walmarker.seed 38` etc. the review's long runs), `TestTraces` (R3-38,
R3-34, and the decreasing-commit counterexample that `walCommitMono` excludes) and `TestEarlierFile` (the
cut-naming argument: a dangling record in a file before the read's file is still seen).
