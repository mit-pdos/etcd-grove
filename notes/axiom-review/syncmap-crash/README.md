# syncmap-crash: h65's refutation of the generation-independent `syncMapOwn` (2026-12-01)

A boot program run at start and after a crash (Perennial's crash semantics: the same program,
restarted), with a package-level `var M sync.Map` and a durable marker file. Boot 1 stores `"k"` and
writes the marker; boot 2 (marker present) panics if `M.Load("k")` misses, which it always does: a
restarted process's `sync.Map` is empty. With `syncMapOwn` not indexed by the heap's `HeapGS`, the
panic was unreachable in the logic: boot 1's ownership of `globalAddr M` (the same location in every
process) kept in an invariant, opened at boot 2's `Load`. The proof sketch and the fix:
`../quepaxa-serve-wild-syncmap.md`, "Independent review (h65)".

Run (any Go >= 1.27; no network, no dependencies):

    cd notes/axiom-review/syncmap-crash && GOWORK=off go test -run TestRestart -v .

It passes when boot 2 panics with `sync.Map lost its contents at the crash` (measured: go1.27.3).
