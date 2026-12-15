---
upstream: none
checked: 2026-12-15
links: []
blocks-proof: no
---

# Join: a node that restarts and rejoins can be left without a successor, and lookups fail from then on

A node that restarts under the same host name (so with the same vnode ids) and joins the ring again
can be told, for one of its vnodes, that the vnode's successor is that vnode itself: the ring still
lists the vnode's old incarnation. The vnode then takes itself as its successor and never gets
another, and lookups that reach it fail on every node, permanently.

**Expected:** after a node rejoins and the ring has had time to stabilize, `Lookup` returns each
key's successor from every node, as it does after a first join.

**Impact:** any deployment whose nodes restart with the same host name (as a node addressed by its
`host:port` does) and rejoin while the ring still lists them. It needs the answer to `Join`'s
successor query to name only the rejoining vnode: with one successor per vnode (`NumSuccessors: 1`)
that is every quick restart; with the default 8, it happens once failed calls have shortened the
successor lists (a call that times out drops a live successor), as the fault-injection experiment
below shows.

**Reproduction:** `TestRestartedNodeRejoins` in [`issues/go-chord-rejoin-no-successor/rejoin_test.go`](go-chord-rejoin-no-successor/rejoin_test.go),
copied into the root of armon/go-chord@725de0d9a646 (2017-01-03, with `go mod init
github.com/armon/go-chord`), go1.27.1: node A (8 vnodes) and node B (1 vnode) over go-chord's own
test transport, one successor per vnode; B shuts down and joins again through A at once; after 2
seconds of stabilization (about 60 rounds), 400 lookups. It fails in every run:

```
$ go test -vet=off -run TestRestartedNodeRejoins .
--- FAIL: TestRestartedNodeRejoins (2.57s)
    rejoin_test.go:66: node A: Lookup(1, "key0") = [], Exhausted all preceeding nodes!; want vnode c987a0e884c713ec07feb17a0326caa132d82f95
    rejoin_test.go:66: node B: Lookup(1, "key0") = [], Exhausted all preceeding nodes!; want vnode c987a0e884c713ec07feb17a0326caa132d82f95
    rejoin_test.go:73: 218 of 400 lookups wrong; B's vnode ad8cb3975f8622e67855c3385f4c3abab1a59e7b has successor ad8cb3975f8622e67855c3385f4c3abab1a59e7b
```

**Cause:** [`Join`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/chord.go#L143-L161)
copies the answer to `FindSuccessors(vn.Id)` into the vnode's successor list as it is. The ring still
lists the vnode's previous incarnation (same id, and alive again, so pings succeed), so the answer
starts with the vnode itself. Stabilization never moves a vnode off itself: `checkNewSuccessor`
replaces the successor only by a predecessor strictly between the vnode and its successor, an empty
interval when both are the vnode
([`between`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/util.go#L20-L30)),
and `notifySuccessor` notifies the vnode itself. With more successors, the self entry hides behind the
others' and lookups go around it, until the list is short.

## Proof

no: liveness. The top-level theorem (`chord_robust`) says lookups that answer are well formed, not
that they answer.

## Fix

In `Join`, after the answer's entries are inserted (the fork's ordered successor list,
`insertSuccessor`, skips the vnode's own id), if the vnode has no successor, insert the existing
host's vnodes (the `ListVnodes` answer `Join` already has) the same way: a successor too far along
the ring, which stabilization moves back to the true one (`checkNewSuccessor` adopts the successor's
predecessor while it lies between). The fork carries it (commit "chord fork: Join falls back to the
existing host's vnodes", `examples/dsverify/chord/chord.go`; its test `fix_rejoin_test.go`, this
issue's test); `Join`'s proof covers it, its spec unchanged. With it, the test passes, and the
fault-injection experiment (20 runs each) never stabilized in 0 runs with the defaults and half the
calls failing (1 before), 2 with 2 successors (20 before: the 2 left are
`nonissues/go-chord-all-successors-dead.md`), 0 with 2 successors and 90% failing (15 before), 1 with
the defaults and 90% failing (3 of 13 before; the one left: two separate rings,
`nonissues/go-chord-loopy-ring.md`). Upstream, the same check would follow
the copy, skipping the vnode's own id.

## Notes

**On the fork** (`examples/dsverify/chord`, with the ordered successor list of
`go-chord-lookup-repeats-vnodes.md`), `insertSuccessor` drops the self entry, so the vnode is left with
no successor instead: `Lookup` through it returns `Node has no successor!` (the fork's fix for
`go-chord-joining-node-panic.md`) and the test fails the same way (218 of 400). It needs no
restart-specific premise there: any answer that names only the vnode and nils does it.

**Found by** the stabilization experiment `TestStabilizeAfterChaos`
(`examples/dsverify/chord/stabilize_test.go`, `CHORD_STAB=1`): 10 hosts, 5 s in which calls fail at
random and hosts crash and restart with the same ids, then faults stop and the test waits up to 20 s
(thousands of stabilization rounds) for the ideal ring. With 2 vnodes and 2 successors per host and
calls failing half the time, 20 of 20 runs never stabilized; with the defaults (8 and 8) and calls
failing 90% of the time, 3 of 13; in every one of those inspected, a rejoined vnode had no successor
(`CHORD_STAB_DUMP=1`). A strand of live vnodes then drains into it, interleaved with the rest of the
ring, which never hears of them: the strand's last vnode, having no successor, notifies no one.
