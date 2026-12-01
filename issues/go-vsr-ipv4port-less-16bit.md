---
upstream: none
checked: 2026-12-01
links: []
blocks-proof: yes
---
# go-vsr: `IPv4Port.Less` compares only the first two bytes of different IPs, so the sorted members (and replica IDs) depend on the order they are listed in

`ipv4port.IPv4Port.Less` compares the ports when two addresses have the same IP, and otherwise only
the first two bytes of the IPv4 addresses. Replicas on different hosts in one /16 (`10.77.1.1`,
`10.77.2.1`, ...) are then never ordered, and `Less` is not a strict weak order: `10.77.1.1:2` and
`10.77.2.1:1` are incomparable, `10.77.2.1:1` and `10.77.1.1:1` are incomparable, but `10.77.1.1:1`
is less than `10.77.1.1:2`. `replica.New` and `client.New` sort the cluster members with it, so the
sorted list (whose index is a replica's ID) depends on the order the members were given in, and need
not even be sorted.

**Expected:** `Less` should order any two different addresses (by IP, then port), as `sort.Slice`
requires of its `less` function (a strict weak ordering, [`sort.Sort`'s
contract](https://pkg.go.dev/sort#Interface)), so that sorting the members gives the same list
whatever their order, as a replica's ID ([`replica.go`](https://github.com/tangledbytes/go-vsr/blob/62b1f88082d5197851365a20619bedb50a836ee4/pkg/replica/replica.go#L73-L74):
"the index of the replica in the ClusterMembers list") assumes.

**Impact:** clusters whose replicas are on different hosts sharing the first two bytes of their IPs
(any /16 network, a common data-center or container layout): the members are kept in the order given,
so an ID computed from the sorted addresses, or a member list given in another order on another
machine, names the wrong replica. A replica whose `ID` is not its address's position sends
`Prepare`s to itself and skips another backup, takes itself for the primary of another replica's
views, and sends `PrepareOK`s naming another member as their source. Clusters on one host (distinct
ports), or on hosts whose first two bytes differ, are unaffected. Present at `main`.

**Reproduction:** `TestLessStrictWeakOrder` and `TestSortedMembersDependOnInputOrder` in
[`issues/go-vsr-ipv4port-less-16bit/less_test.go`](go-vsr-ipv4port-less-16bit/less_test.go), copied
into `pkg/ipv4port` at tangledbytes/go-vsr@62b1f88082d5 (`main`, 2023-11-12), go1.27.3 linux/amd64
(the second sorts the members as `replica.New` and `client.New` do, `sort.Slice` with `Less`):

```
$ go test ./pkg/ipv4port -run 'TestLessStrictWeakOrder|TestSortedMembersDependOnInputOrder' -v
=== RUN   TestLessStrictWeakOrder
    less_test.go:51: Less is not a strict weak order: 10.77.1.1:2 and 10.77.2.1:1 are incomparable, 10.77.2.1:1 and 10.77.1.1:1 are incomparable, but 10.77.1.1:1.Less(10.77.1.1:2) = true and 10.77.1.1:2.Less(10.77.1.1:1) = false
    less_test.go:59: Less orders neither 10.77.1.1:7000 before 10.77.2.1:7000 nor after it
--- FAIL: TestLessStrictWeakOrder (0.00s)
=== RUN   TestSortedMembersDependOnInputOrder
    less_test.go:80: members [10.77.1.1:7000 10.77.2.1:7000 10.77.3.1:7000] sort to [10.77.1.1:7000 10.77.2.1:7000 10.77.3.1:7000], members [10.77.3.1:7000 10.77.2.1:7000 10.77.1.1:7000] to [10.77.3.1:7000 10.77.2.1:7000 10.77.1.1:7000]: 10.77.1.1:7000 is at position 0 in one and 2 in the other
    less_test.go:80: members [10.77.1.1:2 10.77.2.1:1 10.77.1.1:1] sort to [10.77.1.1:2 10.77.2.1:1 10.77.1.1:1], members [10.77.2.1:1 10.77.1.1:2 10.77.1.1:1] to [10.77.2.1:1 10.77.1.1:1 10.77.1.1:2]: 10.77.1.1:2 is at position 0 in one and 2 in the other
--- FAIL: TestSortedMembersDependOnInputOrder (0.00s)
FAIL
```

Both pass with the fix below (and `go test ./...` passes).

**Cause:** [`Less`](https://github.com/tangledbytes/go-vsr/blob/62b1f88082d5197851365a20619bedb50a836ee4/pkg/ipv4port/ipv4port.go#L67-L82)
compares `binary.BigEndian.Uint16` of the two 4-byte addresses, which reads only their first two
bytes; the `Uint16` is almost certainly a slip for `Uint32`.

## Proof

yes: Perennial's `sort.Sort` spec needs a strict weak order, and the proof needs every replica's ID
distinct and known before the run; until the fix, the vr driver's `WellFormed` excluded the
deployments `Less` does not order (`InOrder`: servers listed increasing in `Less`). The fork compares
all four bytes (`examples/dsverify/vr/pkg/ipv4port/ipv4port.go`, `Less`), a strict total order on
distinct addresses (`Vr/Proof/.../Proof/ipv4port/Rank.lean`), and `WellFormed` takes the servers in
any order.

## Fix

One line in `pkg/ipv4port/ipv4port.go` (the patch: [`fix.patch`](go-vsr-ipv4port-less-16bit/fix.patch)):

```diff
-	parsedCurr := binary.BigEndian.Uint16(curr)
-	parsedOther := binary.BigEndian.Uint16(otherIP)
+	parsedCurr := binary.BigEndian.Uint32(curr)
+	parsedOther := binary.BigEndian.Uint32(otherIP)
```

## Notes

Found by code reading (dsverify-lab's port of go-vsr, its `nonissues/ipv4port-less-16bit.md`); a
non-issue here until the test (2026-12-01: every replica and client sorts the same list with the same
deterministic algorithm, so they agree on the order when given the same list). The fork's `Less` is a
plain-Go rewrite (no `net.IP.Equal`, `To4` or `binary`): the first of the four bytes that differ
decides, else the ports; its test checks it against upstream's with `Uint32`.
