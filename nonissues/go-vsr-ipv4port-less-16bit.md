---
upstream: none
checked: 2026-12-01
links: []
blocks-proof: no
---

# go-vsr: `IPv4Port.Less` orders different IPs by their first two bytes only

`ipv4port.IPv4Port.Less` compares ports when the two IPs are equal, and otherwise only the first two
bytes of the IPv4 addresses (as a big-endian `uint16`): `10.77.1.1:7000` and `10.77.2.1:7000` are
neither less than the other, so `Less` is not a strict weak order on addresses that share their first
two bytes (`10.77.1.1:2`, `10.77.2.1:1` and `10.77.1.1:1` are pairwise incomparable, ordered,
incomparable). `replica.New` and `client.New` sort their members with it (`sort.Sort(ByLess)`), and a
replica's `ID` is meant to be its index in the sorted list: the primary of view `v` is member
`v mod n`, a replica skips member `ID` when it sends a `Prepare`, and its own `PrepareOK` names member
`ID` as its source. On replicas at `10.77.k.1` (one host per replica, as `examples/lib/robust` places
machines) the sorted order is whatever the sort leaves of the given one, and a replica's `ID` need not
be its address's index.

**Why not an issue:** found by code reading (dsverify-lab's port of go-vsr, its
`nonissues/ipv4port-less-16bit.md`), no test; every replica and client sorts the same list with the
same deterministic algorithm, so they agree on the order, and safety does not depend on the order
(the proof's specs of `replica.New`/`client.New` only use that the sort permutes the list); a
mismatch between `ID` and position costs liveness only (requests and `DoViewChange`s sent to a member
that is not the view's primary, a `Prepare` not sent to one backup).

## Proof

no: the vr driver's `WellFormed` (`examples/dsverify/vr/examples/vsrnet/deployment.go`, `InOrder`)
accepts only deployments whose servers' go-vsr addresses are pairwise increasing under `Less` (on one
IP at increasing ports, or on IPs whose first two bytes increase), so that the sort keeps them in
place and `Less` is a strict order on them, which Perennial's `sort.Sort` spec needs (a strict weak
order); every other deployment makes every machine return at once, so the theorem
(`notes/vr-plain-plan.md`) says nothing about it.

## Notes

The fork's `Less` (`examples/dsverify/vr/pkg/ipv4port/ipv4port.go`) is a plain-Go rewrite of
upstream's (`net.IP.Equal`, `IP.To4`, `binary.BigEndian.Uint16`) with the same results. A fix
upstream would compare all four bytes.
