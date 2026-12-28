---
upstream: none
checked: 2026-12-28
links:
  - etcd-io/etcd#5909 issue closed: the same split, from starting members before all SRV records exist (documented as required); here all records exist
  - etcd-io/etcd#22991 issue open: a different error of the same bootstrap path, a parse error reported as a missing local member
blocks-proof: yes
---

# embed: a member started with --discovery-srv forms its own cluster when a peer's name does not resolve

A new member started with `--discovery-srv` leaves out of its initial cluster every member whose host name fails to
resolve at that moment, and starts anyway. If the names of all the other members fail, it starts as a one-member cluster,
elects itself and acknowledges writes, while the other members form the cluster without it: two clusters serve the same
client endpoints.

**Expected:** a member that cannot resolve a member listed in the SRV records should refuse to start (or keep that member in
its initial cluster), as [`GetDNSClusterNames`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/config.go#L1103-L1108)
says that it returns "any errors encountered while performing service discovery".

**Impact:** clusters bootstrapped with `--discovery-srv`, at a member's first start only (a restarted member reads its
members from its data directory). It takes a DNS answer that has the SRV records and not the address of a peer: a timeout or
`SERVFAIL` on one query, or address records created or propagated after the SRV records (host names registered as machines
boot). Afterwards the members log "cluster ID mismatch" but keep serving, and the member stays split until its data directory
is removed. Losing fewer than all peers also splits the cluster IDs: the member then cannot join the others.

**Reproduction:** `TestDNSDiscoveryUnresolvedMember` in
[`issues/etcd-dns-discovery-unresolved-member-dropped/dns_discovery_test.go`](etcd-dns-discovery-unresolved-member-dropped/dns_discovery_test.go),
copied into `server/embed` at etcd-io/etcd@f85a0b355 (2026-12-22), go1.27.5 linux/amd64. A DNS server on localhost always
answers with the three SRV records; while the first member starts, the other two names get `SERVFAIL`:

```
$ go test ./embed -run '^TestDNSDiscoveryUnresolvedMember$' -count=1 -v
    dns_discovery_test.go:138: member0: cluster e138b2e2764733f5, 1 member(s), put: <nil>
    dns_discovery_test.go:139: member1: cluster 41df78d54eee7a01, 3 member(s), put: <nil>
    dns_discovery_test.go:146:
        	Error:      	Not equal:
        	            	expected: "from member1"
        	            	actual  : "from member0"
        	Messages:   	two clusters: member0 does not see the later put acknowledged by member1
--- FAIL: TestDNSDiscoveryUnresolvedMember (1.46s)
```

**Cause:** [`srv.GetCluster`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/pkg/srv/srv.go#L55-L86) skips a record
whose target does not resolve (`err = terr; continue`) and returns the error only if no record is left, so
`GetDNSClusterNames` and `PeerURLsMapAndToken` see a shorter list and no error. The address is needed only to find which
record is the member itself; the entry is built from the name. Nothing later compares the list with the peers': the cluster
ID is a hash of the member list, and peers with another ID only refuse its messages.

## Proof

yes: no top-level theorem covers a cluster bootstrapped with `--discovery-srv`
(`embed.Config.PeerURLsMapAndToken.spec` has the premise `DNSCluster = ""`), and one would be false: a member may serve
alone. `srv.GetCluster.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/srv/GetCluster.lean`) says that the list may be incomplete.

## Fix

No branch. `GetCluster` would keep an unresolved record in the list under its numeric name (a member whose own name does not
resolve is then refused, "cannot find local etcd member"), or return the resolution error.
