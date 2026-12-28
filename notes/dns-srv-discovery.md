# Discovery through DNS SRV records: what is proved, and what a cluster theorem would need

2026-12-28. Code: `client/pkg/srv` and `embed.Config.GetDNSClusterNames`. Finding:
`issues/etcd-dns-discovery-unresolved-member-dropped.md`.

## Who calls it

- A member's **first boot** with `--discovery-srv` (`server/etcdmain/config.go:220`; `server/embed/config.go:665-666`):
  `embed.StartEtcd` (`server/embed/etcd.go:167-169`, only if the member is not initialized) →
  `Config.PeerURLsMapAndToken` (`config.go:1060`, the DNS case at 1071) → `Config.GetDNSClusterNames` (`config.go:1109`) →
  the variable `getCluster` (`config.go:133`) = `srv.GetCluster` (`client/pkg/srv/srv.go:35`), called at `config.go:1122`
  (`https`, `etcd-server-ssl`) and `:1137` (`http`, `etcd-server`). A restart does not ask DNS again.
- `srv.GetClient` (`srv.go:101`) and `srv.GetSRVService` (`srv.go:139`) are the clients' side: `etcdctl`
  (`etcdctl/ctlv3/command/global.go:387`), the gateway and the gRPC proxy (`server/etcdmain/util.go:31`). No server reaches them.

## The boundary

`net.LookupSRV.spec` and `net.ResolveTCPAddr.spec` (`Spec/net/`) are laws: hypotheses of the proofs, not axioms. They say the
shape of the answer (well-formed host names, readable errors) and nothing of its content: any records, a different answer
at each call and at each member.

## What a member does with a wrong answer

| DNS answer | What etcd does |
|---|---|
| a lookup error | the other scheme's records are used; none at all: the member does not start |
| a record's target does not resolve (yet) | the record is **dropped** and the error lost (returned only if no record is left); the member starts with the shorter list |
| a record missing | the same shorter list, with no error anywhere |
| no record equals the member's own URL | the member does not start ("cannot find local etcd member", `PeerURLsMapAndToken`) |
| a foreign record | the list has a member that does not exist, or one of another cluster |

Members with different lists compute different member sets, hence different cluster IDs (`membership/cluster.go`: a hash of the
member IDs). Nothing compares the lists at boot: `isMemberBootstrapped` asks only the peers in the member's own list. Afterwards
`rafthttp` refuses messages of another cluster ID (logged, not fatal), so the clusters stay apart, but each may have a
quorum of its own list. So **clusters can split**: the issue's test starts a one-member and a three-member cluster from
the same records, and both acknowledge writes. A shorter list is safe only by luck (its majority not reached).

Two smaller points, by reading: `GetCluster` numbers the other members from 0 in each of its two calls, so with both the ssl
and the plain records `0=https://…` and `0=http://…` become one member with two URLs; and `PeerURLsMapAndToken` returns no
map and no error if both lookups succeed with no record (Go's resolver reports that as an error).

## What a cluster theorem would need

1. **DNS in the network model**: a lookup by a machine returns some answer; as the law is, an arbitrary one. A theorem with
   the arbitrary answer is **false** (the split above).
2. **A premise of the deployment**: at every member's first boot, both lookups return the same, complete set of records, one
   per member (one scheme only), and every target resolves. This is what etcd's documentation asks of the operator, but it is a
   strong premise: it covers every moment at which some member first boots, not only the end state. With the issue's fix
   (an unresolved record is an error, not a shorter list) "every target resolves" goes, and only the records' completeness stays.
3. **Names to addresses**: the entries hold DNS names (`http://host.example.com:2380`) where the network model has addresses; the
   model must say that a name in a record reaches the machine it names, at each dial.
4. **Proofs**: `PeerURLsMapAndToken`'s DNS case (its spec has the premise `DNSCluster' = ""`), from
   `GetDNSClusterNames.spec`; the bootstrap's member set from entries whose names are numbers (the names do not enter the
   IDs, so two members' maps differ in names and agree in IDs: the proof must use the URLs, never the names);
   `netutil.URLStringsEqual`'s resolution of names, now plain addresses only.

The same split is possible with a wrong `--initial-cluster`; there the operator writes the list, here an outage of DNS during
the first boot is enough.
