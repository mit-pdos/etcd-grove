---
upstream: none
checked: 2026-12-12
links: []
blocks-proof: no
---

# lease: a live lease renews with TTL `0` only if the lessor's `minLeaseTTL` is `0`, which no running server has

`lessor.Renew` returns the lease's `ttl` with a nil error (`server/lease/lessor.go:503`, etcd pin `8b012706e`), and
`Grant` raises a requested TTL only to `minLeaseTTL` (`:320-321`; `Recover` likewise, `:925-926`). A grant asking TTL
`0` (or a negative one: only `> MaxLeaseTTL` is refused, `:305`) at `minLeaseTTL = 0` is live with TTL `0`, and its
renewals answer TTL `0`; v3rpc's keep-alive handler sends that TTL as is, and the client's `KeepAliveOnce` reads
`TTL <= 0` as `ErrLeaseNotFound` (`client/v3/lease.go:541`), so it would report a live lease not found.

**Why not an issue:** not reachable. `NewServer` sets `MinLeaseTTL` to `ceil((3*ElectionTicks/2) * TickMs ms)` in seconds
(`server/etcdserver/server.go:326,354,359`), which is `0` only with `TickMs = 0` or `ElectionTicks < 1`. Raft refuses
`ElectionTick <= HeartbeatTick` (`raft.go:306`; etcd passes `HeartbeatTick: 1`, `ElectionTick: cfg.ElectionTicks`,
`server/etcdserver/bootstrap.go:659-660`), so `ElectionTicks >= 2`; with `TickMs = 0` the raft node never ticks
(`server/etcdserver/raft.go:155-156`: an empty ticker), so no leader is elected and no lease is granted. `embed`
refuses both (`server/embed/config.go:981-988`), and every deployment here runs `TickMs = 100`, `ElectionTicks = 10`
(`examples/etcd/dist/server/server.go:165-166`): `minLeaseTTL = 2`.

## Proof

The proof needs the bound where `LeaseRenew` reads the lessor (the keep-alive answer's TTL positive means "found"):
`notes/specs-only/ledger.md`, "2026-12-12 keepAliveOnce chain", session 3's (ttl-pos).
