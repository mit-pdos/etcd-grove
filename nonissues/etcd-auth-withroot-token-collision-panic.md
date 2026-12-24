---
upstream: none
checked: 2026-12-15
links:
  - etcd-io/etcd#13682 pr merged: related, not this bug (the unchecked prefix assertion in tokenSimple.assign, nonissues/etcd-auth-simple-token-assign-prefix-panic.md)
blocks-proof: yes
---

# auth: two internal root tokens with the same random prefix make the member panic

With auth enabled and the simple token provider (the default `--auth-token`), every lease-revocation
batch of the leader and every health check (`/health`, `/livez`, `/readyz`:
`api/etcdhttp/health.go:222,434`) asks `WithRoot` for a root token `prefix.0`, with a random 16-letter
prefix and the index `0`. If a prefix repeats while the earlier token is still in the provider's map
(its TTL, 300 seconds by default), `assignSimpleTokenToUser` calls `lg.Panic("failed to assign
already-used simple token to a user")` and the member exits.

**Why not an issue:** no test; found by code reading (the auth store's specs, 2026-11-09). The
probability is negligible (52^-16 per pair of root tokens alive together; health probes every few
seconds keep about a hundred alive), but it is not zero: no
code excludes it.

## Proof

Yes. The pinned method in `server/auth/simple_token.go:110–139` samples with replacement.
A nondeterministic model of the draws admits a repeated prefix. The duplicate-token branch
calls `lg.Panic` while the earlier token is still present. For independent uniform draws the
probability of a match per pair is `52⁻¹⁶`, approximately `2⁻⁹¹·²`. Across n draws the
union bound is `n(n−1)/(2·52¹⁶)`, capped at one.

[The approved assumption](https://github.com/mit-pdos/etcd-grove/issues/89#issuecomment-7735246926)
at `tokenSimple.genTokenPrefix` assumes crypto/rand never repeats a prefix this source has issued before
(52⁻¹⁶ ≈ 2⁻⁹¹ per pair). The method's body is `opaque`, not the translated Go, so the assumption
does not contradict Perennial's model of `crypto/rand`, which allows a repeat. Each successful call gives an exclusive right to its prefix. Keeping
the complete history also excludes collisions after expiry of earlier tokens.
The model reports an error when a successful fresh choice is unavailable. The two Go callers
already handle errors. `authStore.WithRoot` logs and returns its input context
(`server/auth/store.go:1181–1216`), and `EtcdServer.Authenticate` propagates the error
(`server/etcdserver/v3_server.go:868–871`). The approved fork pin still samples with replacement.
