Replacements for the Fix sections of the three issues/ drafts on lease-s4/2026-12-06
(etcd-lease-renew-stale-leader.md, etcd-lease-revoke-stale-leader.md, etcd-lease-timetolive-stale-leader-not-found.md).

1. In all three, first paragraph: replace
   "branch `lease-fix2/2026-12-06` of upamanyus/etcd, `102a12b5d8d9254e9b6a024a56790e6e87203e1a` on the fork pin `a86c6b48653c1cf564f9a9fd4d58735bbbc34494`"
   by
   "branch `lease-fix3/2026-12-07` of upamanyus/etcd, `f8de9a71d41e613ca37224f17813a47add41aae7` (on `lease-fix2/2026-12-06`'s `102a12b5d8d9254e9b6a024a56790e6e87203e1a`, on the fork pin `a86c6b48653c1cf564f9a9fd4d58735bbbc34494`)"
   and "it supersedes `lease-fix/2026-12-06`" by "it supersedes `lease-fix/2026-12-06` and `lease-fix2/2026-12-06`".

2. In all three, second paragraph: replace
   "(a claim, identified by its log index; a new `InternalRaftRequest` field)"
   by
   "(a claim, numbered by the count of `LeasePrimary` entries applied, its own included, and persisted with the member it names in the backend's meta key `leasePrimaryClaim`; a new `InternalRaftRequest` field)"
   and "adds a backend meta key, `leasePrimaryClaim`." by "adds a backend meta key, `leasePrimaryClaim` (the claim's number and member)."

3. In etcd-lease-renew-stale-leader.md only, third paragraph, after "the window is checked after the refresh, by the monotonic clock." insert:
   "While primary, a renewal sets the expiry to the later of its current value and now + TTL (`Lease.refreshKeepLater`), so it never drops the extension the promotion gave (`TestLeaseRenewKeepsPromoteExtension`)."

4. In etcd-lease-revoke-stale-leader.md, third paragraph: "unless that claim is still the latest applied one" stays; claims are compared by number.
