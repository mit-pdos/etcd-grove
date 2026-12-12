# A single member's peer address (lease 7(b) Phase B, option (A))

History moved out of the statements' headers (E's review on #84, 2026-12-11: headers state the plan, in the present
tense; the history lives here).

- 2026-12-11, lease 7(b) Phase B (A), approved by Upamanyu through E (#84): every single-member program's start
  bundle gains its peer address (`memberStartRes name ⟨some peer, …⟩`), reserved at start for the cluster's raft
  protocol (`etcdstart.memberStartRes_fresh1`, over `http.reserveAddr_at`) and never listened on. Why: `NewServer`
  now takes `peerAddrsOk γn` (every listed peer URL answers the raft protocol), which the request path's
  `srvPeersOk` carries to `EtcdServer.LeaseRenew`, and a single member can forward a lease renewal to itself (it
  posts to the leader's peer URL, its own). Until then a single member held no peer address
  (`memberStartRes name ⟨none, …⟩` or `{}`), and its network was `netHttpOk_single` alone.
  Statements changed: putget, txnlin, compacted, compactwatch, cache, watch, lease, leaseexpiry, leasegrant, auth,
  k8s/etcd3, k8s/compactor, restart1 (Main, Run), all (Main, Restart, MainChecked); `etcd_safe`'s
  `etcdAddrs` gains restart1's peer address `127.0.0.1:23811` (until then restartN's addresses alone).
- Dist `putget_safe` (`StartOneSlice`): the member's peer is any `AddrOk` address, so `httpProtoAt peer` needs
  `proxyOk peer` (a loopback literal, or `noProxyEnv`). Options put to Upamanyu: (i) `Member` returns early if a
  proxy variable is set (as `dist/server`'s `proxyEnvSet`); (ii) an initial-state condition that the member's four
  proxy variables are empty; (iii) loopback peers only. (i) was built (branch `phaseB-dist-i/2026-12-11`, a Go
  `proxyEnvSet` check in `putget.Member`; full build and tcb green) and dropped: Upamanyu chose (ii) (E, #84
  7640040450). Under (ii): `putget_safe` gains `HProxy`, beside `HEnv`: the member's initial environment leaves
  `HTTP_PROXY`, `http_proxy`, `HTTPS_PROXY`, `https_proxy` empty (the variables the model's `noProxyEnv` names; the
  request named `NO_PROXY` and `REQUEST_METHOD` too, which only turn a proxy off, so they are not in it).
  `member_boot` turns it into `noProxyEnv` (as `HEnv` into `EtcdVerifyOff`), `Member.spec`'s wand carries it; the
  start allocates a stream registry (`peerRegInv_alloc`) and sets the peer address's protocol (`peerAddrG_set`,
  spending its `addrUnset`, until then unused), `memberShare` gains the `peer` parameter and the two facts, and
  `wp_StartServer1_slice` builds the member's network as `memberNet gr (dir1 peer id) γ` (until then a fresh
  `net1_alloc`, deleted). No Go change.
- `etcd/all`, history removed from its headers at the same time: until 2026-11-27 its program also ran the KV part
  (txnlinfaultsN, partition's watches, compactwatch, compacted, cache), the Auth part (authN, authlease) and the
  Lease part (leaseN, leasecatchup), nine more clusters, and `etcd_leaseexpiryN_robust_single_process` was a theorem
  of its own; their workloads run in the multi-machine deployments of `etcd_safe_nocrash`
  (`Spec/.../examples/etcd/dist/`), which replaced them (rule 41; `notes/STATUS.md`, 2026-11-27). The restart part
  stays until `etcd_safe` with crashes is proved: `Robust []` has no crash or restart, and this is the only proof
  that a stopped and restarted member keeps acknowledged writes.
