# Trust request (draft): `netutil.GetDefaultHost`

Status: draft, not posted. Nothing trusted is in the tree. The change is the scratch patch `/shared/tmp/ps2/p2-su-audit/GetDefaultHost-axiom.patch`, against `48898c3d4b6`.

## The request

One new axiom: `GetDefaultHost()`, if it returns, returns some string and some error, and does not panic.

```lean
{{ isPkgInit netutil }}  GetDefaultHost.impl #()  {{ (h : GoString) (e : GoInterface), RET (PairV #h #e); True }}
```

- `GetDefaultHost.impl` is an `opaque` body (goose `trusted`), as for `netutil.normalizeHost`. The axiom is `netutil.GetDefaultHost.implOk`. `implOk_witness` proves the
  same statement of the body that returns `("", nil)`, so the axiom is satisfiable.
- `netutil.GetDefaultHost.wp_proof : netutil.GetDefaultHost.spec` is a theorem from it.
- **Why now.** `embed`'s `init()` calls it (`server/embed/config.go:154`), so the closed theorem of etcd's real `main` needs it. Today the statement is an explicit hypothesis, `hhost`.
- **Today's text is already the weak one.** `netutil.GetDefaultHost.spec` says exactly the triple above, and the request does not change it. It has no useful weaker
  form: `init()` destructures the pair and stores a string and an error.

## The three ways

| | What is trusted | Verdict |
|---|---|---|
| (a) nothing about the value | the call still runs in `init()`, before any flag is parsed, so its proof needs a triple. The least one is "it returns a string and an error", which is (b) | not an alternative: it is how the *value* is treated already |
| **(b) some string, some error** | that it returns without a panic. True of every run that returns | **proposed** |
| (c) a Go model | either a trusted body that picks any string and any error (the same claim, as a trusted model), or the real bodies over a model of `syscall.NetlinkRIB`. That model must say the kernel's messages are well formed, since arbitrary bytes can make the code panic | larger, and no caller needs it |

On (a): the package facts say only `∃ h, defaultHostname ↦□ h` and `∃ st, defaultHostStatus ↦□ st` (`embed.varsInit`). The proof of `startEtcdOrProxyV2` handles any status.
Leaving the call out of the translation of `init()` would be a trusted omission, which is worse than (b).

## Who reads the result

Lines are at the pinned fork, `886590a69970`. "Reached" means under the flags `Args` builds for a deployed member: listen and advertise URLs given for peers and clients, and
`--log-level=error`.

| Place | What it does | Reached |
|---|---|---|
| `server/embed/config.go:154` | `init()`, the only caller; stores into `defaultHostname`, `defaultHostStatus` (`:129-130`) | yes, always |
| `config.go:1264` | `UpdateDefaultClusterFromName`: tests "no host, or an error" | yes |
| `config.go:1269` | returns `"", defaultHostStatus` | yes, when there is no default host |
| `config.go:1275` | puts the host into the advertised peer URL | **no**: needs the default advertise URL and a listen address of 0.0.0.0 |
| `config.go:1285` | the same for the client URL | **no**, same reason |
| `config.go:1288-1292` | copies the host, sets the copy to `""` since it was not used, returns it with the status | yes, when there is a default host |
| `server/etcdmain/etcd.go:81` | receives both | yes |
| `etcd.go:82-87` | logs "detected default host" | **no**: the string is `""` |
| `etcd.go:88-90` | `lg.Info("failed to detect default host", zap.Error(dhErr))` | yes, when the status is an error; `Info` is below the level, so nothing is printed |

Not derived from it, though the names suggest it:

- `DefaultInitialAdvertisePeerURLs` and `DefaultAdvertiseClientURLs` (`config.go:126-127`) are initialized from constants.
- `etcd.go:148` compares with that constant.
- No flag default, help text or gRPC-proxy code reads the host. `GetDefaultInterfaces` has no caller outside tests.

So under `Args` the host never reaches a URL, a message or the disk. The only effect of the call is which of two paths runs, and both are proved.

## Why it cannot panic

Read from `pkg/netutil/routes_linux.go` at the pin, go1.27.3's `syscall/netlink_linux.go` and Linux v7.0's source (028ef9c96e96).

| Panic site | Why not |
|---|---|
| `m.Data[:SizeofRtMsg]` (`routes_linux.go:112`), `m.Data[:SizeofIfAddrmsg]` (`:147`), and the same offsets in `syscall.ParseNetlinkRouteAttr` | every kernel dumper of routes or addresses reserves the full header with `nlmsg_put(..., sizeof(*rtm))` or `sizeof(struct ifaddrmsg)`: ipv4, ipv6, ipmr, ip6mr, mpls, phonet, mctp |
| the same, for the CAN gateway (`net/can/gw.c:640`), which answers with a 4-byte header | it always adds two 8-byte attributes, so there are at least 20 bytes. Its byte 1 is 1, which reads as `Dst_len != 0`, so the message is not taken for a default route |
| `ByteOrder().Uint32(attr.Value)` for `RTA_OIF` (`parsePREFSRC`) | the kernel writes it with `nla_put_u32` only |
| the attribute walk in `ParseNetlinkRouteAttr` | lengths are checked, and the kernel pads every attribute to 4 bytes (`lib/nlattr.c`, `__nla_reserve`) |
| `net.IP(...).String()` | defined for every length |
| a default route with no device (blackhole, multipath) | `oif == 0` gives `errNoDefaultRoute` |
| a datagram cut at 4096 bytes, or under 16 | `ParseNetlinkMessage` returns `EINVAL` |
| the socket fails (no descriptors, seccomp) | the errno is returned as the error |

One case is outside the claim. A process with `CAP_NET_ADMIN` in the same network namespace could send the socket a forged message (`af_netlink.c:1843-1847`), and `NetlinkRIB` does
not check the sender. No fault of the deployment model does that.

## Why it cannot block for ever

The axiom does **not** claim this: a triple says nothing of a call that never returns. From the source:

- The kernel runs the first part of the dump inside `sendto`, and each `recvfrom` continues it.
- The dump ends with `NLMSG_DONE`. A failure is an `NLMSG_ERROR` message or a socket error, and the loop returns on each.
- The dump's position only advances, so it ends even while routes change.
- What remains is a message dropped by a socket filter, and nobody attaches one.

## Measured

`/shared/tmp/ps2/p2-su-audit/hosttest/` (output `out7.0.txt`): the real package, go1.27.3, kernel 7.0.0-1021-gcp.

- Cases: the host's own network, and fresh network namespaces with no route, an address only, a v4 default with and without a source address, a device without an address,
  blackhole, v6 only, multipath, a nexthop object, a v4 route via a v6 gateway, and 50,178 routes while one changes.
- Each small case also ran 12,800 calls concurrently; the 50,178-route case ran 40.
- Every call returned a string and an ordinary error or nil. No panic and no hang. The large dump takes about 30 ms.
- For multipath with 250 next hops I did not check that the kernel installed the route.

## Attacks

A refutation is a Go program that panics when run and still verifies from the axiom.

The postcondition is `True` for the pair, and the precondition takes no resource but the package fact. A program verified with this axiom must therefore be safe for **every** string and
**every** error the call may return. So the program can only panic *inside* the call, and that is the claim argued above. The attempts:

| Attempt | Why it fails |
|---|---|
| `h, err := GetDefaultHost(); if err == nil && h == "" { panic }` | not provable: nothing links the two. (`chooseHost` can really return `"", nil`) |
| `if err != nil { err.Error() }` | not provable: nothing says the error's method can be called |
| `if h1 != h2 { panic }` over two calls | not provable, and false when the routes change |
| derive `False` | impossible: `implOk_witness` satisfies the statement |
| many calls at once | takes no ownership. 12,800 concurrent calls: no panic. The shared page buffer is a `sync.Pool` |
| call it before `netutil`'s initializer | the precondition forbids it. In Go, unset error variables would only give nil errors |
| make the kernel send a short or odd message | the table above; only a privileged forger can |

No program was found, so none was translated.

## Expected rows and what loses the premise

Measured with the scratch patch on `48898c3d4b6`: the full build passes, and `etc/gates.sh` ends with the same failing lines as without the patch.

- **1 new row:** `opaque Perennial.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost.impl`, in the main baseline and in 26 collection lines.
- **`axiom netutil.GetDefaultHost.implOk` is not a row yet.** No top-level result runs `embed`'s initializer today. It appears when the real `main` is in a top-level theorem.
  `#print axioms` shows it under `embed.wp_initialize'` and `Stage1.deployedRun`.
- **11 rows change fingerprint, with no change of text:** `netutil`'s `Assumptions` gains the field `GetDefaultHost_unfold`, and these statements reach it.
  `netutil.normalizeHost.implOk`, `EtcdServer.leaseTimeToLive.implOk` and `.implOk_peerProto`, `EtcdServer.monitorClusterVersions.implOk`,
  `EtcdServer.monitorStorageVersion.implOk`, `bootstrap.wp_proofOne`, `.wp_proofRestart`, `.wp_proofUnserved`, `.wp_proof_dist`, `storage.NewBackendQuota.wp_proof`,
  `v3rpc.logUnaryRequestStats.implOk`.

These lose `hhost`:

- the initializers `embed.wp_initialize'` and `etcdmain.wp_initialize'`, with their `_res` and `_lb` forms;
- `etcdmain.initializer_law_holds`, `initStart.wp_of`, `initMain.wp_of`;
- `Stage1.wrapperInit_metricsRights`, `Stage1.initsGive_of_inits`, `Stage1.deployedMain.wp_of`, `Stage1.deployedStart.wp_of`, `Stage1.deployedRun`.

`etc/gen-init.py` loses its `host_fix` pass.
