---
upstream: none
checked: 2026-12-26
links:
  - etcd-io/etcd#17895 pr closed: different (avoids an integer conversion in GetDefaultHost)
blocks-proof: no
---

# pkg/netutil: `GetDefaultHost` panics on a malformed netlink reply, which only a privileged process can send

`GetDefaultHost` asks the kernel for the routes and slices the reply without checking lengths: a message shorter than its
header (`routes_linux.go:112`, `:147`) or an `RTA_OIF` attribute under 4 bytes (`:239`) panics. etcd calls it in `server/embed`'s
`init()`, so the process would exit at start. The kernel never sends such a reply, but `syscall.NetlinkRIB` does not check who
sent one, and a process with `CAP_NET_ADMIN` in etcd's network namespace can send its own.

**Why not an issue:** needs a process that is already privileged in etcd's network namespace, during the few milliseconds of the
call; the kernel's own replies are well formed.

## Proof

no: the trust-boundary axiom `netutil.GetDefaultHost.implOk` (the call returns some string and some error) assumes that the
replies are the kernel's (`Proof/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`).

## Notes

The test,
[`nonissues/etcd-netutil-netlink-reply-unchecked/forged_reply_test.go`](etcd-netutil-netlink-reply-unchecked/forged_reply_test.go)
(`pkg/netutil`), runs both processes in a user and network namespace of its own. It fails with go1.27.3 on Linux 7.0.0-38-generic and
7.3.5, against `routes_linux.go` as at etcd-io/etcd@f85a0b355 (2026-12-26, the same file as the pinned fork's):

```
panic: runtime error: index out of range [3] with length 1
encoding/binary.littleEndian.Uint32(...)
go.etcd.io/etcd/pkg/v3/netutil.parsePREFSRC	netutil/routes_linux.go:239
go.etcd.io/etcd/pkg/v3/netutil.chooseHost	netutil/routes_linux.go:69
go.etcd.io/etcd/pkg/v3/netutil.GetDefaultHost	netutil/routes_linux.go:46
```

What would harden it: return an error (or skip the message) when `len(m.Data)` is under `SizeofRtMsg` or `SizeofIfAddrmsg`, and when
an `RTA_OIF` is not 4 bytes. That leaves two unchecked slices in Go's `syscall.ParseNetlinkRouteAttr` (a short header, which the first check
also covers, and a last attribute without its padding); refusing datagrams not sent by the kernel (port 0) would need a receive loop
in place of `syscall.NetlinkRIB`. `GetDefaultInterfaces` has the same unchecked slices, one more for an empty interface name, and no caller outside tests.
