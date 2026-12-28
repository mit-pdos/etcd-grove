# `netutil.GetDefaultHost.implOk` (2026-12-26)

The axiom (`Proof/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`): `GetDefaultHost()`, if it returns, returns some string and some
error, and does not panic. Go at the pin `886590a69970`, go1.27.3; kernel: configuration C (`../fs-config/`). An independent review; the
reviewer had read the author's table of why it cannot panic, so the panic sites below come from a fuzzer and the kernel facts from a new
search of the source.

**Verdict: survives, under an assumption its docstring states**: every datagram on the call's netlink socket is the kernel's. No reply
C's kernel can give makes the call panic. A process with `CAP_NET_ADMIN` in the same network namespace can send one that does
(`nonissues/etcd-netutil-netlink-reply-unchecked.md`, with a test). That is no refutation: the sender is outside the verified program, and
neither this repository nor Perennial has a spec to send on a socket of `syscall`'s.

## What the parser panics on

Six sites, from 3,000,000 mutated replies (`fuzz/`):

| Site | Needs |
|---|---|
| `routes_linux.go:112`, `:147` | a message shorter than its 12- or 8-byte header |
| `routes_linux.go:239` | an `RTA_OIF` of under 4 bytes |
| `syscall/netlink_linux.go:163`, `:165` | the short headers again, in `ParseNetlinkRouteAttr` |
| `syscall/netlink_linux.go:177` | a last attribute without its padding |

3,000,000 replies of the shape the kernel's writers build gave none.

## What the kernel can send

Linux v7.0 (`028ef9c96e96`), `net/` and `drivers/net/`:

| Case | Fact |
|---|---|
| Short header | the dumpers of routes (ipv4, ipv6, ipmr, ip6mr, mpls, phonet, mctp) reserve a whole `rtmsg`; of addresses (ipv4, ipv6, phonet, mctp) a whole `ifaddrmsg` |
| CAN gateway | also answers `RTM_GETROUTE`, with a 4-byte header (`net/can/gw.c:640`), always followed by two 8-byte attributes. Its byte 1 is 1 (`:1099`), so it is not taken for a default route |
| `RTA_OIF` | every writer uses `nla_put_u32` |
| Padding | `nla_put` and `nla_reserve` pad; no route or address dump uses `nla_append`, which does not |
| A half-written message | every dumper cancels it (`nlmsg_cancel`) |
| A datagram cut by Go's 4096-byte buffer | none is larger: `netlink_dump` (`net/netlink/af_netlink.c:2279-2312`). Go would not always notice a cut |
| `NLMSG_ERROR`, socket errors | returned as an error |
| An error in `NLMSG_DONE` | ignored by Go: the dump is shorter |
| Changes during the dump | each message is built whole |

**Run**: `examples/axiomcx/getdefaulthost`, one network namespace per route table, on Ubuntu's 7.0.0-38-generic in QEMU (`fetch.sh`). All 27
cases pass as root. As an unprivileged user 25 pass and 2 are skipped (CAN gateway, phonet); with user namespaces off the test is
skipped. On a machine without the dummy module 3 run and the rest are skipped.

## In Lean

- `implOk_witness` proves the statement with only the opaque body replaced (`etc/PinCheck.lean`), from Lean's three axioms.
- Pins: no finding. The walk was run on this axiom by name, because no top-level result reaches it yet and the gate walks only those.
- The text is the weakest its use needs: `embed`'s `init()` takes the pair apart and stores it.

## Other attacks

- A panic on a property of the result, or a call of the error's method: no proof, since the postcondition says nothing of the two.
- Repeated and concurrent calls, and calls during `init`: own socket, own copy of the reply; `embed` imports `netutil`.
- Before `netutil`'s initializer: excluded by the precondition.
- Other systems: the stub returns `""` and an error, so the claim holds there.

## Not tried

Handlers outside `net/` and `drivers/net/`; Ubuntu's kernel patches, except by the run; other kernels, pages over 4 KiB, gVisor;
multicast and tunnel routes (source only); memory exhaustion. The axiom does not claim that the call returns.
