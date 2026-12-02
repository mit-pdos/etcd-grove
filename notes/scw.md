# scw: generic support for self-checking workloads

A **self-checking workload** is the test-like program a verified system is checked with: every
machine of a deployment runs it, and the orchestrator checks the history it records (porcupine,
through `examples/lib/remote`), panicking on a violation, so that the top-level theorem (no machine
panics) says the run was correct. Until 2026-12-01 these were called drivers; new docs, headers and
plans say "self-checking workload" (Upamanyu, mit-pdos/etcd-grove#76, 7328447925; old text is
renamed in the notes cleanup, #73). The skill on writing them is `.claude/skills/scw/`.

`scw` is the one Go package holding what the workloads share (decided in #76, 7328447925 and
7328452202: one package, **no subpackages**, one Lean namespace):

- Go: `examples/lib/scw`, import path `github.com/mit-pdos/etcd-grove/examples/lib/scw`, a Go module
  of its own (as `examples/lib/remote`); each workload's module requires it with a `replace` to
  `../../lib/scw`.
- Lean: translated once into the part `Net/` (`etc/goose.py` project `scw`, lean root
  `github.com/mit-pdos/etcd-grove/examples/lib/scw=Net`; every workload project that imports it
  maps the same root), specified in `Net/Spec/github_com/mit_pdos/etcd_grove/examples/lib/scw/`,
  proved in `Net/Proof/github_com/mit_pdos/etcd_grove/examples/lib/scw/` (`Base.lean`: package
  fact `True`; `Init.lean` from `etc/gen-init.py`'s `NET_PKGS`; `Link.lean`, namespace
  `EtcdGrove.scw`: the linked results).

## API

- `AddrOk(a string) bool`: whether `a` is a valid machine address, the net extension's
  `Net.addrOk` (a canonical `a.b.c.d:p`, first octet 1-223, port 1-65535 outside Linux's ephemeral
  range). Spec `scw.AddrOk.spec`: returns `#(Net.addrOk a)` under `isPkgInit scw`. Linked:
  `EtcdGrove.scw.wp_AddrOk`.
- `Decimal(s string, max uint64) (uint64, bool)`: `s` as a canonical decimal numeral of at most five
  digits, at most `max`. Spec `scw.Decimal.spec`: the result is `EtcdGrove.etcd_dist.decimalM s max`
  under `isPkgInit scw`. Linked: `EtcdGrove.scw.wp_Decimal`. `AddrOk` reads an address's pieces with
  it; epaxos's and gryff's `port(addr)` read a valid address's port with it. (Until 2026-12-02
  unexported, `decimal`, with a copy in epaxosnet and in gryffnet.)

The code is etcd/dist's `deployment.AddrOk` (itself kvnet's), and the proofs reuse its pure lemmas
(`Proof/.../etcd/dist/deployment/Addrs.lean`: `scanGo`, `goAddrOk_eq`, `decimalM`).

## Users

Each workload's `WellFormed` (its deployment check) calls `scw.AddrOk` on every address; its proof
takes `scw.AddrOk.spec` as a callee, which its `Link.lean` passes as `EtcdGrove.scw.wp_AddrOk`:

- vr: `examples/dsverify/vr/examples/vsrnet` (part `Vr/`);
- paxos: `examples/dsverify/paxos/examples/paxosnet` (part `Paxos/`);
- swiftpaxos: `examples/dsverify/swiftpaxos/examples/swiftnet` (part `SwiftPaxos/`; its hand-written
  boot, `BootLinked.lean`, runs scw's initializer between `errors`' and `strings`').
- craq: `examples/dsverify/craq/examples/craqnet` (part `Craq/`; its hand-written boot runs scw's
  initializer between `errors`' and remote's).
- epaxos: `examples/dsverify/epaxos/examples/epaxosnet` (part `Epaxos/`; its hand-written boot,
  `BootLinked.lean`, runs scw's initializer last, after `bufio`'s). Its `port(addr)` reads the port
  with `scw.Decimal` (`port.wp_proof` takes `scw.Decimal.spec`, `Link.lean` passes
  `EtcdGrove.scw.wp_Decimal`).
- rabia: `examples/dsverify/rabia/examples/rabianet` (part `Rabia/`; its boot is `rabianet`'s
  generated `wp_initialize'`, which runs scw's as one of the closure's packages).
- gryff: `examples/dsverify/gryff/examples/gryffnet` (part `Gryff/`; its generated boot,
  `etc/gen-gryff-boot.py`, runs scw's initializer last of `gryffnet`'s imports, after `bufio`'s). Its `port`
  reads the port with `scw.Decimal`, as epaxos's.
- hraft: `examples/dsverify/hraft/examples/hraftnet` (part `Hraft/`; its hand-written boot,
  `hraftnet/BootLinked.lean`, runs scw's initializer last, after `io`'s; the restartable servers'
  `rserver` reaches it through `hraftnet`'s `wp_initialize'`), and its traced deployment's
  `antithesis.WellFormed`, which checks the collector's address with `scw.AddrOk` (its boot,
  `antithesis/ProgsLinked.lean`, runs scw's initializer after `service`'s).

(vr's own hand-written boot, `vsrnet/BootLinked.lean`, runs it last, after `jsoncodec`'s.)

Until 2026-12-01 each (craq's and rabia's too) had a byte-identical copy of `AddrOk`/`decimal` with its own copy of the
proof (moved here from vr's; the others deleted; hraft's `hraftnet` until 2026-12-02, which has no
`port` of its own). Until 2026-12-02 epaxosnet and gryffnet kept a copy
of `decimal` for their `port` (then exported as `Decimal`, the copies and their proofs deleted).
quepaxa switches in its
conversion. swiftnet's `port` is not a copy (it reads the digits after `strings.Split`'s colon
without checking them) and stays. The `decimal`s of `examples/etcd/dist` (`deployment`, `putget`,
`putgetk`) and `examples/raft/kvraft` are not self-checking workloads' (etcd's own `AddrOk`) and
stay.
