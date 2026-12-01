-- Frozen copy (2026-12-01, notes/paxos-plain-plan.md step A) of the paxos kit's `Addrs.lean` as landed
-- before paxos left the kits (Dsverify/Proof/github_com/xiang90/paxos/examples/paxosnet/Addrs.lean, kitgen's): kitlibs-check's fixtures' environment. Not generated; never
-- regenerate it, and nothing outside etc/kitlibs-check-test imports it.
/-
The paxos kit's addresses: the paxos nodes' (`PaxosAddrs()`) and the client machines'
(`ClientAddrs()`), the lists the statement's `paxosKitAddrs` joins (`TopLevelDefs.lean`); the protocol's
definitions (`Deploy.lean`) and the kit's specs (`Kit.lean`) import them.
-/
module

public import Perennial.Std.ByteString

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.xiang90.paxos

/-- The deployment's node addresses (`paxosnet.PaxosAddrs()`): acceptors 1..3, learners 2001,
2002, then client `c`'s, `c = 0..3`. -/
def addrs : List GoString :=
  [go!"127.0.0.1:7401", go!"127.0.0.1:7402", go!"127.0.0.1:7403", go!"127.0.0.1:7404",
   go!"127.0.0.1:7405", go!"127.0.0.1:7406", go!"127.0.0.1:7407", go!"127.0.0.1:7408",
   go!"127.0.0.1:7409"]

end github_com.xiang90.paxos

namespace github_com.xiang90.paxos.examples.paxosnet

/-- The client machines' addresses (`ClientAddrs()`), for the driver's calls. -/
def clientAddrs : List GoString :=
  [go!"127.0.0.1:7411", go!"127.0.0.1:7412", go!"127.0.0.1:7413", go!"127.0.0.1:7414"]

end github_com.xiang90.paxos.examples.paxosnet

end Perennial
