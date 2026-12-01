/-
The old kit's literal addresses (until 2026-12-01 kitgen's, from etc/dsv/paxos.py; now hand-written, temporary):
the paxos nodes' (the kit's `PaxosAddrs()`) and the client machines' (`ClientAddrs()`). The protocol's
definitions (`Deploy.lean`) import them until phase 2's deployment class replaces them
(notes/paxos-plain-plan.md §5, item 3).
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
