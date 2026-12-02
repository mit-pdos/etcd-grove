/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/replica/ConnAddr.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
The replicas' addresses split at `':'` (pure): `PeerAddrList[Id]` is `ip ++ ":" ++ port` for the
node's IP (the address is valid: `SwCfg`), so `strings.Split(a, ":")[1]` is the port and `"0.0.0.0:" + port` the wildcard
address `net.ListenWild` takes for `a`'s token.
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Base
public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

/-- A replica address, its node's IP before the colon, and its port after (every replica address
is valid: `SwCfg`'s `replica_addr_split`). -/
theorem addr_split [SwCfg] (a ip : GoString) (ha : a ∈ replicaAddrs) (hip : ip ++ [W8 58] <+: a) :
    ∃ port : GoString, strings.split a [W8 58] = [ip, port] ∧ ip ++ [W8 58] ++ port = a :=
  replica_addr_split ha hip

end Perennial.github_com.imdea_software.swiftpaxos
