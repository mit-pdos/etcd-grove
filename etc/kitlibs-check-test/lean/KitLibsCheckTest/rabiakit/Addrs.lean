-- Frozen copy (2026-12-01, notes/rabia-plain-plan.md step A) of the rabia kit's `Addrs.lean` as landed
-- before rabia left the kits (Dsverify/Proof/rabia/examples/rabianet/Addrs.lean, kitgen's): kitlibs-check's fixtures' environment. Not generated; never
-- regenerate it, and nothing outside etc/kitlibs-check-test imports it.
/-
The rabia kit's addresses: the server machines' proxy, network and configuration addresses and
the client machines' addresses and configuration addresses (kit.go's lists), which the statement's
`rabiaKitAddrs` joins (`TopLevelDefs.lean`); the protocol's vocabulary (`Core/Proto.lean`) imports them.
-/
module

public import Perennial.Std.ByteString

@[expose] public section

noncomputable section

namespace Perennial

namespace rabia

/-- The number of server machines (the configuration's `n` of them run a server). -/
def maxS : Nat := 5

/-- The two decimal digits of `n < 100`. -/
def digits2 (n : Nat) : GoString :=
  [BitVec.ofNat 8 (48 + n / 10), BitVec.ofNat 8 (48 + n % 10)]

/-- The kit's address with port `76nn` (`n < 100`): `127.0.0.1:76nn` (`kit.go`'s address lists;
all the machines on one host, remote's deployment, as dsv-paxos's `74xx`). -/
def kitAddr (n : Nat) : GoString := go!"127.0.0.1:76" ++ digits2 n

/-- Server `k`'s proxy address (`ProxyAddrs()[k]`), network address (`NetAddrs()[k]`) and
configuration address (`ServerConfAddrs()[k]`) (`k < maxS`). -/
def proxyAddr (k : Nat) : GoString := kitAddr (1 + k)
def netAddr (k : Nat) : GoString := kitAddr (11 + k)
def cfgAddr (k : Nat) : GoString := kitAddr (21 + k)

/-- Client machine `c`'s address for the orchestrator's calls (`ClientAddrs()[c]`, remote's
`ServeClient`; its protocols are remote's) and its configuration address (`ClientConfAddrs()[c]`)
(`c < nC`). -/
def cliAddr (c : Nat) : GoString := kitAddr (31 + c)
def cliCfgAddr (c : Nat) : GoString := kitAddr (41 + c)

/-- The number of clients. -/
def nC : Nat := 6

/-- The 15 server addresses, node by node. -/
def serverAddrs : List GoString :=
  (List.range maxS).flatMap fun k => [proxyAddr k, netAddr k, cfgAddr k]

/-- The addresses whose protocols the start sets: the server addresses and the client nodes'
configuration addresses (the client nodes' `:7000` keep theirs unset: their claims of
`config.Conf`; their request addresses are the harness's). -/
def protoAddrs : List GoString := serverAddrs ++ (List.range nC).map cliCfgAddr

end rabia

end Perennial
