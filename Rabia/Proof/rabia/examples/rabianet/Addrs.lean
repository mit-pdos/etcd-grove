/-
The rabia kit's addresses: the server machines' proxy, network and configuration addresses and
the client machines' addresses and configuration addresses (the old kit.go's lists); the protocol's
vocabulary (`Core/Proto.lean`) imports them. (Until 2026-12-01 written by etc/dsv/kitgen.py from
etc/dsv/rabia.py's `addrs_module`, with the statement's `rabiaKitAddrs` in `TopLevelDefs.lean`; kept
by hand since, until phase 2 of notes/rabia-plain-plan.md (§5, item 1) makes the addresses the
deployment's.)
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
