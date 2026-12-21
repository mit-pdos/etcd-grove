/- Lean-first (no Rocq counterpart).

# `etcd/dist/putgetk`: `putgetK_safe`, stated for any configuration of members (`notes/putget-dist-plan.md` §13)

**An etcd cluster of any number of members, each on a machine of its own, and one client on another.**
`putget_safe` (`Spec/.../examples/etcd/dist/putget/TopLevelRobustness.lean`) with a cluster of `n` members,
no machine crashing. The configuration is the statement's parameter, any two lists `peers` and `clients`
of addresses: member `i`'s machine (one per peer address) runs `putgetk.Member(i, peers, clients)`
(`examples/etcd/dist/putgetk`), the client machine `putgetk.Client(clients[0])`. `Member` first checks what
etcd needs of the configuration (`putgetk.Valid`: a member, one client address per peer address, every
address valid and the `2n` addresses distinct, the member ids' 16 low bits distinct and not `0`; the ids
computed as etcd computes them, `putgetk.MemberID`) and returns if it does not hold; else it is member `i`
of a new `n`-member cluster (built as the in-process `putgetN` builds each member), its raft handler served
on its peer address, etcd's gRPC API at its client address, the process kept alive. `Client` (if its
endpoint is valid) is putget's: a `Put` of `k` with `v`, a `Get` of `k`, a panic unless the `Get` returned
`v`; an error from any step ends it without the check. **In every execution** of Perennial's distributed
semantics over the net extension (any interleaving of the machines' threads; every fault the net extension
allows: bytes delayed, a direction cut at any read or write, a dial refused; a partition is such an
execution) of fewer than `bound` steps along which each machine keeps fewer than `threads` threads and every
step satisfies `putget_safe`'s environment assumptions, **no thread of any machine is stuck or has an
unrecovered panic** (`RobustWithAssumption etcdEnvAssumption`, judged against the extensions' own semantics). The client panics if the `Get`
after an acknowledged `Put` returns another value, so it never does.

**Not vacuous**: `TestNonVacuity` (`examples/etcd/dist/putgetk`) runs the deployment over seeded random
configurations of 1 to 5 members, which `Valid` accepts, and the client's check runs in each;
`TestValidSeeds`: `Valid` accepts 19998 of 20000 random configurations of 1 to 9 members (the two others:
colliding id prefixes); `TestMemberIDEtcd`: `MemberID` is etcd's id on 3000.

**The assumptions** (`putget_safe`'s, at `n` members; none on the configuration's values but `DistDeploy`'s):
- the deployment: the `2n` addresses distinct and valid, no connection, no listener (`DistDeploy`,
  `putget_safe`'s and the bridge's: below); each machine's files as on disk (`FsInit`, in `MemberFiles` and
  `ClientFiles`), and member `i`'s data directory and WAL area empty on its machine (`MemberFiles i`);
- `bootstrap`'s log (`BootLogFacts (idsOf peers) ps ctxs boot`: the peers `ps` a permutation of the ids,
  one conf change per peer, ...): what `bootstrap` produces, at the ids etcd computes (`idsOf`); the ids'
  own conditions are the program's check, not an assumption;
- carried over from `putget_safe` until converted to axioms in their functions' files (the survey of
  2026-11-24): the server's workload and environment assumptions (`backendUnderQuota`, ...; since 2026-12-19
  `leasePeersOk`, `putget_safe`'s `HLeasePeers`) (`context`'s two
  classes `Hctx`, `Hcec` until ctx-leaf-fix, 2026-11-25: theorems since);
- what `bootstrap` computes at each member's URLs (`Hbgo : BootGoK peers clients ps ctxs`: the peers `ps`,
  the contexts `ctxs`, the peer-URL directory and each member's id are Go's values, `bootGo.*`, and the
  cluster has **at most `etcd_dist.typed.maxMembers` (1000) members**, the interim axiom `bootstrap.wp_proof_dist`'s shape): facts of the
  configuration, not yet evaluated in Lean. (Until 2026-11-25 the members' named Iris assumptions `Hprem`, every
  member's `bootstrap` contract at every ghost-state instance; now the interim axiom
  `bootstrap.wp_proof_dist`, from which the member boot derives the contract);
- initial-state assumptions (plain conditions on each machine's initial state, written in the statement):
  `ETCD_VERIFY` unset or empty on every member (`HEnv`, over `σs i`'s environment) and gRPC's binary logging
  off on every machine (`Hbinlog`), as `putget_safe`'s (env80, 2026-12-02: until then `EtcdVerifyOff`)
  (until 2026-11-25 `verifyEnvOff` of each machine's program and its token `HEnvTok`);
- **new**: the `fips140` GODEBUG setting unset or `off` (`Hfips`, a condition on the machines' initial
  state, written plainly: Go reads it once, at `crypto/internal/fips140`'s `init`, which raft's
  `crypto/rand` import reaches; another value panics there or turns on FIPS 140-3 mode, which the models
  do not describe): the members' check also computes the ids with `crypto/sha1`, whose `Sum` panics
  under `fips140=only`.

**The step bound** is `putget_safe`'s, `2 ^ 28 - 1` (until perennial#690). **The environment assumptions**
(`etcdEnvAssumption`; among them, no file reaches ext4's 16 TiB limit, so the covered executions exclude a
WAL or bbolt file reaching it) and what the semantics assumes: `putget_safe`'s.

**Trusted gap**: the binaries (`cmd/{member,client}`) parse their arguments; the parsing is not translated,
so member `i`'s boot program is `Member` applied to `i` and the two address lists as Go slice literals
(`strSliceLit`), the client's `Client` applied to member `0`'s client address (its result discarded).

**`DistDeploy`'s addresses** stay an assumption (as `putget_safe`'s): the bridge `robust_of_distBootIL` takes
them. With the program's check, a variant without them (the start claiming no address when the
configuration is invalid) is a follow-up.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putgetk.TopLevelDefs
public import Proof.runtime.Start
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_putgetk_dist

open Robustness go_etcd_io.raft.v3 etcd_putget_dist

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **`putgetK_safe`** (see the file header): the deployment of one member machine per peer address and
one client machine, none of which crashes, is robust for every configuration: no thread of any machine is
stuck or has an unrecovered panic, so the client's `Get` after an acknowledged `Put` returns the `Put`'s
value. -/
def putgetK_safe.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.putgetk.Assumptions]
    -- the configuration: any members' peer and client addresses
    (peers clients : List GoString)
    -- bootstrap's log at the ids etcd computes (the peers in bootstrap's order, their contexts, the log)
    (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbl : BootLogFacts (idsOf peers) ps ctxs boot)
    -- the server's workload and environment (putget_safe's)
    (Hbuq : apply.backendUnderQuota) (Hrf : grpcRepliesFit)
    (Hdbo : storage.diskOk)
    -- the peers answer `/leases/internal` as etcd does: a follower's `LeaseTimeToLive` forwards to the leader's peer URLs
    (HLeasePeers : leasePeersOk)
    -- what bootstrap computes at each member's URLs, and at most `etcd_dist.typed.maxMembers` members (the interim axiom's shape)
    (Hbgo : BootGoK peers clients ps ctxs)
    -- the machines' start states: member i's from σs i, the client's from σc
    (σs : Nat → state) (σc : state) (g : GlobalState)
    (Hm : ∀ i < peers.length, MemberFiles i (σs i)) (Hc : ClientFiles σc)
    (Hd : Net.DistDeploy (addrs peers clients) (system peers clients σs σc) g)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on every member (its value enables no check)
    (HEnv : ∀ i < peers.length, (extLocal Fs.fsExt (σs i).world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : ∀ m ∈ system peers clients σs σc, (extLocal Fs.fsExt m.2.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- the `fips140` GODEBUG setting unset or `off` (raft's `crypto/rand` initializer; `crypto/sha1`, the members' check)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off"),
    RobustWithAssumption etcdEnvAssumption [] (system peers clients σs σc) g (threads := 2 ^ 28)
      (bound := 2 ^ 28 - 1)

end etcd_putgetk_dist
end EtcdGrove
end Perennial

end
