/- Lean-first (no Rocq counterpart).

# `etcd/dist/putget`: `putget_safe`, etcd's first distributed theorem, stated

**One etcd member on a machine of its own and one client on another** (`notes/putget-dist-plan.md`; the
interim form of `etcd_safe`, `notes/etcd-dist-plan.md` Q7: no machine crashes). The member machine runs
`putget.Member(peer, client)` (`examples/etcd/dist/putget`: the one member of a new cluster, etcd's gRPC
API served at `client`, the process kept alive), the client machine `putget.Client(client)` (a client of
the member's client address, a `Put` of `k` with `v`, a `Get` of `k`, a panic unless the `Get` returned
`v`; an error from any step ends it without the check). **In every execution** of Perennial's distributed
semantics over the net extension (any interleaving of the two machines' threads; every fault the net
extension allows: bytes delayed, a direction cut at any read or write, a dial refused; a partition is
such an execution) of fewer than `putgetSteps` (`2 ^ 48`) steps along which each machine keeps fewer than
`putgetThreads` (`2 ^ 28`) threads **and every step satisfies the environment assumptions below**, **no thread of
either machine is stuck or has an unrecovered panic** (`RobustWithAssumption`, judged against the extensions' own
semantics, `etcdNetExtsReal`). The client panics if the `Get` after an acknowledged `Put` returns another value, so it
never does.

**The assumptions.** The deployment's addresses are any strings that Go strings can be (`Hlp`, `Hlc`: shorter than
`2 ^ 63 - 1` bytes, for `AddrOk`'s loop): the programs check them (`AddrOk`, the net extension's `addrOk`;
the member also that they differ) and return at once on a bad one, so their validity is not an assumption. The
network's and the machines' net states at start (no connection, no listener) are `Robust`'s own
`extsInitGlobal`/`extsInitLocal`, so not assumptions either; each machine's files as on disk (`FsInit`, in
`MemberFiles` and `ClientFiles`), and
the member machine's data directory and WAL area empty (`MemberFiles`). Carried over from the
in-process `putget` (`Spec/.../examples/etcd/putget/Main.lean`) until discharged: `bootstrap`'s results
(`BootFacts`, and since 2026-11-24 `BootGo1`: the member id, its peers' contexts, its directory and
its log are Go's at the member's URLs), the server's workload and environment assumptions (`backendUnderQuota`,
...), Go's method sets of the gRPC service values and `errors.As`'s target. The run's `fips140` GODEBUG
setting is unset or `off` (`Hfips`, at the machines' start: Go reads it once, at
`crypto/internal/fips140`'s `init`, which raft's `crypto/rand` import reaches; another value panics there
or turns on FIPS 140-3 mode, which the models do not describe; and with `only`, `crypto/sha1.Sum`, which
computes the member id, panics). No named Iris assumption: `bootstrap`'s contract (`Hprem`, `bootstrapContract` at every
ghost-state instance, until 2026-11-24) is the interim axiom `bootstrap.wp_proofOne` (`bootstrap.spec`
at a one-member initial cluster of one URL; retired when #34 proves `bootstrap`); `bootMarshal` and the
raft wrapper's contracts are axioms since 2026-11-24, `NewRaftLoggerZap.wp_proof`,
`contention.NewTimeoutDetector.wp_proof` (a theorem since contention-noax, 2026-12-04; and `bootMarshal`'s was `proto.MarshalBootConfChange.wp_proof`
until 2026-12-03, a theorem since, `proto.wp_MarshalBootConfChange`, #37 S3d). (`context`'s two classes `Hctx`,
`Hcec` until ctx-leaf-fix, 2026-11-25: theorems since, `notes/axiom-review/ctx-readerrs-vacuity.md`; no
assumption on the programs' metric names, `HNs`, since prom-registry, 2026-11-23: each machine's boot proof
allocates its registration rights itself.) `ETCD_VERIFY` (etcd's runtime checks, which panic outside
the apply loop) is off, as in the single-process theorems, by an initial-state assumption (a plain condition on the
machine's initial state, written in the statement: `HEnv`, the member's environment leaves the variable empty,
`(extLocal Fs.fsExt σm.world).env go!"ETCD_VERIFY" = go!""`, env80 2026-12-02; and `Hbinlog`, gRPC's binary logging off on both
machines; until then `EtcdVerifyOff`, the run's one opaque value,
`Proof/go_etcd_io/etcd/client/pkg/v3/verify/Env.lean`; the owner's decision, 2026-11-25, which replaced
the per-machine axiomatized `verifyEnvOff` and its token assumption `HEnvTok : ⊢ envVerifyOff`). No HTTP proxy
on the member, by an initial-state assumption (`HProxy`: the member's environment leaves `HTTP_PROXY`, `http_proxy`,
`HTTPS_PROXY` and `https_proxy` empty, the variables net/http's `ProxyFromEnvironment` takes a proxy from;
`NO_PROXY` and `REQUEST_METHOD` only turn one off). The member's peer round trippers may dial its own peer
address (a single member can forward a lease renewal to itself), and that address is any one `AddrOk` accepts,
not only a loopback literal Go never proxies, so reaching it by HTTP needs `proxyOk`, which no proxy variable
gives. The client needs no such assumption: it dials with `grpc.WithNoProxy()` (`etcdstart.NewClients`), so it
ignores `HTTPS_PROXY` (`notes/putget-dist-plan.md`, sections 11 and 12). The deployment's peers answer etcd's lease
handler's path `/leases/internal` as etcd's lease handler does, or not with `200` (`HLeasePeers : leasePeersOk`, since
2026-12-19, as `etcd_safe`'s `EtcdEnv.leasePeers`): a follower's `LeaseTimeToLive` forwards to the leader's peer URLs
and dereferences a `200` reply's response (`issues/etcd-leasehttp-timetolive-nil-response-panic.md`); the theorem of
`Serve` on a member machine (`Serve_dist.wp_proof`) needs it, and was an axiom without it until then.

**The bounds** (2026-11-24): both named (`TopLevelDefs.lean`). The thread bound is `putgetThreads = 2 ^ 28`, the bound the
member's server specs take (`threadBound ≤ 2 ^ 28`); it bounds the live threads along the execution
(`Robust`'s `threads`, through Perennial's `goose_dist_adequacy_below`), so it no longer caps the step
bound. The step bound is `putgetSteps = 2 ^ 48`, the single-process `etcd_all`'s: an execution of `n` steps is run at
`n + 1` receipts (the adequacy theorem's choice), and the member's start takes at most `2 ^ 48`
(`etcdstart.wp_StartServer1`'s `receiptBound GF ≤ 2 ^ 48`, the receipt bound of the server's request ids),
with its write-back budget at `2 ^ 48 - 1`. (Until 2026-11-24 the bound was `2 ^ 28 - 1`: `goose_dist_adequacy` bounded the threads by
`n + 2`, so the step bound was the server specs' thread bound.)

**The environment assumptions** (`etcdEnvAssumption`, on every step of the execution, on both machines;
an execution that takes a step they exclude is covered up to that step; until 2026-12-04 the file
extension's semantics restricted by them, `etcdFsSem`, #50): no file operation returns an I/O error where
it could succeed (`NoIoErr`: `EIO`, `ENOSPC`, `EDQUOT`, `EINTR` and the like); **no file reaches ext4's largest file size**, 16 TiB (`NoFileMax`, 2026-12-05, #50: covered executions
exclude a WAL or bbolt file, or any other, reaching that limit: no `pwrite` at or past `maxBytes` and no
`ftruncate` or `fallocate` past it, on any file; such an execution is covered up to that call, which can
only fail, not after); no `flock`,
`mmap` or `munmap` error (`NoMapLockErr`); and every crash keeps bbolt's validating meta pages whole and the WAL's accepted
frames as of one moment (`BoltCrashDb`, `W1`; vacuous here: no machine crashes). **What the semantics
assumes**: the request ids' issue record keyed by heap address (sound here: no machine crashes).

**Trusted gap**: the binaries (`cmd/{member,client}`) pass their arguments to `Member`/`Client`; the
parsing is not translated, so the boot programs are the functions applied to the addresses' Go strings
(the client's result, which `cmd/client` only prints, discarded: `bootClient`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.TopLevelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.BootOne
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.OneMember
public import Proof.runtime.Start
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_putget_dist

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **`putget_safe`** (see the file header): the deployment of one member machine and one client machine,
neither of which crashes, is robust under etcd's environment assumptions (`etcdEnvAssumption`): in every
execution they cover, no thread of either machine is stuck or has an unrecovered panic, so the client's
`Get` after an acknowledged `Put` returns the `Put`'s value. -/
def putget_safe.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Assumptions]
    -- `os`'s struct field steps (the single-process theorems' assumption; `etcdstart`'s linked results take
    -- them since `NewStorage`'s contract is proved over the real WAL, wal-nostorageok)
    -- the deployment's addresses (the member's peer and client addresses)
    (peer client : GoString)
    -- bootstrap's results for the member's configuration (its id, its peers' contexts, its log)
    (id : w64) (ctxs : List (List w8)) (boot : List LogEntry) (Hbf : etcdstart.BootFacts id ctxs boot)
    -- the server's workload and environment (the in-process `putget`'s)
    (Hbuq : apply.backendUnderQuota) (Hrf : grpcRepliesFit)
    (Hdbo : storage.diskOk)
    -- the peers answer `/leases/internal` as etcd does: a follower's `LeaseTimeToLive` forwards to the leader's peer URLs
    (HLeasePeers : leasePeersOk)
    -- (2026-11-24) `bootstrap`'s results for the member are Go's (its id, its peers' contexts, its log,
    -- at the member's URLs), and the run's `fips140` GODEBUG setting unset or off: the interim bootstrap
    -- axiom's pure assumptions (until then the named Iris assumption `Hprem`, `bootstrap`'s contract)
    (Hbg : etcdstart.BootGo1 name peer client id ctxs boot)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    -- the machines' start states
    (σm σc : state) (g : GlobalState) (Hm : MemberFiles σm) (Hc : ClientFiles σc)
    -- the addresses' lengths, those of Go strings (their validity the programs check)
    (Hlp : peer.length + 1 < 2 ^ 63) (Hlc : client.length + 1 < 2 ^ 63)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on the member (its value enables no check)
    (HEnv : (extLocal Fs.fsExt σm.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: the member's environment sets no HTTP proxy variable (net/http's
    -- `ProxyFromEnvironment` reads these four; the member may dial its own peer address over HTTP)
    (HProxy : ∀ k ∈ [go!"HTTP_PROXY", go!"http_proxy", go!"HTTPS_PROXY", go!"https_proxy"],
      (extLocal Fs.fsExt σm.world).env k = go!"")
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : ∀ σ ∈ [σm, σc], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!""),
    RobustWithAssumption etcdEnvAssumption [] (system peer client σm σc) g (threads := putgetThreads)
      (bound := putgetSteps)

end etcd_putget_dist
end EtcdGrove
end Perennial

end
