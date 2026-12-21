/-
`etcdstart.Serve(s, a)` (`examples/lib/etcdstart`) on a member machine of a distributed deployment,
against the interim address fact (`notes/putget-dist-plan.md` §12; a trust-boundary axiom until
#24's S2: `Proof/.../etcd/dist/ServeDist.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Perennial.Proof.CallerSupplied

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Serve(s, a)` of a started member of the view `Γ`, at an address set for it** (see the axiom's
docstring): from today's `Serve.spec` premises for a one-member start (the logger, the method sets, the
quota, the thread and receipt bounds, `grpcRepliesFit`, `srvLevels`), the started member (its member id `mid`)
whose KV names agree with the view's (`kvCongr ρ.rd.kv Γ.kv`: what every incarnation of every member of the
cluster has, `notes/etcd-dist-plan.md` §18.3), and the address `a` set to serve etcd's table for `(Γ, mid)`
(`etcdAddrAt`), `Serve` returns.

The member is tied to the view (F7 and F2's P-L1, 2026-11-26; until then auth off only, `etcdstart.memberUp` at the
lease mode `.none`, nothing tying `Γ.ls mid`):
* with auth on, `etcdstart.memberUpOnL … (Γ.au mid) Γ.kv.lm (Γ.ls mid)` uses the view's
  auth names, distinct per member. The history agrees (`ρ.rd.kv.hist = Γ.kv.hist`) and
  `Γ.cl = some ρ.rd.raft.raft.cl` ties the physical committed log to the serving member.
  A simple token uses the consistent index read at the start of Authenticate apply
  (`server/etcdserver/apply/backend.go:158`, `server/auth/simple_token.go:215–225`).
  That index counts empty entries too (`server/etcdserver/server.go:2012–2025`).
* with auth off, `etcdstart.memberUpL … Γ.kv.lm (Γ.ls mid)` (`memberUp`'s);
* in both, the member's lessor is at the view's name `Γ.ls mid` and its lease subsystem at the view's mode `Γ.kv.lm`.
Why (F7 reviews A and C, 2026-11-26): address facts are minted for any `Γ` (`etcdAddr_set`), so without these
premises a start could publish a `Γ` whose `au`/`ls` names it allocated and owns, and refute every auth-on and
lease axiom's success arm. With them, `Γ.au mid` and `Γ.ls mid` are the serving member's real names, held
through the member's exclusive resources (`NewServer_dist`'s `authNamesFreshD γa` and `Hlslot`), so two members
cannot share them. The distinct-auth-names premise kept here is redundant given the tie; the lessor's
distinctness stays a premise of the four lease axioms. `etcdSvc`'s intended interpretation then says that an
auth-on member's entries are the `etcd*SpecOn` handlers at `T := False` (no TLS identity: `ClientCertAuthEnabled`
false in `deployment`'s configuration).

**With auth off the table's KV entries are defined** (stage B′, 2026-11-28, `S2Interim.lean`'s `etcdSvc`: the
view specs `etcd*SpecV Γ.kv`, flagged `nr`; `Txn`'s `etcdTxnSpecVLW`, which also admits, at the revocable lease
mode, a transaction whose puts carry leases, as etcd's `Txn` serves it: #90 step 2 (c), 2026-12-08). Serving them claims, of a real auth-off member, that its KV
handlers through etcd's unary chain meet the view specs and never return a refusal (`grpcRunNRMd`): the auth
store stays disabled (no proof can call the Auth service of an auth-off view: it has no entry, since #84 part 2
W (c), 2026-12-05; until then its entries were `etcdSvcRest`'s, with no law),
and the member is a voter for its whole life (`NewServer`'s `bootCfgFresh`: a member of a new cluster's initial
membership; etcd has no voter-to-learner change). The axiom's docstring has the argument, `notes/etcdsvc-b.md`
the details. The statement's text is unchanged.

**Condition C** (re-reviews A and C, 2026-11-26): the auth-on drafts (`AuthViewDist.lean`) that read `Γ.au mid`
are sound only while *every* route that serves `etcdSvc Γ mid` for an auth-on `Γ` requires
`etcdstart.memberUpOn(L) … (Γ.au mid) …`, as this text does. No other serve axiom (an in-process `Serve`,
`grpc.Server.Serve` over a table, a later `Serve_dist` variant) may serve an auth-on `Γ` without this tie.

**Restarts are outside it** (the no-crash line only): `memberUpOnL`/`memberUpL` hold of a member's first
incarnation. A member restarted after a crash cannot re-serve at the same `Γ.ls mid`/`Γ.au mid`: the lessor slot
`lease.lessorSlot (Γ.ls mid)` closes once, at the first `NewLessor` (and `srvLeaseRd`'s restart branch is mode
`.none` only), and `authNamesFreshD (Γ.au mid)` needs the history at `[bootState]`, which has grown. Serving a
fixed `Γ` across crashes is a crash-line item.

The distinct-auth-names premise binds only auth-on views (re-review C's N2: `Γ.au` is never read with auth off,
so an auth-off start need not pad it).
The caller's rep (the started member, `etcdstart.memberUpOnL`/`memberUpL`) is marked `callerSupplied` per coordinator-E's ruling (i) (etcd-grove#94 7757790827, `notes/axiom-review/pindist.md` "(i)"; 2026-12-16): the identity, so the meaning is unchanged; the pin gate reports the interface methods inside it as caller-supplied (`cs`). -/
abbrev Serve_dist.spec
    (PC : Loc → NetNames GF → w64 → IProp GF := fun s γn id => etcdstart.srvPeerCtl γn s id)
    -- (etcd-grove#94 interp-reach servedist, 2026-12-19) the member's lease part, `srvLeaseRd` by default
    (LR : Loc → apply.AEnv GF → lease.Mode → IProp GF := fun s E m => etcdstart.srvLeaseRd s E m) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl),
  -- with auth on, distinct auth names per member (the lease review's form; redundant given the tie below;
  -- guarded, re-review C's N2)
  (Γ.auth = true → ∀ a b : w64, Γ.au a = Γ.au b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv ∧
          (Γ.auth = false ∨ (ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl))⌝ ∗
      -- the member's auth names `Γ.au mid` (auth on), its lessor `Γ.ls mid`, its lease mode `Γ.kv.lm`
      callerSupplied (if Γ.auth then etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid) (PC := PC s γn mid) (LR := LR)
        else etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid) (PC := PC s γn mid) (LR := LR)) ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload: auth off, its pin; on, none
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- **`Serve_dist.spec` with the member's process fact in place of its peer control** (etcd-grove#94 pinH, interp-reach,
2026-12-16; ledger of that date, "`Serve_dist`: the process fact for the peer control"): the started member's
`memberUpL`/`memberUpOnL` hold `∃ γd, srvProcOk γn s mid γd` (its logger, member id, cluster, stats and raft node, as
the server keeps them) where `Serve_dist.spec` has `etcdstart.srvPeerCtl γn s mid`, which adds the transport's state
`trState` (whose peers' stream writers reach net/http's `respWriterOpq`) and one of its reader tokens. The statement of
`Serve_dist.wp_proof` (an axiom until 2026-12-19, since a theorem, `ServeOnNCLinked.lean`; under `leasePeersOk` until
narrow R1, 2026-12-21, which put the trust-boundary axiom `EtcdServer.leaseTimeToLive.implOk_peerProto` in its place): it
asks less than `Serve_dist.spec` (`srvPeerCtl` gives the process fact, `srvPeerCtl_procOk`), which is the theorem
`Serve_dist.wp_proof_lit`. True of Go: `Serve` builds the client gRPC
server and its handlers, which never call the raft transport (the peer server is `PeerServe_dist`'s); of the peer
control only the member id is read (`ServeOffLinked.lean`'s `servesOff_law_holds`).
(etcd-grove#94 interp-reach servedist, 2026-12-19; ledger of that date, "`Serve_dist`: the lease reader side without the
peers' round tripper") Also with the member's lease part `etcdstart.srvLeaseRdN` in place of `srvLeaseRd`: without the
peers' round tripper `srvPeerRt` (whose `transport.peerRtOk` reaches net/http's sealed client predicates), which only
the keep-alive's renewal forwards through (`raftLeaseRenew_of_server`), and the table has no `LeaseKeepAlive` entry;
`srvLeaseRd` gives it (`srvLeaseRd_N`). -/
abbrev Serve_dist.specN : Prop :=
  Serve_dist.spec (GF := GF) (hG := hG) (PC := fun s γn id => iprop(∃ γd, srvProcOk γn s id γd))
    (LR := fun s E m => etcdstart.srvLeaseRdN s E m)

/-- **`Serve_dist.spec`'s auth-off half** (#84 part 2, step C, 2026-12-05; `notes/p2-serve.md` T3/T4): the
statement at `Γ.auth = false`, with the deployment's lease premise `leasePeersOk` (the in-process lease run
contracts' premise, `raftLeaseRead_server`; the top level's `EtcdEnv.leasePeers` has it). The target of the
theorem `Serve_dist.wp_proofOff` (unlinked until the KV entries' no-refusal facts are proved:
`notes/p2-serve-nr-interface.md`). Its text is `Serve_dist.spec`'s at `Γ.auth = false` (the guarded premises
dropped as vacuous), plus `leasePeersOk`. -/
abbrev Serve_dist.specOff : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl),
  Γ.auth = false → leasePeersOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv⌝ ∗
      etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid) ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload: auth off, its pin; on, none
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- The auth-on half of `Serve_dist.spec` carries the same history and committed-log
equalities, including `Γ.cl = some ρ.rd.raft.raft.cl`. The crash proof uses the proved
`Serve_dist.specAtOn_live` for this case. -/
abbrev Serve_dist.specOn : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl),
  Γ.auth = true →
  (∀ a b : w64, Γ.au a = Γ.au b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv ∧ ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl⌝ ∗
      etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid) ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload: auth off, its pin; on, none
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
