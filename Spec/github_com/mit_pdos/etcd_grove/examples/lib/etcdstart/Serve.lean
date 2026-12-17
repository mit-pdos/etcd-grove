/-
`Serve(s, addr)` (`examples/lib/etcdstart/common.go`; 2026-10-22, D33): a started member's gRPC API served
on a listener at `addr` -- `v3rpc.Server(s, nil, nil, grpc.KeepaliveEnforcementPolicy(...))` (the
clients' keepalive pings allowed every 5s, as etcd's `embed`; since 2026-10-23,
`notes/client-timeouts-plan.md` D-T5, as linkv3p's `startMember` since D28), `net.Listen("tcp",
addr)`, `go gs.Serve(l)`; what the examples' `Main`s did after `Start`. Lean-first (no Rocq
counterpart). The policy is a neutral server option (D28's trust-boundary axiom
`grpc.KeepaliveEnforcementPolicy`): the triple does not mention it.

**The triple:** from a started member's views in its auth mode and serving resources (`memberUp`'s
or `memberUpOn`'s, at its apply environment `E`, request names `ρ`, read names `γr` and
configuration `cfg`: `isServerReqM ρ.kv.au`, `isServerReadM ρ.kv.au`, `srvAuthLb`), the right to
listen on `addr` (`netAddrFree`), and the **caller's ghost step** `G` from what `v3rpc.Server` and
`Listen` return (`grpcUpM ρ.kv.au`: the KV answers in the mode, the Auth and Lease services'
registrations) to the right to serve (`grpcServeTok`, at some server name) and the caller's `Q`: an error, or `Q` at the
KV server's cluster and member ids and the watch server's state. One spec for both modes (the auth
component's stage 5, 2026-11-05; until then `Serve.specOn` with auth on): an auth-off caller reads
its `grpcUp` off the step's input by `grpcUpM_false` at its mode `false` (its views by
`serveViews_off`), an auth-on one its `grpcUpOn` by `grpcUpM_true`. The ghost step is the
caller's because what it registers at the address differs among the examples (etcd's KV calls,
`client.etcd_kv_started`; with the watch server's facts, watchkv's `wk_served`; with the member's
refusal-freedom first, `etcd_noRefusal`); it is a wand, which may hold the caller's own resources
(the request slots `memberUp` left) in its closure.

**The premises** (in the precondition): the configuration's logger a zap logger (`zapLoggerOk`;
`v3rpc.Server` logs through it; premise fixes 6, until then not `nil`), no tracer options, no
progress-notify interval (`memberUp`'s); `v3rpc.Server`'s (the gRPC service values' method sets,
the backend under its quota); the auth mode not `.any` (`raftKV_serverM`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

/-- See the file header. -/
abbrev Serve.spec : Prop :=
  ∀ (s : Loc) (addr : GoString) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Q : w64 → w64 → v3rpc.WSrv GF → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk cfg.Logger' ∗
      ⌜(cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧ cfg.WatchProgressNotifyInterval' = 0 ∧
        v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ E.authMode ≠ .any ∧
        threadBound GF ≤ 2 ^ 28 ∧
        cfg.MaxTxnOps' = W64 128⌝ ∗
      netAddrFree (GF := GF) addr ∗
      isServerReqM ρ.kv.au s E ρ ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload (auth off: its pin; on: `none`)
      kvWlIsM ρ.kv.au ρ.kv wl ∗
      isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
      srvServeFacts s E cfg ∗ srvWatchBuilt s E ∗
      srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
      (∀ (gs : Loc) (lis : GoInterface) (cid mid : w64) (R : v3rpc.WSrv GF),
        grpcUpM ρ.kv.au s E ρ γr wl gs lis addr cid mid R ={⊤}=∗
          (∃ Svc, grpcServeTok gs lis addr Svc) ∗ Q cid mid R) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve))
      (Val #s)) (Val #addr))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (cid mid : w64) (R : v3rpc.WSrv GF), Q cid mid R) }}

end spec

end etcdstart
end EtcdGrove
end Perennial
