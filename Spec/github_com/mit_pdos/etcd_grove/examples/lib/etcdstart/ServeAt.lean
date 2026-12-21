/-
`Serve(s, addr)` (`examples/lib/etcdstart/common.go`) at an address whose net protocols are already set (#84 part 2,
step C, 2026-12-05; `notes/p2-serve.md` §1): `Serve.spec` (`Serve.lean`) with `net.Listen` at a set address
(`net.Listen.specProto`, from `addrProto addr P Q`) in place of an unreserved one (`netAddrFree addr`). What
`Serve_dist.specOff`'s proof runs, at the address `etcdAddrAt` set to etcd's table. Lean-first (no Rocq counterpart).

**The triple:** `Serve.spec`'s premises, but the right to listen at `addr` is the persistent `addrProto addr P Q`
(the listening token lent and given back by the protocols' invariant), and the caller's ghost step `G` takes
`grpcUpMAt` (`grpcUpM` with the listener open at `addr`, `netListenerOpen`, and no claim or leftover of the address).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

/-- See the file header. -/
abbrev Serve.specAtWith (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF) : Prop :=
  ∀ [HasExt netExt] [NetProtoGS] (s : Loc) (addr : GoString) (P P' : Proto GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Q : w64 → w64 → v3rpc.WSrv GF → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk cfg.Logger' ∗
      ⌜(cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧ cfg.WatchProgressNotifyInterval' = 0 ∧
        v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ E.authMode ≠ .any ∧
        threadBound GF ≤ 2 ^ 28 ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
      addrProto (Gg := hG.goose_globalGS) addr P P' ∗
      isServerReqM ρ.kv.au s E ρ ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload (auth off: its pin; on: `none`)
      kvWlIsM ρ.kv.au ρ.kv wl ∗
      isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
      srvServeFacts s E cfg ∗ srvWatchBuilt s E ∗
      srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
      (∀ (gs : Loc) (lis : GoInterface) (cid mid : w64) (R : v3rpc.WSrv GF),
        grpcUpMAt ρ.kv.au s E ρ γr wl gs lis addr cid mid R extra ={⊤}=∗
          (∃ Svc, grpcServeTok gs lis addr Svc) ∗ Q cid mid R) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve))
      (Val #s)) (Val #addr))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (cid mid : w64) (R : v3rpc.WSrv GF), Q cid mid R) }}

/-- The ordinary server startup requires no additional Maintenance result. -/
abbrev Serve.specAt : Prop :=
  Serve.specAtWith (GF := GF) (fun _ _ _ => iprop(True))

end spec

end etcdstart
end EtcdGrove
end Perennial
