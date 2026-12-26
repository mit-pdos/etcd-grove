/-
`NewClient(addr, lg)` (`examples/lib/etcdstart/common.go`; 2026-10-22, D33): a client of the one endpoint
`addr` -- `NewClients({addr}, lg)` since 2026-10-23 (`notes/client-timeouts-plan.md` D-T1: the
examples' client configuration, etcdctl's timeouts and keepalive, the default retries; until then
`clientv3.New(Config{Endpoints: {addr}, Logger: lg})` inline). Lean-first (no Rocq counterpart).

**The triple:** `NewClients.spec` at the one-element slice (`plainEndpoints` of it from the plain
endpoint): a new client of `[addr]` at the watch environment `V`, the caller's choice, that dials
with no proxy (`clientNoProxy`, since 2026-11-24), or an error and `nil`.
-/
module

public import Proof.google_golang_org.grpc.TracingOff
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

/-- See the file header. -/
abbrev NewClient.spec : Prop :=
  ∀ (addr : GoString) (lg : Loc) (V : client.WEnv GF),
  plainEndpoint addr → threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗ tracingOff ∗ levelTok 0 ∗ (-- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClient))
      (Val #addr)) (Val #lg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl [addr] V ∗
        clientTokAt cl [addr] (fun _ => iprop(False)) ∗ clientNoProxy cl) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

end spec

end etcdstart
end EtcdGrove
end Perennial
