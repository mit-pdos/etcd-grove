/-
`embed.updateCipherSuites(tls, ss)` (`server/embed/config.go:900`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/updateCipherSuites.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`embed.updateCipherSuites(tls, nil)`**: with no suite asked for, the TLS configuration is left as it is and there is
no error. (With suites it calls `tlsutil.GetCipherSuites`, which is not translated.) -/
abbrev embed.updateCipherSuites.spec : Prop :=
  ∀ (tls : Loc) (t : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (ss : GoSlice), ss.len = W64 0 →
  {{ (tls ↦ t : IProp GF) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.embed.updateCipherSuites)) (Val #tls)) (Val #ss))
  {{ RET #interface.nil; tls ↦ t }}

end spec

end EtcdGrove
end Perennial
