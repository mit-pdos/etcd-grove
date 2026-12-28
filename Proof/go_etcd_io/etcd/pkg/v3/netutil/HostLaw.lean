/-
**`netutil.GetDefaultHost.law`**: `netutil.GetDefaultHost.spec` at every Goose semantics and ghost state, one `Prop` to thread (mainarm, 2026-12-28).

Since `examples/etcd/dist/server` imports `etcdmain` (the Go change of `p2-realmain`, `3ea5e612447`: `server.EtcdMain`), its initializer runs `embed`'s,
whose `init()` calls `GetDefaultHost`. Its spec has no proof (the function is translated names-only, `Spec/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`),
so every theorem about a program of `dist.server` takes this law; `netutil.GetDefaultHost.law_holds` gives it from the trust-boundary axiom
`netutil.GetDefaultHost.implOk` (approved, coordinator-E #102 8093172683), at the package's `Assumptions`, which every importer's give. Defs tier.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `netutil.GetDefaultHost.spec` at every semantics, ghost state and `netutil.Assumptions` (see the file header). -/
abbrev netutil.GetDefaultHost.law : Prop :=
  ∀ [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
    [go.Semantics] [_root_.Perennial.go_etcd_io.etcd.pkg.v3.netutil.Assumptions], netutil.GetDefaultHost.spec (GF := GF) (hG := hG)

end EtcdGrove
end Perennial
