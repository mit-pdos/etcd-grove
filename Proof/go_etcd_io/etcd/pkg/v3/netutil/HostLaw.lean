/-
**`netutil.GetDefaultHost.law`**: `netutil.GetDefaultHost.spec` at every Goose semantics and ghost state, one `Prop` to thread (mainarm, 2026-12-28).

Since `examples/etcd/dist/server` imports `etcdmain` (the Go change of `p2-realmain`, `3ea5e612447`: `server.EtcdMain`), its initializer runs `embed`'s,
whose `init()` calls `GetDefaultHost`. Its spec has no proof (the function is translated names-only, `Spec/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`),
so every theorem about a program of `dist.server` takes this law until a proof or an approved trust-boundary axiom gives it. Defs tier.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `netutil.GetDefaultHost.spec` at every semantics and ghost state (see the file header). -/
abbrev netutil.GetDefaultHost.law : Prop :=
  ∀ [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
    [go.Semantics], netutil.GetDefaultHost.spec (GF := GF) (hG := hG)

end EtcdGrove
end Perennial
