/-
`verify.MustVerifyIfEnabled` (`server/verify/verify.go:103`), when the environment enables no check. (p2-su-close, 2026-12-25) Lean-first. Proved in
`Proof/go_etcd_io/etcd/server/v3/verify/MustVerifyIfEnabled.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.verify.Base
public import Proof.go_etcd_io.etcd.server.v3.verify.Env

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
variable [package_sem : go_etcd_io.etcd.server.v3.verify.Assumptions]

/-- **`MustVerifyIfEnabled(cfg)`** with `ETCD_VERIFY` unset: it returns. (With it set and a data directory that fails the check, the process exits.) -/
abbrev srvverify.MustVerifyIfEnabled.specUnset : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.verify.Config),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.verify ∗ ⌜etcdVerifyUnset (hG := hG)⌝ }}
    (App (Val (@! go_etcd_io.etcd.server.v3.verify.MustVerifyIfEnabled)) (Val #cfg))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
