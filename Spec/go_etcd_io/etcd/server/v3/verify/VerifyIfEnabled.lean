/-
`verify.VerifyIfEnabled` (`server/verify/verify.go:93`), when the environment enables no check. (p2-su-close, 2026-12-25) Lean-first. Proved, with
its callees linked, in `Proof/go_etcd_io/etcd/server/v3/verify/VerifyIfEnabledLinked.lean`.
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

/-- **`VerifyIfEnabled(cfg)`** with `ETCD_VERIFY` unset: no check, and nil. (With it set, `Verify` reads the whole data directory, and may panic.) -/
abbrev srvverify.VerifyIfEnabled.specUnset : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.verify.Config),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.verify ∗ ⌜etcdVerifyUnset (hG := hG)⌝ }}
    (App (Val (@! go_etcd_io.etcd.server.v3.verify.VerifyIfEnabled)) (Val #cfg))
  {{ RET #GoInterface.nil; True }}

end spec

end EtcdGrove
end Perennial
