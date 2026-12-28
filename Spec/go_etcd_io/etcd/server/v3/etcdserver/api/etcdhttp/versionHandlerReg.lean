/-
`versionHandler(server, fn)` (`server/etcdserver/api/etcdhttp/version.go:34`) as its registration uses it: it returns a function, not `nil`, and calls neither
argument. A weaker companion of `versionHandler.lean`'s spec, which also says what the function answers and so needs a server. Lean-first (real start-up, 2026-12-26).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev etcdhttp.versionHandler.specReg : Prop :=
  ∀ (server : GoInterface) (fn : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler)) (Val #server)) (Val #fn))
  {{ (f : GoFunc), RET #f; ⌜f ≠ func.nil⌝ }}

end spec

end EtcdGrove
end Perennial
