/-
`filterCheckList(lg, checks, excluded)` (`server/etcdserver/api/etcdhttp/health.go`), when nothing is excluded.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- With an empty exclusion set (a request's `exclude` parameters, none in this model: `http.reqAt`): every check, each once, in\nsome order (Go's map order); both sets are only read. -/
abbrev etcdhttp.filterCheckList.spec : Prop :=
  ∀ (lg cm em : Loc) (m : GMap GoString Unit) (dq dqe : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ cm ↦${dq} m ∗ em ↦${dqe} (∅ : GMap GoString Unit) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.filterCheckList)) (Val #lg)) (Val #cm)) (Val #em))
  {{ (sl : GoSlice) (ks : List GoString), RET #sl; cm ↦${dq} m ∗ em ↦${dqe} (∅ : GMap GoString Unit) ∗ sl ↦* ks ∗
      ⌜ks.Nodup ∧ ∀ k, k ∈ ks ↔ (m !! k).isSome⌝ }}

end spec

end EtcdGrove
end Perennial
