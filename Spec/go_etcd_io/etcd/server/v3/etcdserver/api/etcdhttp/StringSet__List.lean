/-
`s.List()` (`server/etcdserver/api/etcdhttp/health.go`): a set's strings.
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

/-- `s.List()`: a fresh slice of the set's strings, each once, in some order (Go's map order); the set is only read. -/
abbrev etcdhttp.StringSet.List.spec : Prop :=
  ∀ (mp : Loc) (m : GMap GoString Unit) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ mp ↦${dq} m }}
    (App (Val (mp @!! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.StringSet.ty @!! go!"List")) (Val #()))
  {{ (sl : GoSlice) (ks : List GoString), RET #sl; mp ↦${dq} m ∗ sl ↦* ks ∗ ownSliceCap GoString sl (DFrac.own 1) ∗
      ⌜ks.Nodup ∧ ∀ k, k ∈ ks ↔ (m !! k).isSome⌝ }}

end spec

end EtcdGrove
end Perennial
