/-
`cloneCommittedEntries(ents)` (raft.go, etcd-io/etcd#22496): a copy of the committed entries'
slice, backed by an array of its own (`nil` when empty). Lean-first; pr-nocrash etcd#22496
(2026-11-27).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`cloneCommittedEntries(ents)`** of a read-only slice of entry pointers `ceL`: a slice holding
the same pointers (read-only: the caller hands it to the apply loop, which only reads it). -/
abbrev cloneCommittedEntries.spec : Prop :=
  ∀ (es : GoSlice) (ceL : List Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ es ↦*□ ceL }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.cloneCommittedEntries)) (Val #es))
  {{ (cp : GoSlice), RET #cp; cp ↦*□ ceL }}

end spec

end EtcdGrove
end Perennial
