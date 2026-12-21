/-
`(*corruptionChecker).handleConsistentHash(hash, peersChecked, peerCnt)` (`corrupt.go:392-414`): when
every peer was checked, record `hash.Revision` as checked (under `cm.mux`, if above the recorded one).
Lean-first (#99).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver CorruptionCheck

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `cm.handleConsistentHash(h, n, m)` returns whether every peer was checked (`n = m`); it takes
`cm.mux` as a writer (the guard of `checkerOk`) and keeps the recorded revision non-negative (it only
grows). -/
abbrev corruptionChecker.handleConsistentHash.spec : Prop :=
  ∀ (cm : Loc) (hz : GoInterface) (h : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash)
    (n m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ checkerOk cm hz }}
    (App (App (App (Val (cm @!! go.GoType.PointerType corruptionChecker.ty @!!
      go!"handleConsistentHash")) (Val #h)) (Val #n)) (Val #m))
  {{ (b : Bool), RET #b; ⌜b = decide (n = m)⌝ }}

end spec

end EtcdGrove
end Perennial
