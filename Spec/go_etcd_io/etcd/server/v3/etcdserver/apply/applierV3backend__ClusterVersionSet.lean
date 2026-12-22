/-
`apply.applierV3backend.ClusterVersionSet` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.ClusterVersionSet(r, shouldApplyV3)`** for a version that parses (`semver.MustParse` panics otherwise) and is not above the server's (`semverAtMostServer`: the cluster's `SetVersion` panics above it; the cluster-rows stage, 2026-11-02): the cluster's `SetVersion` (a critical section, or none); a downgrade logged and a snapshot forced. (T10 step 2) Its no-lock
outcome's fact: the rest state unchanged (`mPostV`'s `φ`). (#102 item 11, 2026-12-22) Without `shouldApplyV3` the
backend already holds a version (`SetVersion`'s row). -/
abbrev apply.applierV3backend.ClusterVersionSet.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (v3 : Bool) (log : mvcc.Log) (Pre Q Post : IProp GF) (v : GoString)
    (rs : apply.RestM)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      apply.clusterVersionSetIs r v ∗ ⌜semverValid v ∧ apply.semverAtMostServer v ∧ (v3 = false → apply.clusterVerIn rs.bk)⌝ ∗
      apply.mPreV v3 E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post
        (apply.clusterClV v3 E (.ver v) rs Q Post) ∗
      E.FS ∗ E.RO rs }}
    (App (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"ClusterVersionSet")) (Val #r)) (Val #v3))
  {{ RET #(); apply.mPostV v3 E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Post
      (apply.restSetVersion v3 v rs = rs) ∗
      E.FS ∗ E.RO (apply.restSetVersion v3 v rs) }}

end spec

end EtcdGrove
end Perennial
