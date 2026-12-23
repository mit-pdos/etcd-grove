/- Read the optional storage version under the backend read lock.
The snapshot may be taken later, so this read does not date the image. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

abbrev schema.ReadStorageVersion.spec : Prop :=
  ∀ (rt : GoInterfaceOk) (RT : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      metaReadTxAny rt RT ∗ RT }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.ReadStorageVersion)) (Val #(GoInterface.ok rt)))
  {{ (v : Loc), RET #v; RT ∗ (⌜v = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}

end spec

end EtcdGrove
end Perennial
