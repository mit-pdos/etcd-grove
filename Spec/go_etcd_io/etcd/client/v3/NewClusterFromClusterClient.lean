/-
`clientv3.NewClusterFromClusterClient(remote, c)` (`client/v3/`; the in-process client of `v3client.New`, real start-up P9). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCtxClient

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `NewClusterFromClusterClient(remote, c)` of any stub `remote` and a client `c`: a new `*cluster` over `remote` with the
client's call options (`clusterOver`), as a `Cluster`. Nothing is asked of the stub: the constructor only stores it. Scope:
`c` is not nil (Go allows a nil client, whose call options are then nil; `v3client.New` passes its own). -/
abbrev NewClusterFromClusterClient.spec : Prop :=
  ∀ (remote : GoInterface) (c : Loc) (sl : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ ⌜c ≠ null⌝ ∗ clientF c go!"callOpts" ↦□ sl }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.NewClusterFromClusterClient)) (Val #remote)) (Val #c))
  {{ (v : GoInterface), RET #v; ∃ p : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.cluster.ty) #p⌝ ∗ clusterOver p remote sl }}

end spec

end EtcdGrove
end Perennial
