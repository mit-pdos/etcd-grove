/-
`AwaitAccept(addrs)` (`examples/etcd/dist/client/await.go`): a liveness wait, dialing every address until it
accepts a connection, closing it unused (each address's net protocols, `addrProto`, some `P`/`Q`: a dial deposits the acceptor's end at
the address, `dial_rdl_au`; K8-37, the spec K8-35 wrote could not be proved without them). Lean-first (no Rocq counterpart); k8s-dist K8-35, a callee of
`k8s/dist.RunStore`. Its answer is a liveness report: no caller relies on it, so the post says nothing of it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- `AwaitAccept(addrs)` returns (see the file header). -/
abbrev AwaitAccept.spec : Prop :=
  ∀ [NetProtoGS] (addrs : GoSlice) (addrsL : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      addrs ↦*□ addrsL ∗ ([∗list] a ∈ addrsL, ∃ P Q, addrProto (Gg := hG.goose_globalGS) a P Q) }}
    (App (Val (@! client.AwaitAccept)) (Val #addrs))
  {{ (b : Bool), RET #b; True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
