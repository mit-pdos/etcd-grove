/-
`(*namingConn).UpdateState(s)`: the recorder adds the addresses of the reported state (`connOk`'s contract, with the
resource `nmConn`).
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingVals
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev namingConn.UpdateState.spec : Prop :=
  ∀ (l : Loc) (sl : GoSlice) (addrs : List GoString) (c c' : Nat) (ups : List EpUp) (γ : KVNames)
    (target : GoString), c ≤ c' → epAddrs ups addrs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ nmConnMu l ∗ nmConn l γ target c ∗ grpcEpsAt sl addrs ∗ epSince γ target c' ups }}
    (App (Val (l @!! go.GoType.PointerType client.namingConn.ty @!! go!"UpdateState")) (Val #(grpcStateVal sl)))
  {{ RET #GoInterface.nil; nmConn l γ target c' }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
