/-
`namingWrites(cli, em)`: the updates sent, the last one the registration of `last`, and what the `List`s between them
returned.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingVals
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingEnv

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
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev namingWrites.spec : Prop :=
  ∀ (cl api m : Loc) (N : NmNames) (γr : ServerRaftNames) (γk : KVNames),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗ isEM m cl go!"nm/svc" ∗ namingCli cl api γk false ∗ nmEnv N γr γk ∗ epLaw γk go!"nm/svc" ∗
      nmSent N [] }}
    (App (App (Val (@! client.namingWrites)) (Val #cl)) (Val #(emIface m)))
  {{ (osl lsl : GoSlice), RET (PairV #osl #lsl); levelTok 0 ∗ ∃ (ops : List (NmId × Bool)) (ok : Bool),
      nmOps osl N (ops ++ [(.last, ok)]) ∗ nmLists lsl γk }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
