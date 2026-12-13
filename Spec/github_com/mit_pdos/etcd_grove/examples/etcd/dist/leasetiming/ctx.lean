/- Lean-first (no Rocq counterpart).

`ctx()` (`examples/etcd/dist/leasetiming`): `context.WithTimeout(context.Background(), etcdstart.RequestTimeout)`. A
context the client's calls accept (`ctxOk`, and `ctxErrClient`: its error is one the client's error paths handle) and
its cancel, callable any number of times. The premise is the client's (`errors.AsTarget` of rpctypes' `EtcdError`, as
`etcd_dist_client.leaseGrant.spec`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClientLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev ctx.spec : Prop :=
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx)) (Val #()))
  {{ (c : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (cancel : GoFunc),
      RET (PairV #(interface.ok c) #cancel);
      □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗ WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
      ctxOk c cd ∗ ctxErrClient c cd ∗
      -- (#90 E3, ledger Session 56) a context `WithCancel` takes (`keepAliveOnce`'s child)
      _root_.Perennial.context.isContext c cd }}

end spec

end leasetiming
end EtcdGrove
end Perennial
