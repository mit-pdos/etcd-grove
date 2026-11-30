/- Lean-first (no Rocq counterpart).

`compacted(raw)` (`examples/k8s/dist/storecodec.go`): whether the store's answer `raw` is etcd's "compacted", as
Kubernetes' etcd3 storage reports it (a List's error, or a watch's Error event, with reason `Expired`). K10-39, the
last step of the `Compacted` provenance: it returns exactly the `b` of `rawComp raw b` (`etcd3/Calls.lean`: no error
and the events' answer, or the error's answer and no events), which `Serve`'s post gives with its provenance
(`rawCompOk`); the caller (`EncStoreOut`'s triple, an API server's answer) takes `b` as the answer's `Compacted`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev compacted.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (r : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Raw) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      k8s_etcd3.rawComp r b }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.compacted)) (Val #r))
  {{ RET #b; True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
