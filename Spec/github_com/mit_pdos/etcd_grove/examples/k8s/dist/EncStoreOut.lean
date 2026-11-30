/- Lean-first (no Rocq counterpart).
`EncStoreOut(out)` (`examples/k8s/dist/storecodec.go`): a new slice of the answer's encoding an API server
sends: `out`'s plain fields and the flag `c` that `compacted(out.Raw)` returns (a triple the caller gives:
`storeSvc`'s `ovAt` carries it).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]


/-- See the file header. -/
abbrev EncStoreOut.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions] (y : Output) (c : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      {{ True }} (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.compacted)) (Val #y.Raw')) {{ RET #c; True }} }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.EncStoreOut)) (Val #y))
  {{ (b : GoSlice), RET #b; b ↦* SOut.bytes (SOut.ofOut y c) }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
