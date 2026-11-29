/- Lean-first (no Rocq counterpart).
`decObj(d)` (`examples/k8s/dist/storecodec.go`): reads an object: the decoder's bytes were its encoding
(`objBytes`) followed by the rest, which it keeps, every read so far having succeeded; or its flag is false
(`decPost`).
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
abbrev decObj.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions] (d : Loc) (bs : List w8) (ok : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗ ownDec d bs ok }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.decObj)) (Val #d))
  {{ (o : Obj), RET #o; decPost d bs ok objBytes o }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
