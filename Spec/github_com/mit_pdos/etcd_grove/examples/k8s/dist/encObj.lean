/- Lean-first (no Rocq counterpart).
`encObj(e, o)` (`examples/k8s/dist/storecodec.go`): appends an object's encoding, every field in order in
`enc`'s encodings (`objBytes`), to the encoder's bytes.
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
abbrev encObj.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions] (e : Loc) (bs : List w8) (o : Obj),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗ ownEnc e bs }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.encObj)) (Val #e)) (Val #o))
  {{ RET #(); ownEnc e (bs ++ objBytes o) }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
