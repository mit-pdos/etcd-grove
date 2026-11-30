/- Lean-first (no Rocq counterpart).
`encOutput(o)` (`examples/k8s/dist/storecodec.go`): a new slice of an answer's encoding: its output's plain
fields and its flag (`SOut.bytes` of `SOut.ofOut`; the output's `Raw` is not sent).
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
abbrev encOutput.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions] (so : github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.encOutput)) (Val #so))
  {{ (b : GoSlice), RET #b; b ↦* SOut.bytes (SOut.ofOut so.Out' so.Compacted') }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
