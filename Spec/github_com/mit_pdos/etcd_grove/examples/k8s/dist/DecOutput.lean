/- Lean-first (no Rocq counterpart).
`DecOutput(b)` (`examples/k8s/dist/storecodec.go`): decodes `b`; when it accepts (`ok`), `b`'s bytes were the
encoding (`SOut.bytes` of `SOut.ofOut`) of the answer it returns, and nothing else.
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
abbrev DecOutput.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions] (b : GoSlice) (bs : List w8) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗ b ↦*{dq} bs }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.DecOutput)) (Val #b))
  {{ (so : github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut) (ok : Bool), RET (PairV #so #ok); ⌜ok = true → bs = SOut.bytes (SOut.ofOut so.Out' so.Compacted')⌝ }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
