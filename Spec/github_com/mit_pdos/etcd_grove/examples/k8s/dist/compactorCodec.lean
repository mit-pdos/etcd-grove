/- Lean-first (no Rocq counterpart).
`compactorCodec()` (`examples/k8s/dist/compactor.go`): the compactor workload's codec computes `compSvc`'s
encodings and decodings (`wireOk`; a report has no unknown answers).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]

/-- See the file header. -/
abbrev compactorCodec.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.compactorCodec)) (Val #()))
  {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd; wireOk (compSvc (hG := hG)) cd }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
