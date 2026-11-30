/-
`CheckLog(l)` (`examples/k8s/compactor/export.go`; K11 of `notes/k8s-dist-k11.md`, design §4.1): `check`'s
comparisons on the values a compactor machine's `Sample` recorded, on the orchestrator. Lean-first.

**The triple:** for a `Log` value modelled by `m` (`k8s_compactor.logAt`) with `LogOk m`, it returns (does not
panic). `ParseInt` reads `FormatInt(c, 10)` back as `c`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.LogDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]

/-- See the file header. -/
abbrev CheckLog.spec : Prop :=
  ∀ (v : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) (m : LogM),
  LogOk m →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor ∗ levelTok 0 ∗
      logAt v m }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.compactor.CheckLog)) (Val #v))
  {{ RET #(); levelTok 0 ∗ (True) }}

end spec

end k8s_compactor
end EtcdGrove
end Perennial
