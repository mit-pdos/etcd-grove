/- Lean-first (no Rocq counterpart).

`prevOpts(opts, prev)` (txnwork.go, SCW 11): the owned options `opts`, with `WithPrevKV()` appended when
`prev` (`prevOptsM`). New 2026-12-21.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev prevOpts.spec : Prop :=
  ∀ (sl : GoSlice) (gs : List (OpFull → OpFull)) (prev : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ optsOwn sl gs }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.prevOpts)) (Val #sl)) (Val #prev))
  {{ (sl' : GoSlice), RET #sl'; optsOwn sl' (prevOptsM gs prev) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
