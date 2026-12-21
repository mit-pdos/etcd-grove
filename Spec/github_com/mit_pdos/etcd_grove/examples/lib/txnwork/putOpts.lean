/- Lean-first (no Rocq counterpart).

`putOpts(ign)` (txnwork.go): the client's options of a put with the flags `ign` (`putOptsM`), owned (`prevOpts` appends to it; restated 2026-12-21, SCW 11: was `optsAt`). New.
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
abbrev putOpts.spec : Prop :=
  ∀ (ign : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putOpts)) (Val #ign))
  {{ (sl : GoSlice), RET #sl; optsOwn sl (putOptsM ign) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
