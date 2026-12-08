/-
net/rpc's `wp_initialize'` (issue #61, 2026-11-28: until then an interim trust-boundary axiom in
`Init.lean`): `InitFirst.lean`'s `wp_initialize'_of`, given `NewServer`'s proof with an owned
registry (`NewServer.wp_proof_owned`). A linking module (CLAUDE.md "Import tiers": it applies a
function's proof); the generated initializers of the packages importing net/rpc take it from here
(`etc/gen-init.py`'s `NET_LINKED_INITS`).
-/
module

public import Net.Proof.net.rpc.Init
public import Net.Proof.net.rpc.InitFirst
public import Net.Proof.net.rpc.NewServerOwned

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace net.rpc

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem' : net.rpc.Assumptions]

/-- net/rpc's initializer establishes its package fact (`rpcInit`) and, before it, those of every
package it reaches (`GetIsPkgInitProp`: its imports' initializers run first). -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.net.rpc get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) pkg_id.net.rpc }} :=
  wp_initialize'_of NewServer.wp_proof_owned get_is_pkg_init Hinit

end init

end net.rpc
end Perennial
