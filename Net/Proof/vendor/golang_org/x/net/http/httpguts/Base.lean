/-
The package fact of `vendor.golang_org.x.net.http.httpguts` (the part `Net/`'s translation):
`tokenTable` (`TokenTable.lean`), what its initializer sets `isTokenTable` to (#61, 2026-12-16: until
then `True`, the table a part of net/http's interim axiom). Its initializer is `Init.lean`
(`etc/gen-init.py`). Named by the initialization facts of `net/http` and `net/rpc`
(`Net/Proof/net/{http,rpc}/PkgInit.lean`), whose initializers reach it.
-/
module

public import Net.Proof.vendor.golang_org.x.net.http.httpguts.TokenTable

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace vendor.golang_org.x.net.http.httpguts

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.vendor.golang_org.x.net.http.httpguts :=
  define_is_pkg_init iprop(tokenTable)

instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.vendor.golang_org.x.net.http.httpguts :=
  build_get_is_pkg_init_wf

/-- The package's fact, from its `isPkgInit`. -/
theorem tokenTable_access :
    isPkgInit (PROP := IProp GF) pkg_id.vendor.golang_org.x.net.http.httpguts ⊢ tokenTable (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.vendor.golang_org.x.net.http.httpguts

end def_

end vendor.golang_org.x.net.http.httpguts
end Perennial
