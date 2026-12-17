/-
The package fact of `net.http.internal` (the part `Net/`'s translation, the toolchain's chunked writer
with its bodies): `internalInit`, its two variables net/http's initializer reads, `ErrBodyNotAllowed`
and `ErrAbortHandler` (`common.go:10-11`), each holding its `errors.New` error, read-only for good
(#61, 2026-12-16: net/http's `ErrBodyNotAllowed = internal.ErrBodyNotAllowed`, `ErrAbortHandler =
internal.ErrAbortHandler`). Its initializer is `Init.lean` (`etc/gen-init.py`).
-/
module

public import Net.GeneratedProof.net.http.internal
public import Proof.errors.NewVar
public import Proof.bufio.PkgInit
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net.http.internal

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The package's fact (see the file header). -/
def internalInit : IProp GF :=
  iprop(EtcdGrove.errorsNewVar ErrBodyNotAllowed
      go!"http: request method or response status code does not allow body" ∗
    EtcdGrove.errorsNewVar ErrAbortHandler go!"net/http: abort Handler")

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.net.http.internal :=
  define_is_pkg_init internalInit

instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.net.http.internal :=
  build_get_is_pkg_init_wf

/-- The package's fact, from its `isPkgInit`. -/
theorem internalInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.net.http.internal ⊢ internalInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.net.http.internal

end def_

end net.http.internal
end Perennial
