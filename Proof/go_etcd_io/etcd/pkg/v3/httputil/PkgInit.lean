/-
The package-initialization instance of etcd's `go.etcd.io/etcd/pkg/v3/httputil`. Its fact is `True`:
the package has no initialized variable. Its `wp_initialize'` is `Init.lean` (generated,
`etc/gen-init.py`). Here, not in the server's `BaseApply.lean` (where it was until 2026-12-05), so that
`leasehttp`, whose translated `TimeToLiveHTTP` imports `httputil`, has it without the server.
-/
module

public import GeneratedProof.go_etcd_io.etcd.pkg.v3.httputil
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.io.Base
public import Proof.net.http.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace go_etcd_io.etcd.pkg.v3.httputil

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.httputil :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.httputil :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.pkg.v3.httputil

end init

end Perennial
