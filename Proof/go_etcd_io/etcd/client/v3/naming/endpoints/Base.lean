/-
Package initialization instances for `go.etcd.io/etcd/client/v3/naming/endpoints` (#102 item 7, 2026-12-22; as `ordering/Base.lean`). Its fact is
`True`: it has no package variable.
-/
module

public import Code.go_etcd_io.etcd.client.v3.naming.endpoints
public import GeneratedProof.go_etcd_io.etcd.client.v3.naming.endpoints
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.encoding.json.Base
public import Proof.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.client.v3.naming.endpoints

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.client.v3.naming.endpoints

end Perennial
