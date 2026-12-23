/-
Package initialization instances for `go.etcd.io/etcd/client/v3/mirror` (#102 item 8, 2026-12-22; as
`ordering/Base.lean`, over the cache's `Base.lean` instances for `clientv3` and the packages it imports). The
package has no variables and no `init`: its fact is `True`.
-/
module

public import Code.go_etcd_io.etcd.client.v3.mirror
public import GeneratedProof.go_etcd_io.etcd.client.v3.mirror
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.client.v3.mirror

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.mirror :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.mirror :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.client.v3.mirror

end Perennial
