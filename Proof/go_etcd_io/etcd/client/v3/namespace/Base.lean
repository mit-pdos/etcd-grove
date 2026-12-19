/-
Package initialization instances for `go.etcd.io/etcd/client/v3/namespace` (#100, 2026-12-19; the
counterpart of `Proof/go_etcd_io/etcd/client/v3/leasing/Base.lean`, which reuses the cache's
`Base.lean` instances for `clientv3`, `rpctypes`, `etcdserverpb` and grpc's `codes`/`status`). Its
standard-library imports (`context`, `sync`) are Perennial's.

The package has no package-level variable and no `init`: no fact.
-/
module

public import Code.go_etcd_io.etcd.client.v3.«namespace»
public import GeneratedProof.go_etcd_io.etcd.client.v3.«namespace»
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.client.v3.«namespace»

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.client.v3.«namespace»

end Perennial
