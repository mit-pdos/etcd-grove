/-
github.com/golang/protobuf v1.5.4's `proto` (translated from its model, `models/golang-protobuf/proto`:
`Merge`, `MessageV2` and the package's variables with their initializers; #101 item 7, 2026-12-21): its
package fact, `True` (`Merge` and `MessageV2` read no variable).
-/
module

public import GeneratedProof.github_com.golang.protobuf.proto
public import Proof.google_golang_org.protobuf.PkgInit
public import Proof.google_golang_org.protobuf.protoadapt.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace github_com.golang.protobuf.proto

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.golang.protobuf.proto :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.golang.protobuf.proto :=
  build_get_is_pkg_init_wf

end init

end github_com.golang.protobuf.proto
end Perennial
