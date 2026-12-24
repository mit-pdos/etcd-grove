/-
`github.com/golang/protobuf/jsonpb` (names only but its initializer, `Code/github_com/golang/protobuf/jsonpb.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.github_com.golang.protobuf.jsonpb
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.math.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.time.Base
public import Proof.github_com.golang.protobuf.proto.Base
public import Proof.google_golang_org.protobuf.PkgInit
public import Perennial.Proof.sort.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.golang.protobuf.jsonpb

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.golang.protobuf.jsonpb :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.golang.protobuf.jsonpb :=
  build_get_is_pkg_init_wf

end init

end github_com.golang.protobuf.jsonpb
end Perennial
