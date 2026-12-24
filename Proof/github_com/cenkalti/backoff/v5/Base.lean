/-
The package fact of `github.com/cenkalti/backoff/v5` (`True`): its variables are read by etcd's
tracing only, which no configuration of the deployment turns on (real start-up's initializers,
2026-12-24, `notes/real-startup-plan.md`, section 10). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.github_com.cenkalti.backoff.v5
public import Perennial.Proof.context.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.cenkalti.backoff.v5

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.cenkalti.backoff.v5 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.cenkalti.backoff.v5 :=
  build_get_is_pkg_init_wf

end init

end github_com.cenkalti.backoff.v5
end Perennial
