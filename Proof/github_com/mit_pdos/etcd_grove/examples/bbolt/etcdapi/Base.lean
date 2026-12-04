/- Lean-first (no Rocq counterpart).
# `bbolt/etcdapi`: the package's initialization fact

etcdapi (`examples/bbolt/etcdapi`) has no package variable and no `init()`, so its fact is `True`;
`etc/gen-init.py` (a root, `ROOTS`) generates its `Init.lean` over this instance. The imports give
the instances of the packages it imports: bbolt's and its errors' (`Proof/go_etcd_io/bbolt/PkgInit`),
porcupine's, `net`'s and `scw`'s (the part `Net/`'s), `os`'s and `syscall`'s (`Proof/os/PkgInit`,
`Proof/syscall/PkgInit`), and Perennial's `math/rand`, `sync`, `time`.
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
public import Proof.go_etcd_io.bbolt.PkgInit
public import Proof.os.PkgInit
public import Proof.syscall.PkgInit
public import Proof.github_com.anishathalye.porcupine.Base
public import Net.Proof.net.Base
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Base
public import Perennial.Proof.math.rand.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi :=
  build_get_is_pkg_init_wf

end init

end github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
end Perennial
