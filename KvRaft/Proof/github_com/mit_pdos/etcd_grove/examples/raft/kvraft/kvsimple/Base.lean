/- Lean-first (no Rocq counterpart).
# `raft/kvraft/kvsimple`: the package's initialization fact (2026-12-02)

kvsimple (`examples/raft/kvraft/kvsimple`, notes/scw-raft-simple.md) has no package variable, so its
fact is `True`; `etc/gen-init.py` (`KVRAFT_INITS`) generates its `Init.lean` over this instance.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Base
public import KvRaft.Proof.go_etcd_io.raft.v3.Base
public import KvRaft.GeneratedProof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple
public import Perennial.Proof.math.rand.Base
public import Perennial.Proof.time.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple :=
  build_get_is_pkg_init_wf

end init

end github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple

end Perennial
