/-
Lean-first (no Rocq counterpart).

# The package initialization of the traced deployment (`examples/antithesis`: its machines' programs, its net/rpc codec) (#68 H2, 2026-11-30)

It has no package-level variable (its errors are made by functions, its scopes and timers are
constants), so its package fact is `True` (as the checker's, `check/Base.lean`).
-/
module

public import Hraft.GeneratedProof.github_com.hashicorp.raft.examples.antithesis
public import Perennial.Proof.errors.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.github_com.goose_lang.primitive.Base
public import Hraft.Proof.github_com.hashicorp.raft.Base
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.Base
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Base
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.service.Base
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Base
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Base
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.Base
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Base
public import Net.Proof.net.Base
public import Net.Proof.net.rpc.PkgInit
public import Net.Proof.net.http.PkgInit

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.hashicorp.raft.examples.antithesis

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis :=
  build_get_is_pkg_init_wf

end init

end github_com.hashicorp.raft.examples.antithesis

end Perennial
