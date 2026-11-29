/-
Lean-first (no Rocq counterpart).

# The hashicorp raft checker's package initialization (#68 H1, 2026-11-29)

`examples/antithesis/check` (the Go transcription of Antithesis's `HashicorpRaft.tla` and
`RaftBinding.tla`, `notes/hraft-antithesis-plan.md`) has no package-level variable (its kinds, roles
and field bits are constants), so its package fact is `True`; it imports nothing. As etcd's checker's
(`Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/check/Base.lean`).
-/
module

public import Dsverify.GeneratedProof.github_com.hashicorp.raft.examples.antithesis.check

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.hashicorp.raft.examples.antithesis.check

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check :=
  build_get_is_pkg_init_wf

end init

end github_com.hashicorp.raft.examples.antithesis.check

end Perennial
