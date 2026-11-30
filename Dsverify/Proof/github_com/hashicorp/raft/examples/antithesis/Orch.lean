/- Lean-first (no Rocq counterpart).

#68 H2b: `antithesis.Orch`'s proof: `OrchRun(d, 1 + Rnd(MaxOps), 0, AdminMs)`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.Orch
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.OrchRun
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Rnd

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [NaInvG GF]

set_option goose.wp.extras true

theorem Orch.wp_proof (wp_Rnd : hraftnet.Rnd.spec (GF := GF)) (wp_OrchRun : OrchRun.spec (GF := GF)) :
    Orch.spec (GF := GF) := by
  intro v D
  wp_start as Hpre
  ihave #Hpkh : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Rnd (W64 1048576) (by decide)) as %r %Hr
  have h1 : 1 ≤ uint.Z (W64 1 + r) := by word
  have h2 : uint.Z (W64 1 + r) ≤ 2 ^ 20 := by word
  have h3 : uint.Z (W64 50) + 1 < 2 ^ 64 := by decide
  wp_apply (wp_OrchRun v D (W64 1 + r) (W64 0) (W64 50) h1 h2 h3) $$ [Hpre]
  · iframe Hpre
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
