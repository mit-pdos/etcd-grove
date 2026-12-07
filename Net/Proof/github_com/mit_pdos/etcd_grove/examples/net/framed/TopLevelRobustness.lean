/- Lean-first (no Rocq counterpart).

# `net/framed`: the top-level robustness result, proved

`framed_crash_robust`, stated in
`Net/Spec/github_com/mit_pdos/etcd_grove/examples/net/framed/TopLevelRobustness.lean`,
from the example's closed theorem (`Results.lean`).
-/
module

public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.net.framed.TopLevelRobustness
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.framed.Results

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.mit_pdos.etcd_grove.examples.net.framed

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet
  netExtsCrashInterp netExts_hasClock

attribute [local instance] GooseGlobalGS.gooseInvGS

section adequacy

variable [GoGlobalContext] {GF : BundledGFunctors}

/-- `framed_crash_robust.spec`
(`Net/Spec/github_com/mit_pdos/etcd_grove/examples/net/framed/TopLevelRobustness.lean`). -/
theorem framed_crash_robust : framed_crash_robust.spec := by
  intro lctx sem server_sem client_sem junk_sem σs σc σj g bound hf hig
  -- `Robust`'s premise `extsInitGlobal g` is, for `netExts = [netExt]`, no connection
  -- (`NetGlobal.init`, `GooseLang/Ext/Net/Impl.lean`)
  have Hconns : (extGlobal netExt g.globalWorld).conns = ∅ := hig.1
  revert hf hig
  refine Robustness.Robust.of_all fun hf n κs c Hsteps _ i tp σ hi => ?_
  have hfresh : ∀ σ', (∃ e, (e, σ') ∈ system σs σc σj) → NodeStart lctx σ' := fun σ' ⟨e, he⟩ =>
    ⟨(hf (e, σ') he).1, (hf (e, σ') he).2.1, (hf (e, σ') he).2.2⟩
  exact (framed_crash_safety
      σs σc σj g (hfresh σs ⟨boot_server, by simp [system]⟩)
      (hfresh σc ⟨boot_client, by simp [system]⟩) (hfresh σj ⟨boot_junk, by simp [system]⟩)
      Hconns n κs c Hsteps i tp σ hi).2

end adequacy
end github_com.mit_pdos.etcd_grove.examples.net.framed
end Perennial

end
