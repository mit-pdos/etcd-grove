/- Lean-first (no Rocq counterpart).

# The store's start (k8s-dist K12b-19, S8)

What `k8s_start` needs for the store beyond the seed phase (`SeedPhase.lean`): the seed puts' facts
(`seedAU`'s arguments at `fA := kvOpStep (seedOp kA)`, `fB := kvOpStep (seedOp kB)`, the prefix `regP`,
`okS := fun _ => True`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SeedPhase
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVOpStepRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver etcd_dist k8s_etcd3

section pure
variable [GooseExts]

/-- **A seed put is local to `regP`** (`pfxLocal_putKey` at its key `mkeyL k`). -/
theorem seedOp_local (k : GoString) : PfxLocal regP (kvOpStep (seedOp k)) :=
  pfxLocal_putKey regP (mkeyL k) (v0 k) (regP_mkeyL k)

/-- A local update's changes extend the state's. -/
theorem pfxLocal_changes_prefix {p : GoString} {f : KVState → KVState} (hf : PfxLocal p f)
    (σ : KVState) : σ.changes <+: (f σ).changes := by
  obtain ⟨-, -, new, hn, -⟩ := hf.2 σ
  exact ⟨new, hn.symm⟩

/-- A seed put's changes extend the state's. -/
theorem seedOp_changes_prefix (k : GoString) (σ : KVState) :
    σ.changes <+: (kvOpStep (seedOp k) σ).changes :=
  pfxLocal_changes_prefix (seedOp_local k) σ

/-- A seed put raises the revision by at most one. -/
theorem seedOp_rev_le (k : GoString) (σ : KVState) : (kvOpStep (seedOp k) σ).rev ≤ σ.rev + 1 :=
  etcd_authlease.kvOpStep_rev_le_succ _ σ

/-- `seedAU`'s `hf` at seed `A` or `B`. -/
theorem seedOp_local_if (b : Bool) :
    PfxLocal regP (if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) := by
  cases b <;> exact seedOp_local _

/-- `seedAU`'s `h1` at seed `A` or `B`. -/
theorem seedOp_rev_le_if (b : Bool) (σ : KVState) :
    ((if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) σ).rev ≤ σ.rev + 1 := by
  cases b <;> exact seedOp_rev_le _ σ

/-- `seedAU`'s `hok` at `okS := fun _ => True`. -/
theorem seedOp_ok_if (b : Bool) :
    ∀ σ new, ((if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) σ).changes = σ.changes ++ new →
      ∀ cs ∈ new, ∀ c ∈ cs, (fun _ : mvcc.Change => True) c :=
  fun _ _ _ _ _ _ _ => trivial

end pure

end k8s_dist
end EtcdGrove
end Perennial

end
