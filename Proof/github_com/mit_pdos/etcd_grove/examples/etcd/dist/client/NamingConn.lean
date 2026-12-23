/-
What the workload's `namingConn` holds: the addresses of every state the resolver reported, each the service's at a
revision (`epSince`), no older than the one before.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingVals

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

/-- A state the resolver reported: the revision, the updates received up to it, the addresses they leave. -/
structure NmRep where
  c : Nat
  ups : List EpUp
  addrs : List GoString

/-- The reports up to the revision `c`, in order. -/
def nmRepsOk (reps : List NmRep) (c : Nat) : Prop :=
  reps.Pairwise (fun a b => a.c ≤ b.c) ∧ ∀ r ∈ reps, r.c ≤ c ∧ epAddrs r.ups r.addrs

theorem nmRepsOk.snoc {reps : List NmRep} {c c' : Nat} (h : nmRepsOk reps c) (hc : c ≤ c') {ups : List EpUp}
    {addrs : List GoString} (ha : epAddrs ups addrs) : nmRepsOk (reps ++ [⟨c', ups, addrs⟩]) c' := by
  refine ⟨List.pairwise_append.2 ⟨h.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro a ha' b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact Nat.le_trans (h.2 a ha').1 hc
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact ⟨Nat.le_trans (h.2 r hr).1 hc, (h.2 r hr).2⟩
    · rw [List.mem_singleton] at hr; subst hr; exact ⟨Nat.le_refl _, ha⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- **The reports recorded by the `*namingConn` `l`** (`states`), the last at the revision `c` or before. -/
def nmStates (l : Loc) (γ : KVNames) (target : GoString) (reps : List NmRep) : IProp GF :=
  iprop(∃ (sl : GoSlice) (vs : List GoSlice), structFieldRef client.namingConn go!"states" l ↦ sl ∗ sl ↦* vs ∗
    ownSliceCap GoSlice sl (DFrac.own 1) ∗ □ [∗list] v;r ∈ vs;reps, v ↦*□ r.addrs ∗ epSince γ target r.c r.ups)

/-- The recorder, as the resolver's connection holds it between reports (`connOk`'s resource). -/
def nmConn (l : Loc) (γ : KVNames) (target : GoString) (c : Nat) : IProp GF :=
  iprop(∃ reps : List NmRep, nmStates l γ target reps ∗ ⌜nmRepsOk reps c⌝)

/-- Its mutex (persistent). It guards nothing here: the resolver reports from one goroutine, and the workload reads
the reports once that goroutine has ended. -/
def nmConnMu (l : Loc) : IProp GF :=
  iprop(∃ γm, sync.isMutex γm (structFieldRef client.namingConn go!"mu" l) iprop(True))

instance nmConnMu_persistent (l : Loc) : Persistent (nmConnMu (GF := GF) l) := by
  unfold nmConnMu; infer_instance

end defs

end etcd_dist_client
end EtcdGrove
end Perennial
