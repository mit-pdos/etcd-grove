/- Lean-first (no Rocq counterpart).

# `raft/tracecheck`: the definitions its top-level statement is written in

The program the example's top-level theorem is about, and the other definitions its statement
names, moved here unchanged out of `Adequacy.lean` so that the statement
(`Spec/.../TopLevelRobustness.lean`) imports no proof (CLAUDE.md, "Import tiers").
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.TrivialExt
public import Proof.runtime.Threads
public import RaftTla.Proof.github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.PkgTable
public import RaftTla.Spec.github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.Main

@[expose] public section

noncomputable section

section

set_option linter.unusedSectionVars false

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasExt trivialExts_hasClock

/-- The functors: the universal camera (`AllG`) at slot 0, then invariants, later credits,
GooseLang's heap, prophecies and package state. Every other slot is the unit functor. -/
def tcGF : BundledGFunctors := fun i =>
  match i with
  | 0 => ⟨AllURF⟩
  | 1 => ⟨InvMapF⟩
  | 2 => ⟨constOF CoPsetDisjL⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 5 => ⟨constOF (NaHeapUR Loc val)⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id))⟩
  | 7 => ⟨GhostVarF (GMap GoString Bool)⟩
  | _ => ⟨constOF Unit⟩

end EtcdGrove
end Perennial

end

section

set_option linter.unusedSectionVars false

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasExt trivialExts_hasClock

section adequacy

variable [go_gctx : GoGlobalContext]

/-- The trace check's program: the package's initialization, then `Main()`. -/
def tracecheckProgram [GoSemanticsFunctions] : Expr :=
  github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.initialize' #() ;;
  (@! github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.Main) #()

end adequacy
end EtcdGrove
end Perennial

end

end
