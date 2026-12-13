/- Lean-first (no Rocq counterpart).

The definitions `chord_robust.spec` (`Chord/Spec/github_com/armon/go_chord/examples/chordnet/
TopLevelRobustness.lean`, the file to audit) is stated in, in reading order: the deployment
(`chord_dist.Deployment`, Go's `chordnet.Deployment`), the deployment as a Go value (`deploymentLit`)
and the machines with their programs (`machines`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Chord.GeneratedProof.github_com.armon.go_chord.examples.chordnet
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace chord_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `chordnet.Deployment`: `nodes[i]` is node `i`'s address, where its TCP transport listens and
the host name its vnodes carry. Which deployments the programs run is Go's `chordnet.WellFormed`: 1 to
1000 nodes, every address valid (`Net.addrOk`) and distinct from the others; on any other deployment
every machine's program returns at once. -/
structure Deployment where
  nodes : List GoString

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.armon.go_chord.examples in
/-- **The deployment as a Go value**: the composite literal
`chordnet.Deployment{Nodes: []string{…}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let strE (a : GoString) := KeyedElement none (ElementExpression go.string (Val #a))
  lit chordnet.Deployment.ty
    [fld go!"Nodes" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.nodes.map strE))]

variable [GoSemanticsFunctions]

open github_com.armon.go_chord.examples in
/-- **Every machine of the deployment**, one per node, from the local states `σ i`: node `i`'s machine
(`σ i`, `i < d.nodes.length`) runs `chordnet`'s initialization, then `chordnet.Node(d, i)` on the
deployment as a Go value (`WellFormed(d)` and `i < len(d.Nodes)`, then its transport, its ring and
its rounds forever). The statement lets every one of them crash and restart, rerunning this program
from a fresh process. -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (List.range d.nodes.length).map (fun (i : Nat) =>
    (chordnet.initialize' #() ;; (@! chordnet.Node) (deploymentLit d) #(W64 i), σ i))

end programs

end chord_dist
end Perennial
