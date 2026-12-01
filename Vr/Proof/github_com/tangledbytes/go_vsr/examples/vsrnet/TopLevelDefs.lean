/- Lean-first (no Rocq counterpart).

# vr: the definitions its top-level statement is written in

The definitions `Vr/Spec/.../vsrnet/TopLevelRobustness.lean` names: the deployment as the programs
receive it (a Go value: `vr_dist.Deployment`, `Deployment.lean`; `deploymentLit`), the machines'
programs (`orchProg`, `clientProg`, `serverProg`) and the machines (`vr_dist.machines`). There is no
premise on the deployment: every program checks it first (Go's `vsrnet.WellFormed`) and returns at
once if it fails.
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Vr.GeneratedProof.github_com.tangledbytes.go_vsr.examples.vsrnet
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace vr_dist

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.tangledbytes.go_vsr.examples in
/-- **The deployment as a Go value**: the composite literal
`vsrnet.Deployment{Servers: []vsrnet.ServerAddrs{{VSR: …, Conf: …}, …},
Clients: []vsrnet.ClientAddrs{{Serve: …, Conf: …, VSR: …}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let srvE (s : ServerAddrs) := KeyedElement none (ElementExpression vsrnet.ServerAddrs.ty
    (lit vsrnet.ServerAddrs.ty [fld go!"VSR" go.string (Val #s.vsr), fld go!"Conf" go.string (Val #s.conf)]))
  let cliE (c : ClientAddrs) := KeyedElement none (ElementExpression vsrnet.ClientAddrs.ty
    (lit vsrnet.ClientAddrs.ty [fld go!"Serve" go.string (Val #c.serve),
      fld go!"Conf" go.string (Val #c.conf), fld go!"VSR" go.string (Val #c.vsr)]))
  lit vsrnet.Deployment.ty
    [fld go!"Servers" (go.GoType.SliceType vsrnet.ServerAddrs.ty)
       (lit (go.GoType.SliceType vsrnet.ServerAddrs.ty) (d.servers.map srvE)),
     fld go!"Clients" (go.GoType.SliceType vsrnet.ClientAddrs.ty)
       (lit (go.GoType.SliceType vsrnet.ClientAddrs.ty) (d.clients.map cliE))]

variable [GoSemanticsFunctions]

open github_com.tangledbytes.go_vsr.examples in
/-- **The orchestrator's machine's program**: `vsrnet`'s initialization, then `vsrnet.Orch(d)`
(`WellFormed(d)`, then: the configuration chosen and sent, `remote.Check` of the clients'
operations). -/
def orchProg (d : Deployment) : Expr :=
  vsrnet.initialize' #() ;;
  App (Val (@! vsrnet.Orch)) (deploymentLit d)

open github_com.tangledbytes.go_vsr.examples in
/-- **Client `c`'s machine's program**: `vsrnet`'s initialization, then `vsrnet.Client(d, c)`
(`WellFormed(d)` and `c < len(d.Clients)`, then its go-vsr client and `remote.ServeClient` at its
serve address). -/
def clientProg (d : Deployment) (c : Nat) : Expr :=
  vsrnet.initialize' #() ;;
  App (App (Val (@! vsrnet.Client)) (deploymentLit d)) (Val #(W64 c))

open github_com.tangledbytes.go_vsr.examples in
/-- **Server `i`'s machine's program**: `vsrnet`'s initialization, then `vsrnet.Server(d, i)`
(`WellFormed(d)` and `i < len(d.Servers)`, then go-vsr replica `i`). -/
def serverProg (d : Deployment) (i : Nat) : Expr :=
  vsrnet.initialize' #() ;;
  App (App (Val (@! vsrnet.Server)) (deploymentLit d)) (Val #(W64 i))

/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`: the
orchestrator (`σ 0`), client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`), server `i`'s
machine (`σ (1 + d.clients.length + i)`, `i < d.servers.length`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (orchProg d, σ 0) ::
    ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
     (List.range d.servers.length).map (fun i => (serverProg d i, σ (1 + d.clients.length + i))))

end programs

end vr_dist

end Perennial
