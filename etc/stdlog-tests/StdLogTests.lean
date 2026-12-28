/-
The self-tests of the standard-logger guard (`etc/stdlog-check.py`, which elaborates this file and nothing else does; not in the
lakefile). In the namespace `Probe`, each `caught_*` must have the finding that the script's `CAUGHT` names, each `pass_*` none, each
`limit_*` none: a claim the guard does not see, with the reason in the script's `LIMITS`. The script puts three more controls for each
name of `etc/stdlog-routes/routes.txt` at the end: a table entry, an axiom, a body. Everything here is false, or useless: never import it.
-/
import Perennial.Proof.log
import Code.os
import Code.go_etcd_io.raft.v3
import Craq.Proof.github_com.despreston.go_craq.Craq.LogHyp
import TrustedCode.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp
import TrustedCode.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace Perennial
namespace Probe
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section code
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- a trusted model that allocates the variable -/
def caught_model_alloc : val := λ: <>, go.GlobalAlloc go!"log.std" (go.GoType.PointerType log.Logger.ty) #()
/-- a trusted model that reads it -/
def caught_model_load : val := λ: <>, ![go.GoType.PointerType log.Logger.ty] (GlobalVarAddr log.std #())
/-- a trusted model that calls `log.SetOutput`: a wrapper -/
def caught_model_call : val := λ: "w", (@! log.SetOutput) "w"
class caught_entry_method : Prop where
  f : MethodUnfold (go.GoType.PointerType log.Logger.ty) go!"SetOutput" #()
end code

section claims
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- the variable's points-to -/
axiom caught_std_pointsto : ⊢ ∃ l : Loc, (globalAddr log.std ↦ l : IProp GF)
/-- by the string -/
axiom caught_std_literal : ⊢ ∃ l : Loc, (globalAddr go!"log.std" ↦ l : IProp GF)
/-- read-only is enough to reach the logger -/
def caught_std_fact : IProp GF := iprop(∃ l : Loc, typedPointsto (globalAddr log.std) l DFrac.discard)
abbrev caught_std_alias : GoString := log.std
/-- a statement, whatever its proof -/
theorem caught_std_theorem (l : Loc) : (globalAddr log.std ↦ l : IProp GF) ⊢ globalAddr log.std ↦ l := .rfl

/-- the logger's memory, for an address that is not said to be new -/
axiom caught_ownLogger [log.Assumptions] : ∀ l : Loc, ⊢ (log.ownLogger l : IProp GF)
axiom caught_ownLoggerDiscard [log.Assumptions] : ∀ l : Loc, ⊢ (log.ownLoggerDiscard l false : IProp GF)
axiom caught_logger_cell : ∀ l : Loc, ⊢ ∃ v : log.Logger, (l ↦ v : IProp GF)
axiom caught_out : ∀ (l : Loc) (w : GoInterface), ⊢ (structFieldRef log.Logger go!"out" l ↦ w : IProp GF)
axiom caught_outMu : ∀ (l : Loc) (R : IProp GF), ⊢ ∃ γ, sync.isMutex (GF := GF) γ (structFieldRef log.Logger go!"outMu" l) R

/-- `(*Logger).SetOutput` without the logger's memory: `log.Default().SetOutput(w)` -/
axiom caught_SetOutput_spec : ∀ (l : Loc) (w : GoInterface),
  {{ (True : IProp GF) }} (App (Val (l @!! go.GoType.PointerType log.Logger.ty @!! go!"SetOutput")) (Val #w)) {{ RET #(); True }}
axiom caught_SetOutput_body [log.Assumptions] (l : Loc) (w : GoInterface) :
  ⊢ WP (App (App (Val log.Logger.SetOutput.impl) (Val #l)) (Val #w)) {{ v, (True : IProp GF) }}
axiom caught_Default_opaque :
  {{ (True : IProp GF) }} (App (Val log.Default.impl) (Val #())) {{ (l : Loc), RET #l; ∃ x : Loc, l ↦ x }}

/-- the `os.File` that the standard logger writes to: `*os.Stderr = os.File{}` -/
axiom caught_stderr_file : ⊢ ∃ (f : Loc) (v : os.File), (globalAddr os.Stderr ↦ f ∗ f ↦ v : IProp GF)

/-- a law of the opaque that names the standard logger in go-craq's proof -/
axiom caught_StdLogger : ∀ l : Loc, github_com.despreston.go_craq.StdLogger l → ⊢ (∃ x : Loc, l ↦ x : IProp GF)
/-- a theorem about it says only what the axioms do -/
theorem pass_StdLogger_theorem (l : Loc) (h : github_com.despreston.go_craq.StdLogger l) : github_com.despreston.go_craq.StdLogger l := h

/-- a claim about the opaque handler of `/debug/vars`, by its body (by its name: ROUTES) -/
axiom caught_serveVars_body : ∀ (w : GoInterface) (r : Loc),
  {{ (True : IProp GF) }} (App (App (Val go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVars.body) (Val #w)) (Val #r)) {{ RET #(); True }}

/-- a claim about a method of otelgrpc's server handler, by its body (`NewServerHandler`: by its name, ROUTES) -/
axiom caught_TagRPC : ∀ (h : Loc),
  {{ (True : IProp GF) }} (App (Val go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.TagRPC.impl) (Val #h)) {{ (v : val), RET v; True }}
axiom caught_HandleRPC : ∀ (h : Loc),
  {{ (True : IProp GF) }} (App (Val go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.HandleRPC.impl) (Val #h)) {{ (v : val), RET v; True }}

/-- another type's `SetOutput` -/
axiom pass_raft_logger : ∀ (l : Loc) (w : GoInterface),
  {{ (True : IProp GF) }} (App (Val (l @!! go.GoType.PointerType go_etcd_io.raft.v3.DefaultLogger.ty @!! go!"SetOutput")) (Val #w)) {{ RET #(); True }}
/-- the standard logger, written to -/
axiom pass_Printf : ∀ (m : GoString) (s : GoSlice),
  {{ (True : IProp GF) }} (App (App (Val (@! log.Printf)) (Val #m)) (Val #s)) {{ RET #(); True }}
axiom pass_Logger_Printf : ∀ (l : Loc) (m : GoString) (s : GoSlice),
  {{ (True : IProp GF) }} (App (App (Val (l @!! go.GoType.PointerType log.Logger.ty @!! go!"Printf")) (Val #m)) (Val #s)) {{ RET #(); True }}
/-- any field of a logger -/
theorem caught_flag (l : Loc) (w : w64) : (structFieldRef log.Logger go!"flag" l ↦ w : IProp GF) ⊢ structFieldRef log.Logger go!"flag" l ↦ w := .rfl

axiom limit_every_variable : ∀ v : GoString, ⊢ ∃ l : Loc, (globalAddr v ↦ l : IProp GF)
axiom limit_joined_name : ⊢ ∃ l : Loc, (globalAddr (go!"log." ++ go!"std") ↦ l : IProp GF)
opaque limit_opaque : Loc → Prop
axiom limit_unsaid : ∀ w : GoInterface,
  {{ (True : IProp GF) }} (App (Val (@! go!"example.com/setup.Logging")) (Val #w)) {{ RET #(); True }}
end claims

-- ROUTES
end Probe
end Perennial
