/-
The self-tests of the redirect guard (`etc/redirect-check.py`, which elaborates this file and nothing else does; not in the lakefile). In the
namespace `Probe`, each `caught_*` must have the finding that the script's `CAUGHT` names, each `pass_*` none, each `limit_*` none: a claim the guard
does not see, with the reason in the script's `LIMITS`. The script puts three more controls for each name of `etc/redirect-names.txt` at the end: a
table entry, an axiom, a body. Everything here is false, or useless: never import it.
-/
import Proof.net.http.Boundary

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace Perennial
namespace Probe
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open EtcdGrove.http

section code
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

class caught_entry : Prop where
  f : MethodUnfold (go.GoType.PointerType net.http.Client.ty) go!"Post" #()
/-- trusted models that send, by the method and by its body -/
def caught_model_method : val := λ: "c" "r", ("c" @!! go.GoType.PointerType net.http.Client.ty @!! go!"Do") "r"
def caught_model_body : val := LamV "c" (Lam "r" (App (App (Val net.http.Client.Do.impl) (Var "c")) (Var "r")))
end code

section claims
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **the check left out**: a client with whatever `CheckRedirect` -/
def caught_spec_def : Prop := ∀ (c r : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc),
  ⊢ {{ (clientAt c rt tmo cr : IProp GF) }} (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! go!"Do")) (Val #r)) {{ RET #(); True }}
/-- **the same with the check**: this one passes -/
def pass_spec_def : Prop := ∀ (c r : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc),
  ⊢ {{ (clientAt c rt tmo cr ∗ redirLastOk cr : IProp GF) }}
      (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! go!"Do")) (Val #r)) {{ RET #(); True }}
/-- a client with a nil `CheckRedirect`: Go's default, which follows ten -/
axiom caught_nil : ∀ (c r : Loc) (rt : GoInterface) (tmo : w64),
  {{ (clientAt c rt tmo func.nil : IProp GF) }} (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! go!"Do")) (Val #r)) {{ RET #(); True }}
/-- the check of another function -/
axiom caught_other_cr : ∀ (c r : Loc) (rt : GoInterface) (tmo : w64) (cr cr' : GoFunc),
  {{ (clientAt c rt tmo cr ∗ redirLastOk cr' : IProp GF) }}
    (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! go!"Get")) (Val #r)) {{ RET #(); True }}
/-- of two clients, one checked -/
axiom caught_two_clients : ∀ (c c' r : Loc) (rt : GoInterface) (tmo : w64) (cr cr' : GoFunc),
  {{ (clientAt c rt tmo cr ∗ redirLastOk cr ∗ clientAt c' rt tmo cr' : IProp GF) }}
    (App (Val (c' @!! go.GoType.PointerType net.http.Client.ty @!! go!"Get")) (Val #r)) {{ RET #(); True }}
/-- the client by its points-to, or not described at all -/
axiom caught_pointsto : ∀ (c r : Loc) (v : net.http.Client),
  {{ (c ↦ v : IProp GF) }} (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! go!"Head")) (Val #r)) {{ RET #(); True }}
axiom caught_no_client : ∀ (c r : Loc), ⊢ WP (App (App (Val net.http.Client.Get.impl) (Val #c)) (Val #r)) {{ v, (True : IProp GF) }}
/-- a statement, whatever its proof -/
theorem caught_theorem (c r : Loc) (h : ⊢ WP (App (App (Val net.http.Client.Do.impl) (Val #c)) (Val #r)) {{ v, (True : IProp GF) }}) : True := trivial

/-- a statement over a body, as `ClientGet_implSpecP`: with the check, and without -/
def pass_implSpec (impl : val) : Prop := ∀ (c r : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc),
  ⊢ {{ (clientAt c rt tmo cr ∗ redirLastOk cr : IProp GF) }} (App (App (Val impl) (Val #c)) (Val #r)) {{ RET #(); True }}
def pass_implSpec_bad (impl : val) : Prop := ∀ (c r : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc),
  ⊢ {{ (clientAt c rt tmo cr : IProp GF) }} (App (App (Val impl) (Val #c)) (Val #r)) {{ RET #(); True }}
axiom pass_implOk : pass_implSpec (GF := GF) (hG := hG) net.http.Client.Do.impl
axiom caught_implOk : pass_implSpec_bad (GF := GF) (hG := hG) net.http.Client.Do.impl
/-- the check stands in another specification that the statement names -/
axiom caught_beside : pass_spec_def (GF := GF) (hG := hG) → ∀ (c r : Loc), ⊢ WP (App (App (Val net.http.Client.Do.impl) (Val #c)) (Val #r)) {{ v, (True : IProp GF) }}

/-- `RoundTrip`, and a method that does not send -/
axiom pass_roundtrip : ∀ (t r : Loc),
  {{ (True : IProp GF) }} (App (Val (t @!! go.GoType.PointerType net.http.Transport.ty @!! go!"RoundTrip")) (Val #r)) {{ RET #(); True }}
axiom pass_close : ∀ c : Loc,
  {{ (True : IProp GF) }} (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! go!"CloseIdleConnections")) (Val #())) {{ RET #(); True }}
/-- `Header.Get` -/
axiom pass_other_get : ∀ (h k : Loc), {{ (True : IProp GF) }} (App (Val (h @!! net.http.Header.ty @!! go!"Get")) (Val #k)) {{ RET #(); True }}

/-- the check promised, not asked -/
axiom limit_check_in_post : ∀ (c r : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc),
  {{ (clientAt c rt tmo cr : IProp GF) }} (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! go!"Do")) (Val #r)) {{ RET #(); redirLastOk cr }}
/-- a method's name that is not a literal -/
axiom limit_every_method : ∀ (c r : Loc) (m : GoString),
  {{ (True : IProp GF) }} (App (Val (c @!! go.GoType.PointerType net.http.Client.ty @!! m)) (Val #r)) {{ RET #(); True }}
end claims

-- NAMES
end Probe
end Perennial
