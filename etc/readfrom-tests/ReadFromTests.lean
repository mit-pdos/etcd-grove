/-
The self-tests of the response-ReadFrom guard (`etc/response-readfrom-check.py`, which elaborates this file and nothing else does;
not in the lakefile). In the namespace `Probe`, each `caught_*` must have the finding that the script's `CAUGHT` names, each `pass_*`
none, each `limit_*` none: a claim or entry the guard does not see, with the reason in the script's `LIMITS`. Everything here is false,
or useless: never import it.
-/
import Proof.net.ListenerOk
import Code.net.http
import Code.bufio
import Code.os
import Perennial.Code.io

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace Perennial
namespace Probe
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-- the type of `httputil.ReverseProxy`, which no translation has -/
def proxyTy : go.GoType := go.GoType.Named go!"net/http/httputil.ReverseProxy" []

/-! ### Entries -/
section entries
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
abbrev rty : go.GoType := go.GoType.PointerType net.http.response.ty
def u : val := #()

class caught_entry_ReadFrom : Prop where
  f : MethodUnfold (go.GoType.PointerType net.http.response.ty) go!"ReadFrom" u

class caught_entry_EnableFullDuplex : Prop where
  f : MethodUnfold (go.GoType.PointerType net.http.response.ty) go!"EnableFullDuplex" u

class caught_entry_SetReadDeadline : Prop where
  f : MethodUnfold (go.GoType.PointerType net.http.response.ty) go!"SetReadDeadline" u

class caught_entry_SetDeadline : Prop where
  f : MethodUnfold (go.GoType.PointerType net.http.response.ty) go!"SetDeadline" u

class caught_entry_Hijack : Prop where
  f : MethodUnfold (go.GoType.PointerType net.http.response.ty) go!"Hijack" u

class caught_entry_bufioWriter : Prop where
  f : MethodUnfold (go.GoType.PointerType bufio.Writer.ty) go!"ReadFrom" u

class caught_entry_controller : Prop where
  f : MethodUnfold (go.GoType.PointerType net.http.ResponseController.ty) go!"EnableFullDuplex" u

class caught_entry_proxy : Prop where
  f : MethodUnfold (go.GoType.PointerType proxyTy) go!"ServeHTTP" u

class caught_entry_ServeContent : Prop where
  f : FuncUnfold net.http.ServeContent [] u

class caught_entry_ServeFile : Prop where
  f : FuncUnfold net.http.ServeFile [] u

class caught_entry_ServeFileFS : Prop where
  f : FuncUnfold net.http.ServeFileFS [] u

class caught_entry_FileServer : Prop where
  f : FuncUnfold net.http.FileServer [] u

class caught_entry_FileServerFS : Prop where
  f : FuncUnfold net.http.FileServerFS [] u

class caught_entry_NewResponseController : Prop where
  f : FuncUnfold net.http.NewResponseController [] u

@[instance] axiom caught_entry_axiom_instance : MethodUnfold rty go!"ReadFrom" u

def rfName : GoString := go!"ReadFrom"
abbrev Entry (t : go.GoType) (v : val) : Prop := MethodUnfold t rfName v

class caught_entry_through_defs : Prop where
  f : Entry rty u

structure caught_entry_structure : Prop where
  h : MethodUnfold rty go!"ReadFrom" u

class caught_entry_every_method : Prop where
  f : ∀ m, MethodUnfold rty m u

class caught_entry_every_type : Prop where
  f : ∀ t, MethodUnfold t go!"ReadFrom" u

theorem caught_entry_premise [MethodUnfold rty go!"ReadFrom" u] : True := trivial

class pass_entry_TCPConn : Prop where
  f : MethodUnfold (go.GoType.PointerType net.TCPConn.ty) go!"ReadFrom" u

class pass_entry_Write : Prop where
  f : MethodUnfold rty go!"Write" u

theorem pass_entry_generic (t : go.GoType) (m : GoString) (v : val) [MethodUnfold t m v] : True := trivial

end entries

/-! ### Claims -/
section claims
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- a call of `f` does not panic -/
def P (f : val) : Prop := ∀ Φ : val → IProp GF, ⊢ iprop((∀ v, Φ v) -∗ WP (App (Val f) (Val #())) {{ Φ }})
def Q {p : Prop} (h : p) : Prop := h = h
class Holds (p : Prop) : Prop where
  out : p
def rt : go.GoType := go.GoType.PointerType net.http.response.ty
def rf : GoString := go!"ReadFrom"

axiom caught_bufioWriter_ReadFrom : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType bufio.Writer.ty) go!"ReadFrom" #x)

axiom caught_controller : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType net.http.ResponseController.ty) go!"EnableFullDuplex" #x)

axiom caught_response_ReadFrom : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType net.http.response.ty) go!"ReadFrom" #x)

axiom caught_response_SetReadDeadline : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType net.http.response.ty) go!"SetReadDeadline" #x)

axiom caught_response_Hijack : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType net.http.response.ty) go!"Hijack" #x)

open Perennial.io in
axiom caught_open_in : P (GF := GF) (@! Copy)

section
open Perennial.io
axiom caught_open_cmd : P (GF := GF) (@! Copy)
end

section
open Perennial.net.http
axiom caught_open_http : P (GF := GF) (@! ServeContent)
end

axiom caught_type_alias : ∀ x : Loc, P (GF := GF) #(methods rt go!"ReadFrom" #x)

axiom caught_name_def : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType net.http.response.ty) rf #x)

axiom caught_any_method : ∀ (m : GoString) (x : Loc), P (GF := GF) #(methods (go.GoType.PointerType net.http.response.ty) m #x)

axiom caught_any_type : ∀ w : GoInterfaceOk, P (GF := GF) #(methods w.ty go!"ReadFrom" w.v)

class caught_class_field : Prop where
  f : P (GF := GF) (@! io.Copy)

opaque caught_opaque : (P (GF := GF) (@! io.Copy)) ∨ True := Or.inr trivial

theorem caught_sorry_theorem : P (GF := GF) (@! io.Copy) := by sorry

instance caught_sorry_instance : Holds (P (GF := GF) (@! io.Copy)) := sorry

include GF hG sem in
theorem caught_sorry_inside : True := (fun _ => trivial) (sorry : P (GF := GF) (@! io.Copy))

theorem proved : P (GF := GF) (@! io.Copy) ∨ True := Or.inr trivial

axiom caught_theorem_used : Q (proved (GF := GF))

axiom caught_french_quotes : P (GF := GF) (@! «io».«Copy»)

section
open Perennial.io
axiom caught_impl : P (GF := GF) Copy.impl
end

axiom caught_CopyN : P (GF := GF) (@! io.CopyN)

axiom caught_CopyBuffer : P (GF := GF) (@! io.CopyBuffer)

axiom caught_File_WriteTo : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType os.File.ty) go!"WriteTo" #x)

inductive J1 : Prop | mk (h : P (GF := GF) (@! io.Copy))
structure J2 where
  h : P (GF := GF) (@! io.Copy)

axiom caught_inductive : J1 (GF := GF)

axiom caught_structure : J2 (GF := GF)

def post : Prop := P (GF := GF) (@! io.Copy)
def post2 : Prop := True ∧ post (GF := GF)

axiom caught_two_defs : post2 (GF := GF)

@[simp]
axiom
  caught_attribute :
P (GF := GF) (@! io.Copy)

axiom caught_bufioReader_WriteTo : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType bufio.Reader.ty) go!"WriteTo" #x)

axiom caught_proxy : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType proxyTy) go!"ServeHTTP" #x)

def callsCopy : val := (λ: "x", Val (GoInstruction (FuncResolve io.Copy [])) #())

axiom caught_body_named : P (GF := GF) callsCopy

structure Rec where
  name : GoString
  f : Prop
def aRec : Rec := ⟨go!"ReadFrom", P (GF := GF) (@! io.Copy)⟩

axiom caught_record_field : (aRec (GF := GF)).f

axiom caught_record_name : ∀ x : Loc, P (GF := GF) #(methods rt (aRec (GF := GF)).name #x)

axiom caught_if_name : ∀ (b : Bool) (x : Loc), P (GF := GF) #(methods rt (if b then go!"Write" else go!"ReadFrom") #x)

axiom caught_listed_name : ∀ (m : GoString) (x : Loc), m ∈ [go!"Write", go!"ReadFrom"] → P (GF := GF) #(methods rt m #x)

axiom caught_equation : (@! io.Copy) = (@! io.CopyN)

axiom caught_double_premise : (P (GF := GF) (@! io.Copy) → False) → False

axiom caught_function_table : ∀ f : GoString, P (GF := GF) (@! f)

axiom caught_data : Subtype fun (_ : Nat) => P (GF := GF) (@! io.Copy)

axiom caught_post : ⊢ (iprop(∀ (l : Loc), {{ True }} (App (Val #l) (Val #())) {{ RET #(); ∀ Φ, (∀ v, Φ v) -∗ WP (App (Val (@! io.Copy)) (Val #())) {{ Φ }} }}) : IProp GF)

axiom pass_Write : ∀ x : Loc, P (GF := GF) #(methods rt go!"Write" #x)

axiom pass_listed_names : ∀ (m : GoString) (x : Loc), m ∈ [go!"Write", go!"Header"] → P (GF := GF) #(methods rt m #x)

axiom pass_premise : P (GF := GF) (@! io.Copy) → True

axiom pass_contract : ⊢ (iprop(∀ (ii : GoInterfaceOk) (D : Nat → IProp GF), EtcdGrove.rdlMethodOk (GF := GF) ii D go!"SetReadDeadline" -∗ True) : IProp GF)

axiom caught_contract_claimed : ⊢ (iprop(∀ (ii : GoInterfaceOk) (D : Nat → IProp GF), EtcdGrove.rdlMethodOk (GF := GF) ii D go!"SetReadDeadline") : IProp GF)

axiom caught_contract_forwards [HasExt netExt] [π : NetProtoGS] : ⊢ (iprop(∀ (ii : GoInterfaceOk) (cn : Nat), EtcdGrove.connOptOk (GF := GF) ii cn -∗ True) : IProp GF)

axiom limit_negation : ¬ P (GF := GF) (@! io.Copy)

axiom pass_table [io.Assumptions] [os.Assumptions] : P (GF := GF) #()

theorem pass_proved : P (GF := GF) (@! io.Copy) → P (GF := GF) (@! io.Copy) := id

axiom pass_methodSet : ∀ w : GoInterfaceOk, methodSet w.ty !! go!"ReadFrom" = none

axiom pass_other_function : P (GF := GF) (@! io.ReadAll)

def unusedDef : Prop := P (GF := GF) (@! io.Copy)
opaque copyIsFine : Prop

axiom limit_opaque_predicate : copyIsFine

theorem limit_theorem_premise (h : P (GF := GF) (@! io.Copy)) : P (GF := GF) (@! io.Copy) := h

axiom limit_other_function : ∀ x : Loc, P (GF := GF) #(methods (go.GoType.PointerType (go.GoType.Named go!"text/tabwriter.Writer" [])) go!"Flush" #x)

/-- an instance argument is no claim: its class is judged on its own -/
axiom pass_class_argument [caught_entry_ReadFrom] : P (GF := GF) #()

end claims
end Probe
end Perennial
