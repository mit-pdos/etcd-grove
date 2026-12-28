/-
`os.Mkdir(name, perm)` (this repository's `os`, part `LinuxFs`) in the tree's shared mode
(`GooseLang/Ext/Fs/TreeShared.lean`; `notes/wal-fsext-i2-design.md`, review finding M1): logically
atomic. The model (`TrustedCode/os.lean`) is `mkdir(2)` (the extension's `Mkdir`), each attempt
after its own `CallBegin`, retried on `EINTR`. A directory operation needs the whole call
permission (no other call in flight; `DirOpExcl`). The caller holds a fraction of the claim on
the name (`.only [b]`), the atomic update the rest: it commits at the step that logs the `mkdir`,
or at the step that ends the call with an error and no effect; an `EINTR` with no effect aborts it.
After the `mkdir` took effect and returned `EINTR`, the retry finds the name taken (the caller's
fraction keeps it so) and fails: the error is non-nil, the outcome the logged one.

* `os.Mkdir.specS`: `d/b` is free. Outcome `some (x, s, J)`: the `mkdir` of the new directory `J`
  logged at `x` by a call begun at `s`; the update's commit also gets the new directory's claim on all
  its names (whole, empty, `hJ.next = x + 1`, absent after a crash keeping the `mkdir`: `mkNew`), so a lender of the claim takes its share at the
  step. `none`: no effect, and the error non-nil. The claim is on any names `N` holding `b`, its names
  after at `N` (`mkOutN`; hNS H7, N2-os item 2).

Proved in `Proof/os/Mkdir.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.errors.ErrPred
public import Proof.os.PkgInit
public import Proof.os.SharedAu
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

/-- The entry of a `mkdir` of the directory `J` at `b` in `j`, by a call begun at `s`. -/
def mkEnt (j : Ino) (b : GoString) (J : Ino) (s : Nat) : LogEntry := ⟨.mkdir j b J, s⟩

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- The claim on `b` after a `mkdir`'s outcome, with fraction `dq`. -/
def mkOut (j : Ino) (b : GoString) (h : NamesH) (dq : DFrac) : Option (Nat × Nat × Ino) → IProp GF
  | none => osNames j (.only [b]) dq h
  | some (x, s, J) => iprop(osLogged x (mkEnt j b J s) ∗
      osNames j (.only [b]) dq (h.log x (mkEnt j b J s) (<[b := .dir J]> h.cur)))

/-- (hNS H7, N2) The claim `(j, N)` (`N` holding `b`) after a `mkdir`'s outcome, with fraction `dq`: `mkOut` at
the names `N`. -/
def mkOutN (j : Ino) (N : NameSet) (b : GoString) (h : NamesH) (dq : DFrac) :
    Option (Nat × Nat × Ino) → IProp GF
  | none => osNames j N dq h
  | some (x, s, J) => iprop(osLogged x (mkEnt j b J s) ∗
      osNames j N dq (h.log x (mkEnt j b J s) (restrictN N (<[b := .dir J]> h.cur))))

/-- The new directory's claim after a `mkdir`'s outcome: whole, empty, nothing logged on it after the `mkdir`,
and every name absent after a crash keeping the `mkdir` (`osNames_newDir_fresh`; snap-lend hTM, ledger 2026-12-09). -/
def mkNew : Option (Nat × Nat × Ino) → IProp GF
  | none => iprop(emp)
  | some (x, _, J) => iprop(∃ hJ, osNames J (.except []) (DFrac.own 1) hJ ∗
      ⌜hJ.cur = ∅ ∧ hJ.next = x + 1 ∧ ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none⌝)

/-- See the file header. -/
abbrev os.Mkdir.specS : Prop :=
  ∀ (d b : GoString) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (q r : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = none → q + r = 1 → perm &&& W32 0o700 = W32 0o700 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      osNames j N (DFrac.own q) h ∗
      osAU (osNames j N (DFrac.own r) h) (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o)) Q }}
    (App (App (Val (@! os.Mkdir)) (Val #(child d b))) (Val #perm))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      ∃ o, ⌜err = interface.nil → o.isSome⌝ ∗ Q o ∗ mkOutN j N b h (DFrac.own q) o }}

/-- `specS` with `osAUnc` (`Proof/os/SharedAu.lean`): its opening gets the generation's
`notCrashed`, so a client can open an invariant with a crash branch (the WAL's `walInv`) at it; it
gives `specS` (`osAU_osAUnc`). -/
abbrev os.Mkdir.specSnc : Prop :=
  ∀ (d b : GoString) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (q r : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = none → q + r = 1 → perm &&& W32 0o700 = W32 0o700 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o)) Q }}
    (App (App (Val (@! os.Mkdir)) (Val #(child d b))) (Val #perm))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      ∃ o, ⌜err = interface.nil → o.isSome⌝ ∗ Q o ∗ mkOutN j N b h (DFrac.own q) o }}

/-- `specSnc` with any predicate `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `specSnc`, at
`errReadable` its error is one a program can read (`Spec/errors/ErrReadable.lean`; p2-su-err). -/
abbrev os.Mkdir.specSncErr (E : GoInterface → IProp GF) : Prop :=
  ∀ (d b : GoString) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (q r : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = none → q + r = 1 → perm &&& W32 0o700 = W32 0o700 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o)) Q }}
    (App (App (Val (@! os.Mkdir)) (Val #(child d b))) (Val #perm))
  {{ (err : GoInterface), RET #err; errOrNil E err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      ∃ o, ⌜err = interface.nil → o.isSome⌝ ∗ Q o ∗ mkOutN j N b h (DFrac.own q) o }}

end spec

end EtcdGrove
end Perennial
