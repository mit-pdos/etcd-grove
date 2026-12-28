/-
**The rename whose source name goes to the caller at the commit** (2026-12-28; `RenStep.lean`'s `renStep` keeps the
emptied name in code). `renStepG src dst γ c1 s1 s2 J F Qr`: code lends the caller's update all it has of the source's
claim (`c1`; with the caller's share `s1` the whole claim, `fracRest`) and, if the rename took effect, does not get it
back. So the caller can put the whole claim where another call may use the name before this one returns: the snapshot
directory's invariant, in which a later save links a new file at the moved file's name.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode
open Fs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Code's fraction and the caller's share are the whole claim. -/
theorem fracRest_plus {c : Qp} {s : Option Qp} (h : fracRest c s) : fracPlus c s = 1 := by
  cases s with
  | none => exact h
  | some s => exact h

/-- See the file header. As `renStep`, but the source's claim is lent whole and, after the rename, the caller's. -/
def renStepG (src dst : GoString) (γ : VDB) (c1 : Qp) (s1 s2 : Option Qp) (j' : Ino) (F Qr : Ino → IProp GF)
    (M : CoPset := osAuMask) : IProp GF :=
  iprop(⌜theFs GF = none⌝ ∨ onFs iprop(∀ (R : Roots) (d bs bt : GoString) (is i0 : Ino) (h h' : NamesH) (l2 : Qp),
    ⌜src = child d bs ∧ dst = child d bt ∧ NameOk bs ∧ NameOk bt ∧ h.cur !! bs = some (.file is) ∧
      h'.cur !! bt = some (.file i0)⌝ -∗
    osNames j' (.only [bs]) (DFrac.own c1) h -∗ osNames j' (.only [bt]) (DFrac.own l2) h' -∗
    F is -∗ osAUnc iprop(osNames j' (.only [bs]) (DFrac.own (fracPlus c1 s1)) h ∗
        osNames j' (.only [bt]) (DFrac.own (fracPlus l2 s2)) h')
      (renFileOut j' j' is (.only [bs]) (.only [bt]) bs bt h h' (DFrac.own (fracPlus c1 s1))
        (DFrac.own (fracPlus l2 s2)))
      (fun o => iprop(⌜o.isSome⌝ -∗
        claimOut j' (.only [bt]) (DFrac.own l2) h' (renFileEnt j' bs j' bt is h') (<[bt := .file is]> h'.cur) o ∗
        Qr is)) M))

end defs

end backend
end EtcdGrove
end Perennial
