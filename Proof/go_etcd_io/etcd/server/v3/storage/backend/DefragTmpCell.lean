/- The backend side of the temporary-name crash protocol. The server
supplies the invariant, which holds all free names and the other half
of the active name throughout a copy. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmp
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur
public import Spec.os.CreateTemp

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.backend
open Iris Iris.BI Fs

def tmpN : Namespace := nroot .@ "defrag_tmp"

section row
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

def tmpNamesSafeB (J : Ino) (N : NameSet) (h : NamesH) (n : Nat) : Prop :=
  ∀ b, N.Mem b → CrashLeaves h J b (fun v =>
    (b ≠ go!".touch" → ∀ i : Ino, v ≠ some (.dir i)) ∧ (v ≠ none → b.length ≤ 255)) n

def tmpPartB (J : Ino) (N : NameSet) (q : Qp) (h : NamesH) : IProp GF :=
  iprop(osNames J N (.own q) h ∗ ∃ n : Nat, osCommitLb n ∗ ⌜tmpNamesSafeB J N h n⌝)

def tmpContentsB (J : Ino) : Option (GoString × NamesH) → IProp GF
  | none => iprop(∃ h : NamesH, tmpPartB J (.only defragTmpList) 1 h)
  | some (b, h) => iprop(⌜b ∈ defragTmpList⌝ ∗ tmpPartB J (.only [b]) (1 : Qp).half h ∗
      ∃ k : NamesH, tmpPartB J ((NameSet.only defragTmpList).diff [b]) 1 k)

def tmpRowB (J : Ino) (γ : GName) : IProp GF :=
  iprop(∃ st : Option (GoString × NamesH), ghostVar γ (1 : Qp).half st ∗ tmpContentsB J st)

instance tmpRowB_timeless (J : Ino) (γ : GName) :
    Timeless (tmpRowB (GF := GF) J γ) := by
  haveI : ∀ st, Timeless (tmpContentsB (GF := GF) J st) := by
    rintro (_ | ⟨b, h⟩) <;> simp only [tmpContentsB, tmpPartB] <;> infer_instance
  unfold tmpRowB; infer_instance

end row

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- The crash caller holds the directory access and the idle ticket.
The proof opens the temporary row for one name at a time. -/
def dfgDirC (path : GoString) (j : Ino) : IProp GF :=
  onFs iprop(∃ (R : Roots) (d bn : GoString) (qd qr : Qp) (γ : GName),
    ⌜path = child d bn ∧ NameOk bn⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qr ∗
    inv tmpN (tmpRowB j γ) ∗ ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)))

/-- In crash mode the history is existential inside the temporary row.
Plain mode retains the full claim at the supplied history. -/
def dfgDirM (crash : Bool) (path : GoString) (j : Ino) (h : NamesH) : IProp GF :=
  if crash then dfgDirC path j else dfgDir path j h


section tickets
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- Plain mode owns the whole temporary namespace. In crash mode the
idle ticket selects the invariant which owns that namespace. -/
def tmpIdle (m : Option GName) (j : Ino) (h : NamesH) : IProp GF :=
  match m with
  | none => tmpNames j [] 1 h
  | some γ => iprop(inv tmpN (tmpRowB j γ) ∗ ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)))

def tmpQ : Option GName → Qp
  | none => 1
  | some _ => (1 : Qp).half

/-- The caller also holds the selected name at fraction tmpQ m. -/
def tmpRest (m : Option GName) (j : Ino) (b : GoString) (hb h2 : NamesH) : IProp GF :=
  match m with
  | none => tmpNames j [b] 1 h2
  | some γ => iprop(inv tmpN (tmpRowB j γ) ∗ ghostVar γ (1 : Qp).half (some (b, hb)))

def tmpPicked (m : Option GName) (j : Ino) (h : NamesH) (b : GoString) (i : Ino) : IProp GF :=
  iprop(∃ hb h2 : NamesH, ⌜hb.cur !! b = some (.file i)⌝ ∗
    osNames j (.only [b]) (.own (tmpQ m)) hb ∗ tmpRest m j b hb h2 ∗
    ⌜m = none → ∀ n, os.namesNoDir j ((NameSet.only defragTmpList).diff []) h n →
      os.namesNoDir j (.only [b]) hb n ∧ os.namesNoDir j ((NameSet.only defragTmpList).diff [b]) h2 n⌝)

end tickets

end Perennial.EtcdGrove.backend

end
