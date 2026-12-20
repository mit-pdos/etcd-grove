/-
`os.RemoveAll(d/b)` of a name holding **no directory** (a file or nothing), in the tree's shared mode, at **any share**
of the call permission (#92 landing 2a-bis, 2026-12-18, `notes/specs-only/ledger.md`: `cleanupTmpDB`'s callers hold
only a share of the data directory's key). `os.RemoveAll.specSubS` (`Spec/os/RemoveAll.lean`) asks the whole
permission for its directory case; on a name holding no directory, every step of the model (`fsWithCall`'s guard, the
unlink and rmdir loops, the parent's open and `removeAllFrom`'s leaf) takes any share. Post: the share back, the whole
claim on `b` with some of the entries it held (`EntsSub`), the error `nil` or `fmtErrorOk`.

Proved in `Proof/os/RemoveAllFileS.lean` (`specSubS`'s file branch). Lean-first (no Rocq counterpart).
-/
module

public import Spec.os.RemoveAll
public import Proof.os.SharedAu

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.RemoveAll.specFileS : Prop :=
  ∀ (d b : GoString) (j : Ino) (R : Roots) (qd qc : Qp) (h : NamesH),
  NameOk b → (∀ J, h.cur !! b ≠ some (.dir J)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j (.only [b]) (DFrac.own 1) h ∗ osCallPerm (callKey R d) qc }}
    (App (Val (@! os.RemoveAll)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      (∃ h' : NamesH, osNames j (.only [b]) (DFrac.own 1) h' ∗ ⌜EntsSub h'.cur h.cur⌝) ∗
      fmtErrorOkOrNil err }}

/-- Lend the remainder of a file claim at each modifying unlink or
unlinkat. Each step leaves the history unchanged or logs one deletion.
The caller keeps its own fraction between steps, including retries. -/
abbrev os.RemoveAll.access (j : Ino) (b : GoString) (dq : DFrac) (P : NamesH → IProp GF) : Prop :=
  ∀ (h : NamesH) (i : Ino) (s : Nat), h.cur !! b = some (.file i) →
  osNames j (.only [b]) dq h ∗ P h ⊢ |={osAuMask, ∅}=>
    osNames j (.only [b]) (.own 1) h ∗
    (∀ h' : NamesH, ⌜h' = h ∨ ∃ x, h' = h.log x ⟨.remove j b (.file i), s⟩
        (restrictN (.only [b]) (GMap.delete b h.cur))⌝ -∗
      osNames j (.only [b]) (.own 1) h' ={∅, osAuMask}=∗ osNames j (.only [b]) dq h' ∗ P h')

abbrev os.RemoveAll.specFileWith : Prop :=
  ∀ (d b : GoString) (j : Ino) (R : Roots) (qd qc : Qp) (h : NamesH)
    (dq : DFrac) (P : NamesH → IProp GF),
  os.RemoveAll.access j b dq P →
  NameOk b → (∀ J, h.cur !! b ≠ some (.dir J)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j (.only [b]) dq h ∗ P h ∗ osCallPerm (callKey R d) qc }}
    (App (Val (@! os.RemoveAll)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      (∃ h' : NamesH, osNames j (.only [b]) dq h' ∗ P h' ∗ ⌜EntsSub h'.cur h.cur⌝) ∗
      fmtErrorOkOrNil err }}

end spec

end EtcdGrove
end Perennial
