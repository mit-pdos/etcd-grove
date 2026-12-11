/- Lean-first (no Rocq counterpart).

`os.Mkdir(d/b, perm)` with its error witnessed (2026-12-11, for `fileutil.CreateDirAll.specNE`):
`Spec/os/Mkdir.lean`'s `specSnc`, and the error `nil` where the file system does not fail on `d/b`
(`FsNoErrAt`: the `mkdir` of the absent name answers 0, `mkdir_noErrAt`). Proved in `Proof/os/MkdirW.lean`.
-/
module

public import Spec.os.Mkdir
public import GooseLang.Ext.Fs.NoErrRemoveSteps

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
abbrev os.Mkdir.specSncW : Prop :=
  ∀ (d b : GoString) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (q r : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = none → q + r = 1 → perm &&& W32 0o700 = W32 0o700 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) 1 ∗ osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o)) Q }}
    (App (App (Val (@! os.Mkdir)) (Val #(child d b))) (Val #perm))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      ⌜FsNoErrAt (child d b) → err = interface.nil⌝ ∗
      ∃ o, ⌜err = interface.nil → o.isSome⌝ ∗ Q o ∗ mkOutN j N b h (DFrac.own q) o }}

end spec

end EtcdGrove
end Perennial
