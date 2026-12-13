/- Lean-first (no Rocq counterpart).

`os.MkdirAll(d/b, perm)` with no error (2026-12-11, for `fileutil.CreateDirAll.specNE`): `Spec/os/MkdirAll.lean`'s
`specS` where the file system does not fail (`FsNoErr`) and `d/b` fits: `nil`, the `mkdir` of `b` logged
(the outcome `some`). The model's `Stat(d/b)` fails (absent), its `MkdirAll(d)` of the existing directory
returns `nil` (its `Stat` succeeds with `ModeDir`), and the `Mkdir` answers 0 (`os.Mkdir.specSncW`).
Proved in `Proof/os/MkdirAllNE.lean`.
-/
module

public import Spec.os.MkdirAll
public import GooseLang.Ext.Fs.FsNoErr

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
abbrev os.MkdirAll.specSNE : Prop :=
  ∀ (d b : GoString) (perm : w32) (R : Roots) (j : Ino) (qd : Qp) (h : NamesH) (q r : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  NameOk b → h.cur !! b = none → q + r = 1 → perm &&& W32 0o700 = W32 0o700 →
  FsNoErr → PathFits (child d b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osCallPerm (callKey R d) 1 ∗ osNames j (.only [b]) (DFrac.own q) h ∗
      osAUnc (osNames j (.only [b]) (DFrac.own r) h)
        (fun o => iprop(mkOutN j (.only [b]) b h (DFrac.own r) o ∗ mkNew o)) Q }}
    (App (App (Val (@! os.MkdirAll)) (Val #(child d b))) (Val #perm))
  {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
      ∃ o, ⌜o.isSome⌝ ∗ Q o ∗ mkOutN j (.only [b]) b h (DFrac.own q) o }}

end spec

end EtcdGrove
end Perennial
