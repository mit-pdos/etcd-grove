/- Lean-first (no Rocq counterpart).
`os.WriteFile(d/b, data, perm)` of an empty `data`, `b` holding the regular file `i`, with no error (2026-12-12, for
`fileutil.IsDirWriteable.specNET`: a `.touch` left over by a crash between the probe's create and its remove):
`Spec/os/WriteFileTrunc.lean`'s `specTruncS` where the file system does not fail (`FsNoErr`) and `d/b` fits: `nil`.
Go opens with `O_WRONLY|O_CREATE|O_TRUNC`, so the existing file is truncated, not an error. Proved in
`Proof/os/WriteFileTruncNE.lean` over the truncating open (`os.OpenFile.wp_proofTruncS`, whose error arm is witnessed),
the empty `Write`'s no-error hypothesis (`os.File.Write.specEmptyNE`, #92 7629824180) and `Close`.
-/
module

public import Proof.os.PkgInit
public import Spec.os.OpenFileTruncS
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
abbrev os.WriteFile.specTruncSNE : Prop :=
  ∀ (d b : GoString) (sl : GoSlice) (dqs : DFrac) (perm : w32) (R : Roots) (j i : Ino) (N : NameSet)
    (dq dqn : DFrac) (h : NamesH) (qc : Qp),
  NameOk b → N.Mem b → h.cur !! b = some (.file i) → perm &&& W32 0o600 = W32 0o600 →
  FsNoErr → PathFits (child d b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h ∗ trFile i False ∗ sl ↦*{dqs} ([] : List w8) }}
    (App (App (App (Val (@! os.WriteFile)) (Val #(child d b))) (Val #sl)) (Val #perm))
  {{ RET #interface.nil; osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h ∗ trFile i False ∗
      sl ↦*{dqs} ([] : List w8) }}

end spec

end EtcdGrove
end Perennial
