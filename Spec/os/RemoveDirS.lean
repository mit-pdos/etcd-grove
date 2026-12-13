/-
`os.Remove(name)` of a name holding a directory (this repository's `os`), in the tree's shared mode
(`GooseLang/Ext/Fs/TreeShared.lean`): the model (`TrustedCode/os.lean`) is `unlink(2)` (the extension's
`Unlink`), then, if it failed, `rmdir(2)` (`Rmdir`), each attempt after its own `CallBegin`, each retried
on `EINTR`. The `unlink` of a directory fails with no effect; the `rmdir` removes an empty directory (or fails,
perhaps after removing it: an `EINTR` retry then finds the name gone) and fails with no effect on a non-empty
one (Linux's `ENOTEMPTY`, measured on the stock-ext4 configuration, `examples/osfs/semantics/meta_open_excl_test.go`,
`TestRemoveAbsentOrDir`). (`examples/bbolt/etcdapi`'s `server.snapshot`, which removes any old `snap` before it
creates a fresh one; with `Spec/os/Remove.lean`'s specs for a file and `Spec/os/RemoveAbsentS.lean`'s for a
name holding nothing.)

* `os.Remove.specDirS`: `d/b` holds the directory `J`. The caller holds the whole claim on `b`, the whole claim
  on `J`'s names (`.except []`: what `rmdir` reads to know `J` empty, `wp_osRmdirS`) and the **whole** call
  permission of `d`'s key: removing a directory changes the paths under it, so the shared mode's `rmdir` of an
  empty one needs every other call of the key out of flight (`WholeG`, `GooseLang/Ext/Fs/TreeSharedLog.lean`;
  more than Linux needs, `notes/perennial-changes.md`). Afterwards `b` holds nothing, or the call returned an
  error and nothing changed; a non-empty `J` always gives the latter. `J`'s claim is given back either way (once
  `J` is unlinked it names no path, and the caller may drop it).

Proved in `Proof/os/RemoveDirS.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.os.Remove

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
abbrev os.Remove.specDirS : Prop :=
  ∀ (d b : GoString) (j J : Ino) (R : Roots) (qd : Qp) (h hJ : NamesH),
  NameOk b → h.cur !! b = some (.dir J) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
      osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗ osNames j (.only [b]) (DFrac.own 1) h ∗
      osNames J (.except []) (DFrac.own 1) hJ }}
    (App (Val (@! os.Remove)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d (DFrac.own qd) j ∗
      osCallPerm (callKey R d) 1 ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
      ∃ h' : NamesH, osNames j (.only [b]) (DFrac.own 1) h' ∗
        ⌜(h'.cur !! b = none ∨ (h' = h ∧ err ≠ interface.nil)) ∧
          (hJ.cur ≠ ∅ → h' = h ∧ err ≠ interface.nil)⌝ }}

end spec

end EtcdGrove
end Perennial
