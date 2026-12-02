/-
A machine's Linux file system, `fsOf σ`: the file extension's local state in a machine's state, for
any list of extensions that has the file extension. The top-level statements over machines with files
(kvraft's, kvraft-udp's, hraft's crash deployment, k8s's) name it; one definition for all of them
(until 2026-12-02 each restated the same line: notes/k8s-crash-scope.md, "KC-7"). Trusted as a
definition the statements are written in.
-/
module

public import GooseLang.Ext.Fs.Impl

@[expose] public section

noncomputable section

namespace Perennial

/-- A machine's Linux file system: the file extension's local state. -/
abbrev fsOf [GooseExts] [ElemExt Fs.fsExt] (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world

end Perennial
