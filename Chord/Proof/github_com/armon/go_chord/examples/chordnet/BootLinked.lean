/- Lean-first (no Rocq counterpart).

# chord's boot: `chordnet`'s first initialization on a machine

Every machine runs `chordnet.initialize' #()`, then `Node` on the deployment's literal (the
statement's `chord_dist.machines`), in every generation. As paxos's boot (`Paxos/.../BootLinked.lean`):
`chordnet`'s generated `wp_initialize'` at the program's table (`getIsPkgInit`, `PkgTable.lean`), run
from the machine's empty package state; `Node` gets `chordnet`'s `isPkgInit`.

A linking module by name (`*Linked`, CLAUDE.md "Import tiers").
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.PkgTable
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Init
public import Proof.runtime.InitEmpty

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.github_com.armon.go_chord.examples.chordnet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

local notation "kpkg" => pkg_id.github_com.armon.go_chord.examples.chordnet

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]

/-- **A machine's boot**, from its empty package state, at the program's own table. -/
theorem wp_boot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [HasExt Net.netExt] :
    {{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}
      (App (Val initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) kpkg }} := by
  iintro %Φ Hgs HΦ
  ihave Hown := EtcdGrove.ownInitializing_of_empty (getIsPkgInit (GF := GF)) $$ Hgs
  iapply (wp_initialize' (getIsPkgInit (GF := GF)) getIsPkgInit_wf) $$ Hown
  inext
  iintro ⟨-, #Hkp⟩
  iapply HΦ
  iexact Hkp

end boot

end Perennial.github_com.armon.go_chord.examples.chordnet
