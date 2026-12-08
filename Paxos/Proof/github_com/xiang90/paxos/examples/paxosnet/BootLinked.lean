/- Lean-first (no Rocq counterpart).

# paxos's boot: `paxosnet`'s first initialization on a machine

Every machine runs `paxosnet.initialize' #()`, then its entry point on the deployment's literal (the
statement's `paxos_dist.machines`). No package of `paxosnet`'s import closure hands its first run's state
to the entry point, so the boot is `paxosnet`'s generated `wp_initialize'` at the program's table
(`getIsPkgInit`, `PkgTable.lean`), run from a machine's empty package state
(`EtcdGrove.ownInitializing_of_empty`); the entry point gets `paxosnet`'s `isPkgInit`.

A linking module by name (`*Linked`, CLAUDE.md "Import tiers"): it is the boot the programs' proofs
(`ProgsLinked`, the top level) start with.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.PkgTable
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Init
public import Proof.runtime.InitEmpty

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.github_com.xiang90.paxos.examples.paxosnet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

local notation "paxosnetPkg" => pkg_id.github_com.xiang90.paxos.examples.paxosnet

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

/-- **A machine's boot**, from its empty package state, at the program's own table. -/
theorem wp_boot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    {{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}
      (App (Val initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) paxosnetPkg }} := by
  iintro %Φ Hgs HΦ
  ihave Hown := EtcdGrove.ownInitializing_of_empty (getIsPkgInit (GF := GF)) $$ Hgs
  iapply (wp_initialize' (getIsPkgInit (GF := GF)) getIsPkgInit_wf) $$ Hown
  inext
  iintro ⟨-, #Hkp⟩
  iapply HΦ
  iexact Hkp

end boot

end Perennial.github_com.xiang90.paxos.examples.paxosnet
