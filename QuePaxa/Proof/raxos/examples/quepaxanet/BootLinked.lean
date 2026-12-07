/- Lean-first (no Rocq counterpart).

# quepaxa's boot: `quepaxanet`'s first initialization on a machine

Every machine runs `quepaxanet.initialize' #()`, then its entry point on the deployment's literal (the
statement's `quepaxa_dist.machines`). No package of `quepaxanet`'s import closure hands its first run's
state to the entry point, so the boot is `quepaxanet`'s generated `wp_initialize'` at the program's
table `G` (`BootG G`, `BootTable.lean`, whose owned packages are `quepaxanet` alone), run from a
machine's empty package state (`ownInitializing (gOff ownedPkgs G)`, `ownInitializing_of_empty`), under
the statement's condition on the `fips140` GODEBUG setting (`hfips`, which go-redis's initializer's
axiom takes: QuePaxa's replica imports go-redis). The entry points get `quepaxanet`'s `isPkgInit` and
the machine's package state after it (`ownGoState σ`, unused: rabia's `BootLinked.lean`).

A linking module by name (`*Linked`, CLAUDE.md "Import tiers"): it is the boot the programs' proofs
(`ProgsLinked`, the top level) start with.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.BootTable
public import QuePaxa.Proof.raxos.examples.quepaxanet.InitLinked
public import Proof.runtime.PkgInitFirst

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.raxos.examples.quepaxanet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open EtcdGrove (ownInitializing_mono)

local notation "quepaxanetPkg" => pkg_id.raxos.examples.quepaxanet

/-- A machine's empty package state is `ownInitializing` of any table. -/
theorem ownInitializing_of_empty [GooseExts] [GooseSemantics] [GooseInterp]
    [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    (g : GoString → IProp GF) :
    ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ ⊢ ownInitializing g := by
  rw [ownInitializing_unseal]
  unfold ownInitializingDef
  iintro Hg
  iexists ∅
  iframe Hg
  iintro !>
  iapply BigSepM.bigSepM_empty.2
  iempintro

/-- After the initialization, the machine's package state. -/
theorem ownInitializing_goState [GooseExts] [GooseSemantics] [GooseInterp]
    [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    (g : GoString → IProp GF) :
    ownInitializing g ⊢
      ∃ σ : GMap GoString Bool, ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ := by
  rw [ownInitializing_unseal]
  unfold ownInitializingDef
  iintro ⟨%s, Hg, -⟩
  iexists s
  iexact Hg

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

/-- The program's own table is a boot table (every entry its `isPkgInit`). -/
theorem bootG_own : BootG (getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

/-- **`quepaxanet`'s first initialization**, from the table in which `quepaxanet` is not initialized
yet: the generated `wp_initialize'` at `G` (every package of the closure by its own, the first time
or not); returns the machine's package state after it. -/
theorem boot_quepaxanet [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    {G : GoString → IProp GF} (hk : BootG G) :
    {{ ownInitializing (gOff ownedPkgs G) }}
      (App (Val initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) quepaxanetPkg ∗
        ∃ σ : GMap GoString Bool, ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }} := by
  iintro %Φ Hown HΦ
  ihave Hown := ownInitializing_mono (gOff ownedPkgs G) G (gOff_le ownedPkgs G) $$ Hown
  iapply (wp_initialize' hfips hbinlog G (wf_raxos_examples_quepaxanet hk)) $$ Hown
  inext
  iintro ⟨Hown, #Hkp⟩
  ihave Hσ := ownInitializing_goState G $$ Hown
  iapply HΦ
  iframe Hkp Hσ

/-- **A machine's boot**, from its empty package state, at the program's own table. -/
theorem wp_boot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"") :
    {{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}
      (App (Val initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) quepaxanetPkg ∗
        ∃ σ : GMap GoString Bool, ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }} := by
  iintro %Φ Hgs HΦ
  ihave Hown := ownInitializing_of_empty (gOff ownedPkgs (getIsPkgInit (GF := GF))) $$ Hgs
  iapply (boot_quepaxanet hfips hbinlog bootG_own) $$ Hown
  iexact HΦ

end boot

end Perennial.raxos.examples.quepaxanet
