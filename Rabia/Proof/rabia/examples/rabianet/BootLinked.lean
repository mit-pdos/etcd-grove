/- Lean-first (no Rocq counterpart).

# rabia's boot: `rabianet`'s first initialization on a machine

Every machine runs `rabianet.initialize' #()`, then its entry point on the deployment's literal (the
statement's `rabia_dist.machines`). No package of `rabianet`'s import closure hands its first run's
state to the entry point (vr's encoding/json registry, swiftpaxos's `client`/`swift` globals), so the
boot is `rabianet`'s generated `wp_initialize'` at the program's table `G` (`BootG G`,
`BootTable.lean`, whose owned packages are `rabianet` alone), run from a machine's empty package state
(`ownInitializing (gOff ownedPkgs G)`, `ownInitializing_of_empty`), under the statement's condition on
the `fips140` GODEBUG setting (`hfips`, which go-redis's initializer's axiom takes). What the entry points get besides
`rabianet`'s `isPkgInit` is **the machine's package state after it** (`ownGoState σ`, out of
`ownInitializing G`): a client and a server claim Rabia's global `config.Conf` with it (`confClaim`),
as each command's `main` did in the kit.

A linking module by name (`*Linked`, CLAUDE.md "Import tiers"): it is the boot the programs' proofs
(`ProgsLinked`, the top level) start with.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.BootTable
public import Rabia.Proof.rabia.examples.rabianet.Init
public import Proof.runtime.PkgInitFirst

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open EtcdGrove (ownInitializing_mono)

local notation "rabianetPkg" => pkg_id.rabia.examples.rabianet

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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [github_com.gogo.protobuf.proto.Hyps GF]

/-- The program's own table is a boot table (every entry its `isPkgInit`). -/
theorem bootG_own : BootG (getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

/-- **`rabianet`'s first initialization**, from the table in which `rabianet` is not initialized
yet: the generated `wp_initialize'` at `G` (every package of the closure by its own, the first time
or not); returns the machine's package state after it. -/
theorem boot_rabianet [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    {G : GoString → IProp GF} (hk : BootG G) :
    {{ ownInitializing (gOff ownedPkgs G) }}
      (App (Val initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) rabianetPkg ∗
        ∃ σ : GMap GoString Bool, ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }} := by
  iintro %Φ Hown HΦ
  ihave Hown := ownInitializing_mono (gOff ownedPkgs G) G (gOff_le ownedPkgs G) $$ Hown
  iapply (wp_initialize' hfips G (wf_rabia_examples_rabianet hk)) $$ Hown
  inext
  iintro ⟨Hown, #Hkp⟩
  ihave Hσ := ownInitializing_goState G $$ Hown
  iapply HΦ
  iframe Hkp Hσ

/-- **A machine's boot**, from its empty package state, at the program's own table. -/
theorem wp_boot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    {{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}
      (App (Val initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) rabianetPkg ∗
        ∃ σ : GMap GoString Bool, ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }} := by
  iintro %Φ Hgs HΦ
  ihave Hown := ownInitializing_of_empty (gOff ownedPkgs (getIsPkgInit (GF := GF))) $$ Hgs
  iapply (boot_rabianet hfips bootG_own) $$ Hown
  iexact HΦ

end boot

end Perennial.rabia.examples.rabianet
