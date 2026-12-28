/-
**`startEtcdOrProxyV2` and `etcdmain.Main` after the package's initialization** (2026-12-25; Lean-first, no Rocq counterpart): a check, by the build, that
the package rows of `startEtcdOrProxyV2.spec`'s and `Main.spec`'s preconditions agree with what `etcdmain`'s initializer leaves.

`etcdmain.initStart.wp_of_init` and `etcdmain.initMain.wp_of_init`: `etcdmain`'s initializer, from the package state of a program's start, leaves a state in which the call is safe, **by the function's
own spec**, at the log level `"info"`. `isPkgInit etcdmain` and the package state `ownInitLb` come together from the initializer
(`etcdmain.initialized_rows`). A row added to either precondition breaks this file until the initializer, or a premise here with its reason, gives it. (Until 2026-12-25 the preconditions
also had the ownership of `rafthttp`'s two timeouts, which contradicts these two rows, and nothing noticed.)

**`DefaultLogLevel`'s row** comes from `logutil`'s package fact, which has the variable at `"info"` for good (`etcdmain.level_row`, `PkgInit.lean`). No row of the
preconditions is a premise here.

**The initializer**: the theorems take its statement (`etcdmain.initializer.law`), and `etcdmain.initializer_law_holds` proves it (`etcdmain.wp_initialize'`), at any
package table in which `etcdmain`'s closure has its facts. `etcdmain.initStart.wp_of` and `etcdmain.initMain.wp_of` put them together.

**The other premises**, about no package: `osInv`, `osSharedInv R` and the data directory `D.own`, which the member's crash invariant gives together
(`Robust.memberGenL_start`); `F`, which is the caller's; the arguments, which the program builds; and the pure premises on the arguments and the environment,
which hold of a deployed member's flags (`mainArgs_startPremises`; `Stage1.etcdMain_run` applies them). A linking module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.InitLinked
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.Main
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The package rows of the two preconditions**, together, from what the initializer leaves. -/
theorem etcdmain.initialized_rows (g : GoString → IProp GF) :
    ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ ownInitLb g ∅ := by
  iintro ⟨Hown, #Hpkg⟩
  iframe #
  iapply ownInitializing_lb g $$ Hown

/-- **`etcdmain`'s initializer** at the package table `g`, given `Rg` (its rights to register metrics). -/
abbrev etcdmain.initializer.law (g : GoString → IProp GF) (Rg : IProp GF) : Prop :=
  {{ ownInitializing g ∗ Rg }} (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #()))
  {{ RET #(); ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain }}

/-- **The initializer, then `startEtcdOrProxyV2(args)`**. -/
theorem etcdmain.initStart.wp_of_init (g : GoString → IProp GF) (Rg : IProp GF) (wp_init : etcdmain.initializer.law (pkgInitOff grpcFixers g) Rg)
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
    (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (argsSl : GoSlice) (prog dir : GoString)
    (wp_startEtcdOrProxyV2 : etcdmain.startEtcdOrProxyV2.spec (GF := GF) (hG := hG) P F go!"info" sets R qc D)
    (hargs : ∀ a ∈ sets, a.ok)
    (hst : ∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) (sets.map (·.name)) ∧
      etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets).cfg.Dir' = dir)
    (hver : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = [])
    (hP : ∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
      r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
        P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) r))
    (hproxy : D.hasProxy = false) :
    {{ -- the start of the program
        ownInitializing (pkgInitOff grpcFixers g) ∗ Rg ∗
        -- about no package
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dir qc ∗ F ∗ argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
      (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #()))
    {{ RET #();
        WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2)) (Val #argsSl)) {{ _v, False }} }} := by
  iintro %Φ ⟨Hown, Hreg, Hos, HR, HD, HF, Hargs⟩ HΦ
  iapply wp_init $$ [$Hown $Hreg]
  inext
  iintro ⟨Hown, #Hpkg⟩
  icases etcdmain.initialized_rows (pkgInitOff grpcFixers g) $$ [$Hown $Hpkg] with ⟨-, Hown⟩
  iapply HΦ
  ihave #Hlvl := etcdmain.level_row $$ Hpkg
  iapply wp_startEtcdOrProxyV2 argsSl prog dir g ∅ hargs hst hver henv hP hproxy $$ [Hown Hos HR HD HF Hargs]
  · iframe Hown Hos HR HD HF Hargs; iframe #
  inext
  iintro %v Hv
  iexact Hv

/-- **The initializer, then `Main(args)`**. -/
theorem etcdmain.initMain.wp_of_init (g : GoString → IProp GF) (Rg : IProp GF) (wp_init : etcdmain.initializer.law (pkgInitOff grpcFixers g) Rg)
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
    (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (argsSl : GoSlice) (prog dir : GoString)
    (wp_Main : etcdmain.Main.spec (GF := GF) (hG := hG) P F go!"info" sets R qc D)
    (hargs : ∀ a ∈ sets, a.ok)
    (hst : ∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) (sets.map (·.name)) ∧
      etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets).cfg.Dir' = dir)
    (hver : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = [])
    (hP : ∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
      r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
        P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) r))
    (hproxy : D.hasProxy = false) :
    {{ -- the start of the program
        ownInitializing (pkgInitOff grpcFixers g) ∗ Rg ∗
        -- about no package
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dir qc ∗ F ∗ argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
      (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #()))
    {{ RET #();
        WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} }} := by
  iintro %Φ ⟨Hown, Hreg, Hos, HR, HD, HF, Hargs⟩ HΦ
  iapply wp_init $$ [$Hown $Hreg]
  inext
  iintro ⟨Hown, #Hpkg⟩
  icases etcdmain.initialized_rows (pkgInitOff grpcFixers g) $$ [$Hown $Hpkg] with ⟨-, Hown⟩
  iapply HΦ
  ihave #Hlvl := etcdmain.level_row $$ Hpkg
  iapply wp_Main argsSl prog dir g ∅ hargs hst hver henv hP hproxy $$ [Hown Hos HR HD HF Hargs]
  · iframe Hown Hos HR HD HF Hargs; iframe #
  inext
  iintro %v Hv
  iexact Hv

/-! ## With the initializer's theorem -/

variable [promreg_gs : prometheus.PromRegGS GF]

/-- `etcdmain`'s closure has no package of `grpcFixers`, so its facts are also those of the table that says that none of them is initialized. -/
theorem etcdmain.pkgInit_off (g : GoString → IProp GF) (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain g) :
    GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain (pkgInitOff grpcFixers g) := by
  unfold grpcFixers; solve_pkg_init_off Hinit

/-- The initializer's theorem, as the law. -/
theorem etcdmain.initializer_law_holds [_root_.Perennial.errors.Assumptions] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : netutil.GetDefaultHost.spec (GF := GF) (hG := hG))
    (g : GoString → IProp GF) (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain g) :
    etcdmain.initializer.law (GF := GF) (hG := hG) g (prometheus.regsFree (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs) :=
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.wp_initialize' hfips hbinlog hhost g Hinit

/-- `etcdmain.initStart.wp_of_init` with the initializer's theorem: nothing is left to give before the call. -/
theorem etcdmain.initStart.wp_of [_root_.Perennial.errors.Assumptions] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : netutil.GetDefaultHost.spec (GF := GF) (hG := hG))
    (g : GoString → IProp GF) (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain g)
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
    (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (argsSl : GoSlice) (prog dir : GoString)
    (wp_startEtcdOrProxyV2 : etcdmain.startEtcdOrProxyV2.spec (GF := GF) (hG := hG) P F go!"info" sets R qc D)
    (hargs : ∀ a ∈ sets, a.ok)
    (hst : ∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) (sets.map (·.name)) ∧
      etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets).cfg.Dir' = dir)
    (hver : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = [])
    (hP : ∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
      r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
        P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) r))
    (hproxy : D.hasProxy = false) :
    {{ -- the start of the program
        ownInitializing (pkgInitOff grpcFixers g) ∗ prometheus.regsFree (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs ∗
        -- about no package
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dir qc ∗ F ∗ argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
      (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #()))
    {{ RET #();
        WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2)) (Val #argsSl)) {{ _v, False }} }} :=
  etcdmain.initStart.wp_of_init g _ (etcdmain.initializer_law_holds hfips hbinlog hhost (pkgInitOff grpcFixers g) (etcdmain.pkgInit_off g Hinit)) P F sets R qc D argsSl prog dir wp_startEtcdOrProxyV2 hargs hst hver henv hP hproxy

/-- `etcdmain.initMain.wp_of_init` with the initializer's theorem: nothing is left to give before the call. -/
theorem etcdmain.initMain.wp_of [_root_.Perennial.errors.Assumptions] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : netutil.GetDefaultHost.spec (GF := GF) (hG := hG))
    (g : GoString → IProp GF) (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain g)
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
    (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (argsSl : GoSlice) (prog dir : GoString)
    (wp_Main : etcdmain.Main.spec (GF := GF) (hG := hG) P F go!"info" sets R qc D)
    (hargs : ∀ a ∈ sets, a.ok)
    (hst : ∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) (sets.map (·.name)) ∧
      etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets).cfg.Dir' = dir)
    (hver : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = [])
    (hP : ∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
      r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
        P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 go!"info") sets) r))
    (hproxy : D.hasProxy = false) :
    {{ -- the start of the program
        ownInitializing (pkgInitOff grpcFixers g) ∗ prometheus.regsFree (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs ∗
        -- about no package
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dir qc ∗ F ∗ argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
      (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #()))
    {{ RET #();
        WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} }} :=
  etcdmain.initMain.wp_of_init g _ (etcdmain.initializer_law_holds hfips hbinlog hhost (pkgInitOff grpcFixers g) (etcdmain.pkgInit_off g Hinit)) P F sets R qc D argsSl prog dir wp_Main hargs hst hver henv hP hproxy

end linked

end EtcdGrove
end Perennial
