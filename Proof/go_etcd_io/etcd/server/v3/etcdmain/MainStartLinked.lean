/-
**`etcdmain.Main` after its package's initialization** (2026-12-25; Lean-first, no Rocq counterpart): the check that `Main.spec`'s precondition can be met.

`etcdmain.initMain.wp_of`: a program that runs `etcdmain`'s initializer and then `Main(args)` is safe, by `Main.spec`, and what is left to give is
what the initializer does not give. `isPkgInit etcdmain` and the package state `ownInitLb` come together from it (`etcdmain.initialized_rows`). (Until 2026-12-25 the precondition also had the ownership of `rafthttp`'s two timeouts, which contradicts these two.)

One row about a package is not derived, and is a hypothesis (`hlvl`): `logutil.DefaultLogLevel ↦□ lvl`, from `logutil` initialized. It is not a row of the triple's
precondition: the initializer allocates the variable, so nobody holds it before. `logutil`'s initializer proves it (the value is `"info"`) and
drops it, and `logutil`'s package fact, `logutilInit`, does not name the variable; to add it there changes what trust-boundary axioms say of an initialized package.

Left to the caller, about no package: `osInv`, `osSharedInv R` and the data directory `D.own`, which the member's crash invariant gives together
(`Robust.memberGenL_start`), `F`, and the arguments. The initializer's own premises are `wp_initialize'`'s. A linking module: it uses `InitLinked`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.InitLinked
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.Main

@[expose] public section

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
variable [promreg_gs : prometheus.PromRegGS GF] [_root_.Perennial.errors.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The package rows of `Main.spec`'s precondition**, together, from what the initializer leaves. -/
theorem etcdmain.initialized_rows (g : GoString → IProp GF) :
    ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ ownInitLb g ∅ := by
  iintro ⟨Hown, #Hpkg⟩
  iframe #
  iapply ownInitializing_lb g $$ Hown

/-- **The initializer, then `Main(args)`** (see the file header). -/
theorem etcdmain.initMain.wp_of [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : netutil.GetDefaultHost.spec (GF := GF) (hG := hG))
    (g : GoString → IProp GF) (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain g)
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
    (lvl : GoString) (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (argsSl : GoSlice) (prog dir : GoString)
    (wp_Main : etcdmain.Main.spec (GF := GF) (hG := hG) P F lvl sets R qc D)
    -- the one row about a package that is not derived
    (hlvl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ⊢
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl)
    (hargs : ∀ a ∈ sets, a.ok)
    (hst : ∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) (sets.map (·.name)) ∧
      etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).cfg.Dir' = dir)
    (hver : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = [])
    (hP : ∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
      r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
        P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) r))
    (hproxy : D.hasProxy = false) :
    {{ -- the start of the program
        ownInitializing (pkgInitOff grpcFixers g) ∗ prometheus.regsFree (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs ∗
        -- about no package
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dir qc ∗ F ∗ argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
      (App (Rec BAnon BAnon (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)))
        (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #())))
    {{ (v : val), RET v; False }} := by
  iintro %Φ ⟨Hown, Hreg, Hos, HR, HD, HF, Hargs⟩ HΦ
  wp_bind (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') _)
  iapply _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.wp_initialize' hfips hbinlog hhost (pkgInitOff grpcFixers g)
    (by unfold grpcFixers; solve_pkg_init_off Hinit) $$ [Hown Hreg]
  · iframe Hown Hreg
  inext
  iintro ⟨Hown, #Hpkg⟩
  icases etcdmain.initialized_rows (pkgInitOff grpcFixers g) $$ [$Hown $Hpkg] with ⟨-, Hown⟩
  ihave #Hlvl : globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl $$ []
  · iapply hlvl
    iPkgInit
  wp_pures
  iapply wp_Main argsSl prog dir g ∅ hargs hst hver henv hP hproxy $$ [Hown Hos HR HD HF Hargs]
  · iframe Hown Hos HR HD HF Hargs; iframe #
  inext
  iexact HΦ

end linked

end EtcdGrove
end Perennial
