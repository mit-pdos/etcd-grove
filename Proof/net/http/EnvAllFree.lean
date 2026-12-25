/-
**A premise about the environment stated with `Fs.EnvAll` can hold for free** (#102, 2026-12-25; found by the independent
review of `grpcCliPI_first`). `EnvAll P` says `P` under every registration of the Linux extension at `fs_interp`. Which
interpretation of the extension registers it (`GooseInterp`) is chosen by the proof: neither the program's semantics nor
the statement of a theorem fixes it. `interp2` below is a lawful one, over the trusted semantics `fs_semantics`, that is
not `fs_interp`: there "no proxy variable is set" was provable of every environment (`noProxyEnv_free2`), though the program still reads
its environment (`wp_getenv2`). Until then `http.noProxyEnv`, `etcd_dist.noProxyEnv` and `EtcdVerifyOff`, which axioms take
as premises, were so stated. They are `Fs.EnvIs` now, which such an instance cannot meet (`not_noProxyEnv2`).

No proof of a whole program that uses the hole was written. A witness file: nothing imports it. Lean-first.
-/
module
public import Proof.net.http.Boundary
public import GooseLang.Ext.Fs.Specs
@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace EnvAllFree
open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs
open goose_heap

/-- With no registration of `fsExt` at `fs_interp`, "no proxy variable is set" in the form `EnvAll` holds for free. -/
theorem noProxyEnv_free [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    (h : ∀ S : ExtSemantics fsExt, ¬ @HasExt _ _ _ fsExt S fs_interp) :
    EnvAll (L := hG.goose_localGS) (fun e => ∀ k ∈ http.proxyEnvKeys, e k = go!"") := by
  intro S hX
  exact absurd hX (h S)

/-- With no extension named `os`, `Getenv` has no step. -/
theorem getenv_stuck [GooseExts] [GooseSemantics] [GoGlobalContext]
    (h : extNamed exts "os" = none) (v : val) (σ : CfgState) (e' : Expr) (σ' : CfgState) :
    ¬ extStep "os" "Getenv" v σ e' σ' := by
  rintro ⟨E, hE, -⟩
  rw [h] at hE; cases hE

/-- The same extension and semantics, another interpretation: its (unused) global ghost state is `Bool`. -/
@[reducible] def interp2 : ExtInterp fsExt where
  LocalGS := OsGS
  GlobalGS _ := Bool
  localCtx := osLocalCtx
  globalCtx _ _ := iprop(True)
  PreG := OsGpreS
  initgP _ := True
  initP st _ := FsInit st
  globalStart _ _ := iprop(True)
  localStart := osLocalStart
  global_init _ _ _ _ := by
    iapply bupd_intro; iexists true; isplitl [] <;> itrivial
  local_init _ hPre st _ h := os_local_init_env hPre st h

theorem interp2_ne (GF : BundledGFunctors.{0,0,0}) : interp2 ≠ fs_interp := by
  intro h
  have h1 : Bool = Unit := congrArg (fun I : ExtInterp fsExt => I.GlobalGS GF) h
  have h2 : ∀ a b : Bool, a = b := by rw [h1]; intro a b; rfl
  exact absurd (h2 true false) (by decide)

@[reducible] def exts1 : GooseExts := ⟨[fsExt]⟩
@[reducible] def sems1 : @GooseSemantics exts1 := @GooseSemantics.mk exts1 (fs_semantics, PUnit.unit)
@[reducible] def interps1 : @GooseInterp exts1 := @GooseInterp.mk exts1 (interp2, PUnit.unit)

section inst
attribute [local instance] exts1 sems1 interps1

theorem noProxyEnv_free2 [go_gctx : GoGlobalContext] {GF : BundledGFunctors.{0,0,0}}
    [hG : HeapGS HasLC.hasLC GF] :
    EnvAll (L := hG.goose_localGS) (fun e => ∀ k ∈ http.proxyEnvKeys, e k = go!"") := by
  apply noProxyEnv_free
  intro S hX
  exact interp2_ne GF hX.interp_eq

/-- In that instance the extension is registered, with the trusted semantics. -/
theorem interp2_has : @HasExt exts1 sems1 interps1 fsExt fs_semantics interp2 :=
  @HasExt.mk exts1 sems1 interps1 fsExt fs_semantics interp2 ⟨rfl⟩ rfl rfl
/-- The repaired premise does not: there is no registration at `fs_interp`. -/
theorem not_noProxyEnv2 [go_gctx : GoGlobalContext] {GF : BundledGFunctors.{0,0,0}}
    [hG : HeapGS HasLC.hasLC GF] (P : (GoString → GoString) → Prop) :
    ¬ EnvIs (L := hG.goose_localGS) P := by
  rintro ⟨S, hX, -⟩
  exact interp2_ne GF hX.interp_eq
end inst

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [GoGlobalContext]
  [go.BasicIntoValInj]
variable (hX : @HasExt _ _ _ fsExt _ interp2)
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- `Getenv` runs there as at `fs_interp`: a program that reads its environment is not excluded. -/
theorem wp_getenv2 (k : GoString) (Φ : val → IProp GF) :
    ⊢ Φ (#(envOf (@extLocalGS _ _ _ _ fsExt _ interp2 hX L).environ k)) -∗
      WP (ExternalOp fsExt.name "Getenv" (Val (#k))) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply @wp_extStep _ _ _ _ _ _ _ _ _ _ fsExt _ interp2 hX "Getenv" (#k) Φ (by simp [val.isPanic])
  iintro %h %σ %g Hheap Hl -
  icases (show osLocalCtx _ σ ⊣⊢ iprop(⌜_⌝ ∗ osCtx _ σ) from .rfl).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E from Std.LawfulSet.empty_subset)
  iintro Hclose
  isplitr
  · ipureintro
    exact FsSemOk.step_ex _ _ _ _ g _ _ _ ()
      (fun _ _ _ _ _ h1 h2 => mapsTo_unique Hwc.1 h1 h2)
      (.inr (.inr (.inl ⟨rfl, k, rfl, rfl, rfl, rfl⟩)))
  inext
  iintro %e' %h' %σ' %g' %Hst -
  have Hst := FsSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst
  rcases Hst with ⟨Hst, -, -⟩ | ⟨hM, -⟩ | ⟨-, k', hv, rfl, rfl, rfl⟩ | ⟨hM, -⟩
  · simp [IsFsStep] at Hst
  · exact absurd hM (by decide)
  rotate_left
  · exact absurd hM (by decide)
  cases go.intoVal_inj hv
  imod Hclose
  imodintro
  iframe Hheap
  isplitl [HAb HAm HAf HAt Htok Hv Hns Hof Hlk]
  · iapply (show osLocalCtx _ σ' ⊣⊢ iprop(⌜_⌝ ∗ osCtx _ σ') from .rfl).mpr
    isplitl []
    · ipureintro; exact HenvL
    unfold osCtx osCtxF
    iframe Hns Hof Hlk
    iexists Γb, Γm, Γf, Γt
    iframe
    ipureintro; exact Hwc
  isplitl []
  · exact true_intro
  iapply wp_value'
  rw [show σ'.env k = envOf (@extLocalGS _ _ _ _ fsExt _ interp2 hX L).environ k from by
    rw [HenvL]; rfl]
  iexact HΦ
end

end EnvAllFree
end EtcdGrove
end Perennial
