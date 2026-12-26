/-
**Both branches of the deployed member's choice, from the machine's first step to the end of the start** (#102, "A1", 2026-12-25; Lean-first, no Rocq counterpart): a check that runs
with the build, used by no proof.

A deployed member will choose between etcd's own `main`, which stores `false` in `grpc.EnableTracing`, and today's `MainLogger`, which stores nothing. grpc needs `tracingOff` in both.
`member_both`: from the empty package state, `etcdmain`'s initializer and `examples/etcd/dist/server`'s run, then either branch, and at the end the start is over (`startOver`) and `tracingOff` holds.
A package that both import and that makes the variable read-only when it is initialized (a wrong entry in `grpcFixers`) breaks this file.

**What it does not say.** The choice is a Lean `Bool`, not the program's random draw; of etcd's `main` only the first statement is run (`Stage1.deployedRun`, `EtcdMainStartLinked.lean`, has all of
it); and the two initializers run one after the other, because `examples/etcd/dist/server` does not import `etcdmain` in this tree. When it does, there is one initializer.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainPkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.InitLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.InitLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.MainStartLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.storeTracing
public import Proof.runtime.InitEmpty

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.memberStart

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.withMain (getIsPkgInit getIsPkgInit_wf)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [srv_sem : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [promreg_gs : prometheus.PromRegGS GF] [_root_.Perennial.errors.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

abbrev serverPkg := pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
abbrev mainPkg := pkg_id.go_etcd_io.etcd.server.v3.etcdmain

/-- `examples/etcd/dist/server` imports none of `grpcFixers`. -/
theorem server_off (g : GoString → IProp GF) (H : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server g) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (pkgInitOff grpcFixers g) := by
  unfold grpcFixers; solve_pkg_init_off H

/-- `etcdmain`'s initializer, `dist/server`'s, then a branch of the choice. -/
def bootThen (e : Expr) : Expr :=
  App (Rec BAnon BAnon (App (Rec BAnon BAnon e) (App (Val _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.initialize') (Val #()))))
    (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #()))

/-- what holds after both initializers, at the table where no package of `grpcFixers` is initialized -/
def booted : IProp GF :=
  iprop(ownInitLb (pkgInitOff grpcFixers (getIsPkgInit (GF := GF))) ∅ ∗ isPkgInit (PROP := IProp GF) serverPkg ∗ isPkgInit (PROP := IProp GF) mainPkg)

/-- The package state with the registration rights, in the form that the initializers take. -/
theorem toResL (g : GoString → IProp GF) (qs : List (GoString × List GoString × List w64)) :
    ownInitializing g ∗ prometheus.regsFree (GF := GF) qs ⊢ ownInitResL g (regResL qs) := by
  iintro ⟨Hown, HR⟩
  ihave HR := regsFree_regResL qs $$ HR
  rw [ownInitializing_unseal]
  unfold ownInitializingDef ownInitResL initsOk
  icases Hown with ⟨%σ, Hg, #Hi⟩
  iexists σ
  iframe Hg
  isplitl []
  · imodintro; iexact Hi
  · unfold initResL
    iapply BigSepL.bigSepL_mono_of_forall (fun {_ e} => ?_) $$ HR
    unfold initRes
    split
    · iintro -; itrivial
    · iintro H; iexact H

/-- The package state, back out of that form. -/
theorem ofResL (g : GoString → IProp GF) (L : List (GoString × IProp GF)) :
    ownInitResL g L ⊢ ownInitLb g ∅ := by
  unfold ownInitResL ownInitLb
  iintro ⟨%σ, Hg, #Hi, -⟩
  iexists σ
  iframe Hg
  isplitl []
  · imodintro; iexact Hi
  · ipureintro; exact initLe_empty σ

/-- The two initializers, from the machine's empty package state. -/
theorem boot_ok [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : netutil.GetDefaultHost.spec (GF := GF) (hG := hG)) (e : Expr) (Φ : val → IProp GF) :
    ownGoState (∅ : GMap GoString Bool) ∗ prometheus.regsFree (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs ∗
      (booted -∗ WP e {{ Φ }}) ⊢ WP (bootThen e) {{ Φ }} := by
  have Hm := etcdmain.pkgInit_off _ (getIsPkgInit_wf (GF := GF)).2
  have Hs := server_off _ (getIsPkgInit_wf (GF := GF)).1
  iintro ⟨Hgs, Hreg, Hk⟩
  ihave Hown := ownInitializing_of_empty (pkgInitOff grpcFixers (getIsPkgInit (GF := GF))) $$ Hgs
  ihave Hown := toResL _ _ $$ [$Hown $Hreg]
  unfold bootThen
  wp_bind (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') _)
  iapply (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.wp_initialize'_res hfips hbinlog hhost _ Hm) $$ Hown
  inext
  iintro ⟨Hown, #Hpm⟩
  wp_pures
  wp_bind (App (Val _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.initialize') _)
  -- the registration rights that `dist/server`'s initializer takes are among `etcdmain`'s
  iapply (initResL_sub _ (regResL (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs)
    (regResL (GF := GF) _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.regQs)
    (List.Sublist.map _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ List.Sublist.slnil))))))))))))))))) _ _
    (_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.wp_initialize'_res hfips hbinlog _ Hs)) $$ Hown
  inext
  iintro ⟨Hown, #Hps⟩
  wp_pures
  iapply Hk
  unfold booted
  iframe #
  iapply ofResL $$ Hown

/-- **etcd's `main`'s branch**: the store of `false` runs, and then the start can be ended: `tracingOff`. -/
theorem branch_main (Φ : val → IProp GF) :
    booted ∗ (startOver ∗ tracingOff ∗ isPkgInit (PROP := IProp GF) serverPkg ∗ isPkgInit (PROP := IProp GF) mainPkg -∗ Φ #()) ⊢
      WP (App (Val (GoInstruction (GoStore go.bool))) (Val (PairV #(globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing) #false))) {{ Φ }} := by
  unfold booted
  iintro ⟨⟨Hown, #Hs, #Hm⟩, HΦ⟩
  ihave #Hg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  iapply wp_fupd
  iapply (etcdmain.storeTracing_law_holds (getIsPkgInit (GF := GF)) ∅) $$ [Hown]
  · iframe Hown; iframe #
  inext
  iintro Hown
  imod (startOver_intro ⊤ _ ∅) $$ Hown with #Ho
  imod (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Hg Ho with #Ht
  imodintro
  iapply HΦ
  iframe #

/-- **`MainLogger`'s branch**: the start is ended after the choice, which gives `tracingOff`. -/
theorem branch_logger :
    booted (GF := GF) ⊢ |={⊤}=> startOver ∗ tracingOff ∗ isPkgInit (PROP := IProp GF) serverPkg := by
  unfold booted
  iintro ⟨Hown, #Hs, #Hm⟩
  ihave #Hg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  imod (startOver_intro ⊤ _ ∅) $$ Hown with #Ho
  imod (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Hg Ho with #Ht
  imodintro
  iframe #
/-- **From the machine's empty package state to the end of the start, for both choices**: the two initializers, then nothing (`MainLogger`'s branch,
which ends the start here) or etcd's `main`'s store. Either way the start is over and `tracingOff` holds. -/
theorem member_both [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : netutil.GetDefaultHost.spec (GF := GF) (hG := hG)) (logger : Bool) :
    ownGoState (∅ : GMap GoString Bool) ∗ prometheus.regsFree (GF := GF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs ⊢
      WP (bootThen (if logger then Val #() else
        App (Val (GoInstruction (GoStore go.bool))) (Val (PairV #(globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing) #false))))
        {{ v, ⌜v = #()⌝ ∗ startOver ∗ tracingOff ∗ isPkgInit (PROP := IProp GF) serverPkg }} := by
  iintro ⟨Hgs, Hreg⟩
  iapply boot_ok hfips hbinlog hhost
  iframe Hgs Hreg
  iintro Hb
  cases logger
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iapply branch_main
    iframe Hb
    iintro ⟨#Ho, #Ht, #Hs, -⟩
    iframe #
    ipureintro; rfl
  · simp only [↓reduceIte]
    iapply fupd_wp
    imod branch_logger $$ Hb with ⟨#Ho, #Ht, #Hs⟩
    imodintro
    wp_pures
    try imodintro
    iframe #
    try (ipureintro; rfl)

end

end Perennial.EtcdGrove.memberStart
