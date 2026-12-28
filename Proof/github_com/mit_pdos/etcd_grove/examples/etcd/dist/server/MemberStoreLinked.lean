/-
**The store `grpc.EnableTracing = false` and the end of the start, at the deployed member's package state** (#102, "A1", 2026-12-26; Lean-first, no Rocq counterpart): a check that runs
with the build, used by no proof.

A deployed member will choose between etcd's own `main`, which stores `false` in `grpc.EnableTracing`, and today's `MainLogger`, which stores nothing. grpc needs `tracingOff` in both.
`member_store`: from the empty package state, `examples/etcd/dist/server`'s initializer runs, then the store or nothing, and at the end the start is over (`startOver`) and `tracingOff` holds.
A package that `dist/server` imports and that makes the variable read-only when it is initialized (a wrong entry in `grpcFixers`) breaks this file.

**What it does not say.** etcd's `main` is not here: neither its package's initializer nor any other statement of it. The choice is a Lean `Bool`, not the program's random draw.
`MemberStartLinked.lean`, which comes with the proof of etcd's start, runs `etcdmain`'s initializer too and replaces this file.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.PkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.InitLinked
public import Proof.google_golang_org.grpc.TracingOff
public import Proof.runtime.InitEmpty
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.memberStore

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (getIsPkgInit getIsPkgInit_wf regQs)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [srv_sem : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [promreg_gs : prometheus.PromRegGS GF] [_root_.Perennial.errors.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

abbrev serverPkg := pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server

/-- `examples/etcd/dist/server` imports none of `grpcFixers`. -/
theorem server_off (g : GoString → IProp GF) (H : GetIsPkgInitProp serverPkg g) :
    GetIsPkgInitProp serverPkg (pkgInitOff grpcFixers g) := by
  unfold grpcFixers; solve_pkg_init_off H

/-- **From the machine's empty package state to the end of the start**: `dist/server`'s initializer, then either choice. The start is over and
`tracingOff` holds. -/
theorem member_store [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hfips : _root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ _root_.Perennial.crypto.fips140.godebugFips140 = go!"off")
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : netutil.GetDefaultHost.spec (GF := GF) (hG := hG)) (logger : Bool) :
    ownGoState (∅ : GMap GoString Bool) ∗ prometheus.regsFree (GF := GF) regQs ⊢
      WP (App (Rec BAnon BAnon (if logger then Val #() else
        App (Val (GoInstruction (GoStore go.bool))) (Val (PairV #(globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing) #false)))) (App (Val _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.initialize') (Val #())))
        {{ v, ⌜v = #()⌝ ∗ startOver ∗ tracingOff ∗ isPkgInit (PROP := IProp GF) serverPkg }} := by
  have Hs := server_off _ (getIsPkgInit_wf (GF := GF))
  iintro ⟨Hgs, Hreg⟩
  ihave Hown := ownInitializing_of_empty (pkgInitOff grpcFixers (getIsPkgInit (GF := GF))) $$ Hgs
  wp_bind (App (Val _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.initialize') _)
  iapply (_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.wp_initialize' hfips hbinlog hhost _ Hs) $$ [$Hown $Hreg]
  inext
  iintro ⟨Hown, #Hps⟩
  ihave #Hg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave Hown : ownInitLb (pkgInitOff grpcFixers (getIsPkgInit (GF := GF))) ∅ $$ [Hown]
  · iapply ownInitializing_lb $$ Hown
  wp_pures
  cases logger
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ihave #Hc := tracing_cell $$ Hg
    iapply wp_fupd
    iapply (wp_fixCell_store grpcFixers _ false (getIsPkgInit (GF := GF)) ∅) $$ [Hown]
    · iframe Hc Hown
    inext
    iintro Hown
    imod (startOver_intro ⊤ _ ∅) $$ Hown with #Ho
    imod (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Hg Ho with #Ht
    imodintro
    iframe #
    ipureintro; rfl
  · simp only [↓reduceIte]
    iapply fupd_wp
    imod (startOver_intro ⊤ _ ∅) $$ Hown with #Ho
    imod (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Hg Ho with #Ht
    imodintro
    wp_pures
    try imodintro
    iframe #
    try (ipureintro; rfl)

end

end Perennial.EtcdGrove.memberStore
