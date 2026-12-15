/-
**Why the perturbation attack no longer refutes grpclog's `init` axiom** (etcd-grove#94,
2026-12-15, prototyped on p2-opaqueimpl; nothing imports this module, it is a checked note).

Until 2026-12-15 grpclog's `init.«0»` was names-only and its trust-boundary axiom `initFuncsOk` claimed
`{{ True }} @! init.«0» #() {{ RET #(); True }}`, `@! init.«0»` being `#(functions init.«0» [])`, the
entry of whatever semantics instance's function table. vasnesterov/etcd-grove `Audit/NoGoSemantics.lean`
(at 4a4cf37106, `no_go_semantics_grpclog`) took any instance `S`, built `semP`, the same instance but
for `functions init.«0» [] = badF` (`fnsP`: a function returning `true`, not `()`), applied the axiom
at `semP` (it quantified over every instance) and refuted it by Perennial's adequacy: `go.Semantics →
False`.

Now `init.«0»` is trusted with an `opaque` body `init.«0».impl` (`TrustedCode/google_golang_org/grpc/
grpclog.lean`), goose's `Assumptions` hold the field `init.«0»_unfold : FuncUnfold init.«0» []
init.«0».impl`, and the axiom `init_0_implOk` is about `init.«0».impl` itself. The same construction,
replayed here, ends somewhere else:

* `pin_at_perturbed_iff`: at the perturbed table, the pinning field says exactly
  `#f' = init.«0».impl`. So applying the axiom to `@! init.«0»` at `semP` needs `#badF = init.«0».impl`;
* `attack_ends_in_impl_ne`: Vasilii's adequacy argument, run on the axiom (at the instance `S` itself:
  no perturbation is needed any more, the axiom names no table entry), proves only
  `init.«0».impl ≠ #badF`: a fact about the opaque constant, true in its model
  (`witness_ne_badF`: the witness body `λ: <>, #()` of `init_0_implOk_witness` is not `badF`);
* `perturbed_not_pinned`/`perturbed_not_assumptions`: hence the perturbed table satisfies neither the
  pinning field nor grpclog's `Assumptions`; a top-level statement binding `[grpclog.Assumptions]`
  cannot be instantiated at it;
* `attack_closed`: closed, over Perennial's `[fsExt]` bundle, from the real axiom.

Note that `init_0_implOk` does not even take a `go.Semantics` instance (its statement looks up no
table entry, so Lean drops the unused section variable `sem`): there is no instance left to perturb.

What this does not show: that no OTHER unpinned table name remains (every names-only axiom of the
same shape is still open to the attack; #94 converts them one by one: on 2026-12-15 grpclog's,
client/v3's and k8s meta/v1's), nor a closed model of all the
axioms (the witness theorem is per axiom).

The adequacy argument is Vasilii's (`no_go_semantics_of`), adapted: copied, not imported (his file is
not in this repository).
-/
module

public import Proof.google_golang_org.grpc.grpclog.Init
public import Perennial.GooseLang.Adequacy
public import Perennial.GooseLang.CrashLang
public import Perennial.GooseLang.Ext.Fs.Adequacy

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.grpclogPin

open Perennial Perennial.go
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Language.Notation EctxLanguage.Notation

section
variable [GooseExts] [gctx : GoGlobalContext]

/-- Vasilii's perturbation of a function table (`fnsP`, `Audit/NoGoSemantics.lean`): `n0` at no type
arguments maps to `f'`, every other entry as in `F`. -/
def fnsP (F : GoSemanticsFunctions) (n0 : GoString) (f' : GoFunc) : GoSemanticsFunctions :=
  open Classical in
  { F with functions := fun n ts => if n = n0 ∧ ts = [] then f' else F.functions n ts }

/-- The function his perturbed table gives the name: it returns `true`, not `()`. -/
def badF : GoFunc := ⟨BAnon, BAnon, Val (LitV (LitBool true))⟩

/-- **At the perturbed table, grpclog's pinning field says exactly that the opaque body is the
perturbed function.** -/
theorem pin_at_perturbed_iff (F : GoSemanticsFunctions) (f' : GoFunc) :
    @FuncUnfold _ (fnsP F google_golang_org.grpc.grpclog.init.«0» f') gctx
      google_golang_org.grpc.grpclog.init.«0» [] google_golang_org.grpc.grpclog.init.«0».impl ↔
      (#(f' : GoFunc) : val) = google_golang_org.grpc.grpclog.init.«0».impl := by
  have h : @functions _ (fnsP F google_golang_org.grpc.grpclog.init.«0» f')
      google_golang_org.grpc.grpclog.init.«0» [] = f' := by
    show (open Classical in if _ = _ ∧ ([] : List go.GoType) = [] then f' else _) = f'
    rw [if_pos ⟨rfl, rfl⟩]
  constructor
  · intro hu
    have := hu.func_unfold
    rw [h] at this
    exact this
  · intro he
    exact @FuncUnfold.mk _ (fnsP F google_golang_org.grpc.grpclog.init.«0» f') gctx
      google_golang_org.grpc.grpclog.init.«0» [] google_golang_org.grpc.grpclog.init.«0».impl
      (by rw [h]; exact he)

/-- **The witness model refutes `#badF = google_golang_org.grpc.grpclog.init.«0».impl`**: read `init.«0».impl` as the witness body
`λ: <>, #()` (`init_0_implOk_witness`) and the equation is false. -/
theorem witness_ne_badF [lctx : GoLocalContext] (S : @go.Semantics _ lctx gctx) :
    (λ: <>, #() : val) ≠ #(badF : GoFunc) := by
  haveI := S
  have hunit : (#() : val) = LitV LitUnit := congrFun (go.intoVal_unfold Unit) ()
  have hfunc : (#(badF : GoFunc) : val) = RecV BAnon BAnon (Val (LitV (LitBool true))) :=
    congrFun (go.intoVal_unfold GoFunc) badF
  rw [hfunc]
  intro h
  simp [hunit] at h

/-- **Vasilii's adequacy argument, run on the restated axiom, proves only `init.«0».impl ≠ #badF`.**
`Hax` is `init_0_implOk`'s statement (at every instance over the bundle `GF`); the conclusion is a
fact about the opaque constant (true in the witness model, `witness_ne_badF`), not `False`. The proof
is `no_go_semantics_of`'s, at `S` itself (no perturbed instance: the axiom names no table entry). -/
theorem attack_ends_in_impl_ne [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
    [hPre : GooseGpreS GF] (w : ExtsLocalState exts) (gw : ExtsGlobalState exts)
    (Hinitg : extsInitgP gw) (Hinit : extsInitP w gw)
    (Hax : ∀ [hG : HeapGS .hasLC GF] [sem : @go.Semantics _ hG.goose_localGS.goose_go_local_context gctx],
      {{ (True : IProp GF) }} (App (Val google_golang_org.grpc.grpclog.init.«0».impl) (Val #())) {{ RET #(); True }})
    (L : GoLocalContext) (S : @go.Semantics _ L gctx) : google_golang_org.grpc.grpclog.init.«0».impl ≠ #(badF : GoFunc) := by
  intro heq
  have hunit : (#() : val) = LitV LitUnit := by
    haveI := S
    exact congrFun (go.intoVal_unfold Unit) ()
  have hfunc : (#(badF : GoFunc) : val) = RecV BAnon BAnon (Val (LitV (LitBool true))) := by
    haveI := S
    exact congrFun (go.intoVal_unfold GoFunc) badF
  let σ : state := { heap := ∅, goState := ⟨L, ∅⟩, world := w, threads := 1 }
  let g : GlobalState := { globalWorld := gw, usedProphId := ∅ }
  let e : Expr := App (Val google_golang_org.grpc.grpclog.init.«0».impl) (Val #())
  let wv : val := LitV (LitBool true)
  have he : e = App (Val (RecV BAnon BAnon (Val wv))) (Val (LitV LitUnit)) := by
    simp only [e, wv, heq, hfunc, hunit]
  have Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = 2 →
      threadBound GF = 3 →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world -∗
        ownGoState σ.goState.packageState -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
    intro hG _ _ hl
    let Sh : @go.Semantics _ hG.goose_localGS.goose_go_local_context gctx :=
      @Eq.rec GoLocalContext _ (fun L _ => @go.Semantics _ L gctx) S _ hl.symm
    have key := @Hax hG Sh
    iintro _ _ _ _
    imodintro
    iapply key
    · itrivial
    · inext
      iintro _
      ipureintro
      rfl
  have hb : HeadStep e (σ, g) [] (Val wv) (σ, g) [] := by
    rw [he]
    refine HeadStep.base ?_ (BaseStep.BetaS BAnon BAnon (Val wv) (LitV LitUnit) (σ, g))
    rintro p ⟨Ki, _, hK⟩
    cases Ki <;> simp [fillItem] at hK
  have Hsteps : RealNsteps 1 ([e], (σ, g)) [] ([Val wv], (σ, g)) := by
    have hp : @PrimStep.primStep _ _ _ gooseRealLang.toPrimStep (e, (σ, g)) [] (Val wv, (σ, g), []) :=
      @EctxLanguage.primStep_of_baseStep _ _ _ _ _
        (@EctxItemLanguage.instEctxLanguage _ _ _ _ _ gooseRealEctxiLang) _ _ _ _ _ _ hb
    have hs := @Language.Step.of_primStep _ _ _ _ gooseRealLang e (σ, g) [] (Val wv) (σ, g) [] hp [] []
    exact @Language.NSteps.cons _ _ _ _ gooseRealLang 0 _ _ _ [] [] hs (@Language.NSteps.refl _ _ _ _ gooseRealLang _)
  have Hlive : RealThreadsBelow 3 1 ([e], ((σ, g) : CfgState)) := by
    intro k κs ρ' hk hst
    have := real_nsteps_threads hst
    simp only at this ⊢
    have h1 : σ.threads = 1 := rfl
    omega
  have H := goose_adequacy (GF := GF) 2 3 e σ g (fun v => v = #())
    (fun p h => intoVal_ne_PanicV () p h.symm) Hinitg Hinit Hwp
    1 [] [Val wv] (σ, g) Hsteps (by omega) rfl Hlive
  have hw := H.1 wv [] rfl
  rw [hunit] at hw
  revert hw
  simp [wv]

/-- **The perturbed table does not satisfy grpclog's pinning field** (given the axiom and any instance). -/
theorem perturbed_not_pinned [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
    [hPre : GooseGpreS GF] (w : ExtsLocalState exts) (gw : ExtsGlobalState exts)
    (Hinitg : extsInitgP gw) (Hinit : extsInitP w gw)
    (Hax : ∀ [hG : HeapGS .hasLC GF] [sem : @go.Semantics _ hG.goose_localGS.goose_go_local_context gctx],
      {{ (True : IProp GF) }} (App (Val google_golang_org.grpc.grpclog.init.«0».impl) (Val #())) {{ RET #(); True }})
    (L : GoLocalContext) (S : @go.Semantics _ L gctx) :
    ¬ @FuncUnfold _ (fnsP S.sem_fn google_golang_org.grpc.grpclog.init.«0» badF) gctx
      google_golang_org.grpc.grpclog.init.«0» [] google_golang_org.grpc.grpclog.init.«0».impl :=
  fun h => attack_ends_in_impl_ne w gw Hinitg Hinit Hax L S ((pin_at_perturbed_iff _ _).1 h).symm

/-- **Nor grpclog's `Assumptions`**, whatever the local context paired with it: a statement that binds
`[google_golang_org.grpc.grpclog.Assumptions]` is not instantiable at Vasilii's perturbed instance. -/
theorem perturbed_not_assumptions [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
    [hPre : GooseGpreS GF] (w : ExtsLocalState exts) (gw : ExtsGlobalState exts)
    (Hinitg : extsInitgP gw) (Hinit : extsInitP w gw)
    (Hax : ∀ [hG : HeapGS .hasLC GF] [sem : @go.Semantics _ hG.goose_localGS.goose_go_local_context gctx],
      {{ (True : IProp GF) }} (App (Val google_golang_org.grpc.grpclog.init.«0».impl) (Val #())) {{ RET #(); True }})
    (L : GoLocalContext) (S : @go.Semantics _ L gctx) (L' : GoLocalContext) :
    ¬ @google_golang_org.grpc.grpclog.Assumptions _ gctx L'
      (fnsP S.sem_fn google_golang_org.grpc.grpclog.init.«0» badF) :=
  fun h => perturbed_not_pinned w gw Hinitg Hinit Hax L S h.«init.0_unfold»

end

section fs
attribute [local instance] fsExts fsExtsSemantics fsExtsInterp

/-- **Closed, from the real axiom**: over Perennial's `[fsExt]` bundle, every instance's perturbation
at `init.«0»` violates grpclog's `Assumptions`; the attack's end point is `init.«0».impl ≠ #badF`. -/
theorem attack_closed :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext) (S : @go.Semantics fsExts L gctx),
      google_golang_org.grpc.grpclog.init.«0».impl ≠ #(badF : GoFunc) ∧
      ∀ L' : GoLocalContext, ¬ @google_golang_org.grpc.grpclog.Assumptions _ gctx L'
        (fnsP S.sem_fn google_golang_org.grpc.grpclog.init.«0» badF) :=
  fun L S =>
    ⟨attack_ends_in_impl_ne (GF := fsGF) default default ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (fun {hG} {sem} => google_golang_org.grpc.grpclog.init_0_implOk (hG := hG)) L S,
     perturbed_not_assumptions (GF := fsGF) default default ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (fun {hG} {sem} => google_golang_org.grpc.grpclog.init_0_implOk (hG := hG)) L S⟩

end fs

end Perennial.EtcdGrove.grpclogPin

#print axioms Perennial.EtcdGrove.grpclogPin.attack_closed
#print axioms Perennial.google_golang_org.grpc.grpclog.init_0_implOk_witness
