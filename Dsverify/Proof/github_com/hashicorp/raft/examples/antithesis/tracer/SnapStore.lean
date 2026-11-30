/-
Lean-first (no Rocq counterpart). #68 H2 R8 (2026-11-30): `tracer.NoSnapshots`'s store is raft's
snapshot store (`isSnapStore`, `iface/Stores.lean`), from its methods' specs: it never holds a
snapshot (its view `noSnapsOwn`: the latest is `none`), `Create` fails (the contract's error branch),
`List` is empty, `Open` fails. For H2's server proof (raft's `NewRaft` takes `isSnapStore`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots__Create
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots__List
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots__Open

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open github_com.hashicorp.raft

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [raft_sem : github_com.hashicorp.raft.Assumptions]

/-- **`NoSnapshots`' view of the latest snapshot** (`isSnapStore`'s `own`): there is none. Pure, so the
client needs no resource for it. -/
def noSnapsOwn (old : SnapLatest) : IProp GF := iprop(⌜old = none⌝)

/-- `errors.New`'s errors (`*errors.errorString`, method set `{Error() string}`) implement `error`
and have no `Format` method (as the kit's `rpctransport.errorString_errNoFmt`). -/
theorem noSnaps_errNoFmt (x : Loc) :
    errNoFmt (GF := GF) (interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · have h := go.MethodSetIs.method_set_is (t := go.GoType.PointerType errors.errorString.ty) go!"Format"
    simpa [go.methodSetLookup] using h
  · have h := go.MethodSetIs.method_set_is (t := go.GoType.PointerType errors.errorString.ty) go!"Error"
    simpa [go.methodSetLookup] using h

/-- (#68 H2b, helper rb) **`NoSnapshots` sets the hook `noSnap`** (`snapNone`): its view is always `none`. -/
theorem noSnapshots_snapNone : ⊢ snapNone (GF := GF) noSnapsOwn true := by
  unfold snapNone noSnapsOwn
  imodintro
  iintro %lat %h
  isplitl
  · ipureintro; exact h
  · ipureintro; intro _; exact h

/-- **`*noSnapshots` is a snapshot store** (`isSnapStore`) with the view `noSnapsOwn` (no snapshot), for
any `io.EOF` value and any close obligation (`Create` never makes a sink); (#68 H2b, helper rb) with the hook
`noSnap` set (`snapNone`, raft's `rc.hk.noSnap = true`). -/
theorem noSnapshots_isSnapStore
    (wp_Create : noSnapshots.Create.spec (GF := GF) (hG := hG))
    (wp_List : noSnapshots.List.spec (GF := GF) (hG := hG))
    (wp_Open : noSnapshots.Open.spec (GF := GF) (hG := hG))
    (s : Loc) (eof : GoInterface) (Qc : SnapshotMeta → List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ⊢
      isSnapStore ⟨go.GoType.PointerType noSnapshots.ty, #s⟩ noSnapsOwn eof Qc ∗ snapNone noSnapsOwn true := by
  iintro #Hpkg
  isplitl []
  rotate_left
  · iapply noSnapshots_snapNone
  unfold isSnapStore
  isplitr
  · imodintro
    iintro %ver %idx %term %cfgIdx %cfg %trans %Φ HΦ
    iapply wp_Create s ver idx term cfgIdx cfg trans $$ [$Hpkg]
    inext
    iintro %x #HE
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ
    · unfold errOk
      iexists ⟨go.GoType.PointerType errors.errorString.ty, #x⟩
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %Ψ HΨ
      iapply HE
      inext
      iapply HΨ
    · ipureintro; exact noSnaps_errNoFmt x
  isplitr
  · imodintro
    iintro %tid %Φ Htok HAU
    iapply wp_ncfupd_post _ _ rfl
    iapply (wp_List s) $$ [$Hpkg]
    inext
    iintro %sl ⟨Hsl, Hlc1⟩ Hnc
    imod (fupd_mask_subseteq (PROP := IProp GF) (E1 := ⊤) (E2 := ⊤ \ ↑storeN) (by solve_ndisj)) with Hmask
    imod HAU $$ Hnc with ⟨Hnc, HAU⟩
    imod lc_fupd_elim_later (E := ∅) $$ Hlc1 HAU with HAU
    icases HAU with ⟨%old, Hown, Hclose⟩
    iunfold noSnapsOwn at Hown
    icases Hown with %Hold
    subst Hold
    imod Hclose $$ [] with Hk
    · unfold noSnapsOwn; ipureintro; rfl
    imod Hmask with -
    imodintro
    iframe Hnc
    iapply Hk $$ Hsl [] Htok
    ipureintro; rfl
  · imodintro
    iintro %id %tid %Φ Htok HAU
    iapply wp_ncfupd_post _ _ rfl
    iapply (wp_Open s id) $$ [$Hpkg]
    inext
    iintro %x Hlc1 Hnc
    imod (fupd_mask_subseteq (PROP := IProp GF) (E1 := ⊤) (E2 := ⊤ \ ↑storeN) (by solve_ndisj)) with Hmask
    imod HAU $$ Hnc with ⟨Hnc, HAU⟩
    imod lc_fupd_elim_later (E := ∅) $$ Hlc1 HAU with HAU
    icases HAU with ⟨%old, Hown, Hclose⟩
    iunfold noSnapsOwn at Hown
    icases Hown with %Hold
    subst Hold
    imod Hclose $$ [] with Hk
    · unfold noSnapsOwn; ipureintro; rfl
    imod Hmask with -
    imodintro
    iframe Hnc
    iapply Hk $$ [] Htok
    unfold openPost
    iexists _
    ipureintro
    exact ⟨rfl, by simp⟩

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
