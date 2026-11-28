/-
`Model()` (kit.go) against the list of appends' porcupine model spec `regS`, and `newGen`'s spec
(notes/dsv-hraft.md, S5e, "Appends"), as craq's `craqnet/ModelDefs.lean`: `step` (`wp_step`: `goStep` of
the decoded answer, `ModelStep.lean`) over read-only slices of the state's values, `regDec` on boxed values
(`regDec_box`), `Model.spec`, `newGen.spec`; and the store's decoding facts remote's `Check` needs
(`regS_pendDec`, `regR_encOut_inj`). `KitProof.lean` proves `Model.wp_proof` and `newGen.wp_proof`.

BASE (hraft append): the helpers' WPs (`pushLog`, `pushPend`, `findPend`, `erasePend`, `split8`, `match`)
and `wp_step` are A2's.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelSet
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.KitCodecDefs
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pend
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote

/-! ## porcupine's model -/

section model
variable [GooseExts] [GoGlobalContext]

/-- An answer `Out{u, f, w}`, decoded: unknown is an error, else the output `(f, w)`. -/
def decAns (u f : Bool) (w : StrB) : Ans HOut := if u then .err else .ok ⟨(f, w.1), w.2⟩

open Classical in
/-- porcupine's operations as the store's: a boxed input and a boxed bounded `Out`; anything else
decodes to nothing. -/
def regDec (io : OpV) : Option (HIn × Ans HOut) :=
  if h : ∃ (i : HIn) (u f : Bool) (w : StrB), io = (inV i.1, outVal u f w.1) then
    let i := Classical.choose h
    let u := Classical.choose (Classical.choose_spec h)
    let f := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    let w := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    some (i, decAns u f w)
  else none

/-- **The list's porcupine model**, as the pending library's invariant sees it (its sequential
model only). -/
def regS0 {GF : BundledGFunctors} : ModelSpec GF (PSet service.Reg HIn) where
  M := pM regB regDec
  rep _ _ _ := iprop(True)
  ioOk i o := iprop(⌜(∃ x : HIn, i = inV x.1) ∧ ∃ (u f : Bool) (w : StrB), o = outVal u f w.1⌝)
  ioOk_pers _ _ := by infer_instance

end model

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- kit.go's `pend` of a pending append: its element and its `At`. -/
def pendG (p : PendA) : pend := pend.mk (pendV p.1) (W64 p.2)

/-- A model value: the boxed `State{Log, Pend}` of read-only slices of the list `L` and of the pending
appends `P`; `(L, P)` brackets the set `s` (`Sim`) and keeps the Go state's invariant after `k` steps
(`GoInv`). -/
def regRep (k : Nat) (v : GoInterface) (s : PSet service.Reg HIn) : IProp GF :=
  iprop(∃ (lsl psl : GoSlice) (L : List GoString) (P : List PendA),
    ⌜v = interface.mkOk State.ty #(State.mk lsl psl) ∧ Sim L P s ∧ GoInv k L P⌝ ∗
    lsl ↦*□ L ∗ psl ↦*□ P.map pendG)

/-- **The list's porcupine model**: `pM regB regDec`, over `Model()`'s values. -/
def regS : ModelSpec GF (PSet service.Reg HIn) where
  M := (regS0 (GF := GF)).M
  rep k v s := regRep k v s
  ioOk := (regS0 (GF := GF)).ioOk
  ioOk_pers := (regS0 (GF := GF)).ioOk_pers

end spec

/-! ## `step` -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [bvi : go.BasicIntoValInj]

local notation "kpkg" => pkg_id.github_com.hashicorp.raft.examples.hraftnet

set_option goose.wp.extras true

/-- kit.go's `In` of an input. -/
def inOf (i : HIn) : In := In.mk i.1.1 i.1.2.1 i.1.2.2

/-- What `step` returns: the verdict of `goStep` on the decoded answer, and when it allows the
step, a state holding `goStep`'s next state. -/
def goStepPost (L : List GoString) (P : List PendA) (i : HIn) (u f : Bool) (w : StrB) (ok : Bool)
    (s' : State) : IProp GF :=
  iprop(⌜ok = (goStep L P i (decAns u f w)).isSome⌝ ∗
    if ok then ∃ (lsl' psl' : GoSlice) (L' : List GoString) (P' : List PendA),
      ⌜s' = State.mk lsl' psl' ∧ goStep L P i (decAns u f w) = some (L', P')⌝ ∗
      lsl' ↦*□ L' ∗ psl' ↦*□ P'.map pendG
    else True)

/-- **`step`** computes `goStep` (`k`: the steps so far, the Go state's bounds). -/
theorem wp_step (lsl psl : GoSlice) (k : Nat) (hk : k < 2 ^ 40) (L : List GoString) (P : List PendA)
    (hinv : GoInv k L P) (i : HIn) (u f : Bool) (w : StrB) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ lsl ↦*□ L ∗ psl ↦*□ P.map pendG }}
      (App (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.step))
        (Val #(State.mk lsl psl))) (Val #(inOf i))) (Val #(Out.mk u f w.1)))
    {{ (ok : Bool) (s' : State), RET (PairV #ok #s'); goStepPost L P i u f w ok s' }} := by
  sorry -- hraft append: A2

end proof

/-! ## `regDec` on boxed values -/

section dec
variable [GooseExts] [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [GoSemanticsFunctions]
variable [sem : go.Semantics] [bvi : go.BasicIntoValInj]
variable [package_sem : Assumptions]

/-- `In`'s values are injective. -/
theorem in_intoVal_inj {x y : In} (h : (#x : val) = #y) : x = y := by
  have hV := (In.TypeAssumptions.get_V x).isGoStep_det_internal.isGoStep_pure_det
  have hV' := (In.TypeAssumptions.get_V y).isGoStep_det_internal.isGoStep_pure_det
  have hW := (In.TypeAssumptions.get_Way x).isGoStep_det_internal.isGoStep_pure_det
  have hW' := (In.TypeAssumptions.get_Way y).isGoStep_det_internal.isGoStep_pure_det
  have hP := (In.TypeAssumptions.get_Put x).isGoStep_det_internal.isGoStep_pure_det
  have hP' := (In.TypeAssumptions.get_Put y).isGoStep_det_internal.isGoStep_pure_det
  rw [h, hV'] at hV
  rw [h, hW'] at hW
  rw [h, hP'] at hP
  have eV : Val #x.V' = Val #y.V' := (congrFun hV (Val #y.V')) ▸ rfl
  have eW : Val #x.Way' = Val #y.Way' := (congrFun hW (Val #y.Way')) ▸ rfl
  have eP : Val #x.Put' = Val #y.Put' := (congrFun hP (Val #y.Put')) ▸ rfl
  injection eV with eV
  injection eW with eW
  injection eP with eP
  have eV' := go.intoVal_inj eV
  have eW' := go.intoVal_inj eW
  have eP' := GoGlobalContext.intoVal_inj_bool eP
  cases x; cases y
  simp only at eV' eW' eP'
  subst eV' eW' eP'
  rfl

theorem inV_inj {x y : InF} (h : inV x = inV y) : x = y := by
  simp only [inV, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq,
    _root_.true_and] at h
  have := in_intoVal_inj h
  simp only [In.mk.injEq] at this
  obtain ⟨h1, h2, h3⟩ := this
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- `regDec` on a boxed input and a boxed bounded `Out`. -/
theorem regDec_box (x : HIn) (u f : Bool) (w : StrB) :
    regDec (inV x.1, outVal u f w.1) = some (x, decAns u f w) := by
  unfold regDec
  split
  · next h =>
    have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h)))
    obtain ⟨h1, h2⟩ := Prod.mk.inj hs
    have e1 := Subtype.ext (inV_inj h1)
    obtain ⟨e2, e3, e4⟩ := outVal_inj h2
    have e4' := Subtype.ext e4
    dsimp only
    rw [← e4', ← e3, ← e2, ← e1]
  · next hn => exact absurd ⟨x, u, f, w, rfl⟩ hn

end dec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [bvi : go.BasicIntoValInj]

local notation "kpkg" => pkg_id.github_com.hashicorp.raft.examples.hraftnet

theorem inV_inOf (x : HIn) : inV x.1 = interface.mkOk In.ty #(inOf x) := rfl

/-- **porcupine's model is the pending-writes model** of the far side's store `regR g` (remote's
`Check` premise). -/
theorem regS_pendDec (g : GName) :
    PendDec (regR (GF := GF) (Gg := hG.goose_globalGS) g) (regS (GF := GF)) :=
  .ofTotal (fun _ => rfl) {
  init := rfl
  ok s i o := by
    show (pM regB regDec).step s (inV i.1, outVal false o.1.1 o.1.2) = _
    rw [pM_step regB regDec s _ i _ (regDec_box i false o.1.1 ⟨o.1.2, o.2⟩)]
    rfl
  err s i := by
    show (pM regB regDec).step s (inV i.1, outVal true false []) = _
    rw [pM_step regB regDec s _ i _ (regDec_box i true false ⟨[], by simp⟩)]
    rfl
  ioOk_ok i o := BI.pure_intro ⟨⟨i, rfl⟩, false, o.1.1, ⟨o.1.2, o.2⟩, rfl⟩
  ioOk_err i := BI.pure_intro ⟨⟨i, rfl⟩, true, false, ⟨[], by simp⟩, rfl⟩
  noObs _ := rfl }

/-- **Distinct outputs have distinct bytes** (remote's `Check` premise). -/
theorem regR_encOut_inj (g : GName) (o o' : HOut)
    (h : (regR (GF := GF) (Gg := hG.goose_globalGS) g).encOut
        ((regR (GF := GF) (Gg := hG.goose_globalGS) g).ov o) =
      (regR (GF := GF) (Gg := hG.goose_globalGS) g).encOut
        ((regR (GF := GF) (Gg := hG.goose_globalGS) g).ov o')) :
    o = o' := by
  sorry -- hraft append: re-proved by its stage (append/HANDOFF.md)

/-- `Model()`: porcupine's model of the list of appends with pending appends (`regS`). -/
abbrev Model.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.Model)) (Val #()))
  {{ (m : github_com.anishathalye.porcupine.Model), RET #m; isModel (regS (GF := GF)) m }}

/-- `newGen(nc)` (`nc > 0`): a generator whose every call is a boxed input of the kit (`HIn`: a way
below 3; a put's value an 8-byte element, its way 0). Under the package's initialization. -/
abbrev newGen.spec : Prop :=
  ∀ nc : w64, 0 < uint.Z nc →
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.newGen)) (Val #nc))
  {{ (f : GoFunc), RET #f; EtcdGrove.lintest.genSpec (GF := GF) f
      (fun x => iprop(∃ i : HIn, ⌜x = inV i.1⌝)) }}

end proof

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
