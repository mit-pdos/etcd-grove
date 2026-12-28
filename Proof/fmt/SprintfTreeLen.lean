/-
**`Sprintf("%+v", x)` of a value printed by reflection**, its result shorter than the address space (from
`fmt.SprintfLen.spec`, a hypothesis), and a slice of strings as a value `fmt` prints. For `membership.RaftCluster.String`,
which joins its members' texts. Lean-first (2026-12-28; no Rocq counterpart).
-/
module

public import Perennial.Proof.fmt.Results
public import Spec.fmt.SprintfLen
public import Perennial.Golang.Theory.TypeSet

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace fmt

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [fmt_sem : fmt.Assumptions]

/-- `Sprintf("%+v", x)` of a value of the type `T` that `fmt` prints by reflection as some tree: some string,
shorter than `maxAddr`. `R` is what the printing reads. -/
theorem wp_Sprintf_plusv_len
    (hSprintf : EtcdGrove.fmt.SprintfLen.spec (GF := GF) (hG := hG)) {T : go.GoType} (X : GoVal (GF := GF) T) (t : Tree)
    (R : IProp GF) (sl : GoSlice) (dq : DFrac) (hT : NoMethodType T)
    (hi : go.isInterfaceType (_root_.Perennial.underlying T) = false) (hat : t.At 0)
    (h : HoldsTree (W64 0) T X t R) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦*{dq} [interface.mkOk T #X.x] ∗ R }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(go!"%+v"))) (Val #sl))
    {{ (s : GoString), RET #s; ⌜(s.length : Int) < maxAddr⌝ ∗ sl ↦*{dq} [interface.mkOk T #X.x] ∗ R }} := by
  iintro %Φ ⟨#Hpkg, Hsl, HR⟩ HΦ
  iapply (hSprintf (go!"%+v") [.plusv] sl [interface.mkOk T #X.x] [.tree t ⟨GF, R⟩] dq (by rfl)
    (.plusv _ _ _ rfl .nil)) $$ [Hsl HR]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply BigSepL2.bigSepL2_singleton.2
    unfold isArg
    iexists T, X, R
    iframe HR
    ipureintro
    exact ⟨rfl, hT, hi, hat, h, rfl⟩
  inext
  iintro %s ⟨Hsl, Ha, %hout⟩
  iapply HΦ
  isplitr
  · ipureintro; exact hout.2
  iframe Hsl
  ihave Ha := BigSepL2.bigSepL2_singleton.1 $$ Ha
  iunfold isArg at Ha
  icases Ha with ⟨%T', %X', %R', %Ha, HR⟩
  obtain rfl : R = R' := by have := Ha.2.2.2.2.2; cases this; rfl
  iexact HR

/-- A `[]string` is printed element by element; the printing reads its cells. -/
theorem holds_strings (s : GoSlice) (dq : DFrac) (xs : List GoString) :
    ∃ R, (R ⊣⊢ s ↦*{dq} xs) ∧ HoldsTree (GF := GF) (W64 0) (go.SliceType go.string) ⟨GoSlice, s⟩
      (.slice (xs.map .str)) R := by
  haveI : go.NotLayoutModelled go.string := ⟨by decide⟩
  haveI : go.NotLayoutModelled (go.SliceType go.string) := ⟨rfl⟩
  have hstr : NoFormatMethods go.string := ⟨by go_type_set, by go_type_set, by go_type_set⟩
  have hslice : NoFormatMethods (go.SliceType go.string) :=
    ⟨by go_type_set, by go_type_set, by go_type_set⟩
  let es (xs : List GoString) : List (ElemTree (GF := GF) GoString) :=
    xs.map fun x => ⟨x, .str x, iprop(emp)⟩
  have hes : ∀ xs, (iprop([∗list] e ∈ es xs, e.R) : IProp GF) ⊣⊢ emp := by
    intro xs
    induction xs with
    | nil => exact BigSepL.bigSepL_nil
    | cons x xs ih => exact BigSepL.bigSepL_cons.trans (emp_sep.trans ih)
  have h := HoldsTree.slice (GF := GF) (S := go.SliceType go.string) (E := go.string) s dq (es xs)
    hslice (by
      intro e he
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
      exact HoldsTree.str _ fun _ => hstr)
  have h1 : (es xs).map (·.tree) = xs.map .str := by simp [es, List.map_map, Function.comp_def]
  have h2 : (es xs).map (·.elem) = xs := by simp [es, List.map_map, Function.comp_def]
  rw [h1, h2] at h
  exact ⟨_, (sep_congr_right (hes xs)).trans sep_emp, h⟩

end

end fmt

end Perennial
