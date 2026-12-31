/-
klog's arguments (`klog.argsOk`, `Spec/k8s_io/klog/v2/Args.lean`) as `fmt.Fprintf` takes them: the `[]string`s the caller
owns are lent for the call (Perennial's `fmt.argsOkB`, `fmt.bytesOwn`), and come back. 2026-12-28.
-/
module

public import Spec.k8s_io.klog.v2.Args
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std Iris.ProofMode

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- The type of the arguments lent. -/
abbrev klog.strsTy : go.GoType := go.GoType.SliceType go.string

/-- What `fmt` formats without reading memory (`fmt.argOkAtBase`) is not a `[]string`. -/
theorem klog.base_not_strs {d : fmt.Directive} {a : GoInterface} :
    fmt.argOkAtBase (GF := GF) fmt.methodVerbs d a ⊢ ⌜∀ v : val, a ≠ interface.mkOk klog.strsTy v⌝ := by
  have hint : ¬ _root_.Perennial.fmt.IsIntType klog.strsTy := by
    unfold _root_.Perennial.fmt.IsIntType klog.strsTy; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint,
      go.uint64, go.uint32, go.uint16, go.uint8]
  have hu : underlying klog.strsTy = klog.strsTy := _root_.Perennial.fmt.underlying_SliceType _
  have hwf : ∀ v : val, ¬ _root_.Perennial.fmt.ArgWf ⟨klog.strsTy, v⟩ := by
    rintro v ⟨-, -, h | h | ⟨h, -⟩⟩
    · unfold _root_.Perennial.fmt.IsBasicType at h
      rcases h with h | h | h | h | h | h
      · simp [klog.strsTy, go.string] at h
      · simp [klog.strsTy, go.bool] at h
      · exact hint h
      · simp [klog.strsTy, go.uintptr] at h
      · simp [klog.strsTy, go.float32] at h
      · simp [klog.strsTy, go.float64] at h
    · rcases h with h | ⟨h, -⟩
      · exact hint h
      · exact hint (hu ▸ h)
    · rcases h with h | ⟨-, h, -⟩
      · simp [klog.strsTy, go.string] at h
      · have h' : klog.strsTy = go.string := hu ▸ h
        simp [klog.strsTy, go.string] at h'
  have hm : ∀ m, methodSet klog.strsTy !! m = none := fun m => _root_.Perennial.fmt.methodSet_SliceType _ m
  cases a with
  | nil => iintro -; ipureintro; intro v h; cases h
  | ok ii =>
    unfold fmt.argOkAtBase _root_.Perennial.fmt.argOk
    iintro (%h | %h | ⟨-, (%h | ⟨-, %h⟩ | ⟨-, %h⟩)⟩)
    all_goals (ipureintro; intro v hv; cases hv)
    · exact hwf v h
    · exact hint (hu ▸ h.2.1)
    · exact hwf v h
    · have h2 := h.2; rw [hm] at h2; cases h2
    · have h2 := h.2.2.1; rw [hm] at h2; cases h2

theorem klog.argsOkAtB_congr {B B' : GoInterface → Option _root_.Perennial.fmt.Lent} (mv : List w8)
    (ds : List fmt.Directive) (xs : List GoInterface) (h : ∀ y ∈ xs, B y = B' y) :
    _root_.Perennial.fmt.argsOkAtB (GF := GF) B mv ds xs ⊢ _root_.Perennial.fmt.argsOkAtB B' mv ds xs := by
  induction xs generalizing ds with
  | nil => cases ds <;> (unfold _root_.Perennial.fmt.argsOkAtB; exact .rfl)
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ih' := fun ds => ih ds fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases ds <;>
      (unfold _root_.Perennial.fmt.argsOkAtB _root_.Perennial.fmt.argOkAtB
       rw [hx]
       iintro ⟨Hx, Hxs⟩
       isplitl [Hx]
       · iexact Hx
       · iapply ih'; iexact Hxs)

theorem klog.bytesOwn_congr {B B' : GoInterface → Option _root_.Perennial.fmt.Lent} (dq : DFrac)
    (xs : List GoInterface) (h : ∀ y ∈ xs, B y = B' y) :
    _root_.Perennial.fmt.bytesOwn (GF := GF) dq B xs ⊢ _root_.Perennial.fmt.bytesOwn dq B' xs := by
  unfold _root_.Perennial.fmt.bytesOwn
  exact BigSepL.bigSepL_mono fun {k x} hk => by
    unfold _root_.Perennial.fmt.bytesArgOwn; rw [h x (List.mem_of_getElem? hk)]

theorem klog.bytesOwn_cons (B : GoInterface → Option _root_.Perennial.fmt.Lent) (dq : DFrac) (x : GoInterface)
    (xs : List GoInterface) : _root_.Perennial.fmt.bytesOwn (GF := GF) dq B (x :: xs) ⊣⊢
      _root_.Perennial.fmt.bytesArgOwn dq B x ∗ _root_.Perennial.fmt.bytesOwn dq B xs := by
  unfold _root_.Perennial.fmt.bytesOwn; exact BigSepL.bigSepL_cons

/-- `B` lends exactly the `[]string`s of `xs`, and lends nothing that is not a `[]string`. -/
def klog.lends (B : GoInterface → Option _root_.Perennial.fmt.Lent) (xs : List GoInterface) : Prop :=
  (∀ y, B y ≠ none → ∃ (v : val) (ss : List GoString), y = interface.mkOk klog.strsTy v ∧ B y = some (.strings ss)) ∧
  ∀ y ∈ xs, (∃ v : val, y = interface.mkOk klog.strsTy v) → B y ≠ none

instance klog.argOkAtBase_persistent (mv : List w8) (d : fmt.Directive) (x : GoInterface) :
    Persistent (fmt.argOkAtBase (GF := GF) mv d x) := by
  cases x <;> unfold fmt.argOkAtBase <;> infer_instance

/-- One more argument, `R` standing for the rest's `klog.argsOkAt` and `ok` for its `fmt.argsOkAtB`. -/
theorem klog.lend_cons (d : fmt.Directive) (x : GoInterface) (xs : List GoInterface) (R : IProp GF)
    (ok : (GoInterface → Option _root_.Perennial.fmt.Lent) → IProp GF)
    (hok : ∀ B B', (∀ y ∈ xs, B y = B' y) → ok B ⊢ ok B') :
    klog.argOkAt (GF := GF) d x ∗ (∃ B, ⌜klog.lends B xs⌝ ∗ ok B ∗ _root_.Perennial.fmt.bytesOwn (DFrac.own 1) B xs ∗
        (_root_.Perennial.fmt.bytesOwn (DFrac.own 1) B xs -∗ R)) ⊢
      ∃ B, ⌜klog.lends B (x :: xs)⌝ ∗ (_root_.Perennial.fmt.argOkAtB B _root_.Perennial.fmt.methodVerbs d x ∗ ok B) ∗
        _root_.Perennial.fmt.bytesOwn (DFrac.own 1) B (x :: xs) ∗
        (_root_.Perennial.fmt.bytesOwn (DFrac.own 1) B (x :: xs) -∗ klog.argOkAt d x ∗ R) := by
  classical
  iintro ⟨Hx, %B, %hB, Hok, Hown, Hback⟩
  iunfold klog.argOkAt at Hx
  icases Hx with (#Hx | Hx)
  · -- an argument `fmt` formats without reading memory: nothing to lend
    ihave #Hx' : (_root_.Perennial.fmt.argOkAt _root_.Perennial.fmt.methodVerbs d x : IProp GF) $$ [Hx]
    · iapply fmt.argOkAt_of_base $$ Hx
    ihave %hn := klog.base_not_strs $$ Hx
    have hxn : B x = none := Classical.byContradiction fun h => by
      obtain ⟨v, ss, hv, -⟩ := hB.1 x h
      exact hn v hv
    iexists B
    isplitr
    · ipureintro
      refine ⟨hB.1, fun y hy hv => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨v, hv⟩ := hv; exact absurd hv (hn v)
      · exact hB.2 y hy hv
    iframe Hok
    isplitr
    · unfold _root_.Perennial.fmt.argOkAtB; ileft; iexact Hx'
    isplitl [Hown]
    · iapply (klog.bytesOwn_cons _ _ _ _).2
      iframe Hown
      unfold _root_.Perennial.fmt.bytesArgOwn; rw [hxn]; iempintro
    iintro Hown
    icases (klog.bytesOwn_cons _ _ _ _).1 $$ Hown with ⟨-, Hown⟩
    isplitr
    · unfold klog.argOkAt; ileft; iexact Hx
    · iapply Hback $$ Hown
  · iunfold klog.strSliceArg at Hx
    icases Hx with ⟨%sl, %ss, %hx, Hsl⟩
    by_cases hm : x ∈ xs
    · -- the same `[]string` twice: the elements agree
      obtain ⟨v, ss', hv, hss⟩ := hB.1 x (hB.2 x hm ⟨_, hx⟩)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
      icases _root_.Perennial.fmt.bytesOwn_lookup_acc hk $$ Hown with ⟨Hx', Hcl⟩
      icases (_root_.Perennial.fmt.bytesArgOwn_strings (dq := DFrac.own 1) hss).1 $$ Hx' with ⟨%ii, %sl', %hp, Hsl'⟩
      have hsl : sl' = sl := by
        obtain ⟨h1, -, h3⟩ := hp
        rw [hx] at h1; cases h1
        exact (go.intoVal_inj h3).symm
      subst hsl
      ihave %he := ownSlice_agree sl' (DFrac.own 1) (DFrac.own 1) ss ss' $$ Hsl Hsl'
      subst he
      iexists B
      isplitr
      · ipureintro
        refine ⟨hB.1, fun y hy hy2 => ?_⟩
        rcases List.mem_cons.mp hy with hyx | hy
        · rw [hyx]; exact hB.2 x hm ⟨_, hx⟩
        · exact hB.2 y hy hy2
      iframe Hok
      isplitr
      · unfold _root_.Perennial.fmt.argOkAtB; iright; ipureintro; rw [hss]; rfl
      isplitl [Hsl Hsl' Hcl]
      · iapply (klog.bytesOwn_cons _ _ _ _).2
        isplitl [Hsl]
        · iapply (_root_.Perennial.fmt.bytesArgOwn_strings (dq := DFrac.own 1) hss).2
          iexists ii, sl'; iframe Hsl; ipureintro; exact hp
        iapply Hcl
        iapply (_root_.Perennial.fmt.bytesArgOwn_strings (dq := DFrac.own 1) hss).2
        iexists ii, sl'; iframe Hsl'; ipureintro; exact hp
      iintro Hown
      icases (klog.bytesOwn_cons _ _ _ _).1 $$ Hown with ⟨Hx, Hown⟩
      isplitl [Hx]
      · icases (_root_.Perennial.fmt.bytesArgOwn_strings (dq := DFrac.own 1) hss).1 $$ Hx with ⟨%ii2, %sl2, %hp2, Hsl⟩
        unfold klog.argOkAt klog.strSliceArg
        iright; iexists sl2, ss; iframe Hsl
        ipureintro; obtain ⟨h1, h2, h3⟩ := hp2; rw [h1]; cases ii2; simp only at h2 h3; subst h2 h3; rfl
      · iapply Hback $$ Hown
    · -- a `[]string` not met before
      let B' : GoInterface → Option _root_.Perennial.fmt.Lent := fun y => if y = x then some (.strings ss) else B y
      have hx' : B' x = some (.strings ss) := ite_eq_left rfl
      have hB' : ∀ y ∈ xs, B y = B' y := fun y hy => by
        have h : y ≠ x := fun e => hm (e ▸ hy)
        simp [B', h]
      iexists B'
      isplitr
      · ipureintro
        refine ⟨fun y hy => ?_, fun y hy hv => ?_⟩
        · by_cases h : y = x
          · subst h; exact ⟨_, ss, hx, hx'⟩
          · have h2 : B' y = B y := ite_eq_right h
            rw [h2] at hy ⊢; exact hB.1 y hy
        · rcases List.mem_cons.mp hy with rfl | hy
          · rw [hx']; simp
          · rw [← hB' y hy]; exact hB.2 y hy hv
      isplitl [Hok]
      · isplitr
        · unfold _root_.Perennial.fmt.argOkAtB; iright; ipureintro; rw [hx']; rfl
        · iapply hok B B' hB'; iexact Hok
      isplitl [Hsl Hown]
      · iapply (klog.bytesOwn_cons _ _ _ _).2
        isplitl [Hsl]
        · iapply (_root_.Perennial.fmt.bytesArgOwn_strings (dq := DFrac.own 1) hx').2
          iexists ⟨klog.strsTy, #sl⟩, sl; iframe Hsl; ipureintro; exact ⟨hx, rfl, rfl⟩
        · iapply klog.bytesOwn_congr (DFrac.own 1) xs hB'; iexact Hown
      iintro Hown
      icases (klog.bytesOwn_cons _ _ _ _).1 $$ Hown with ⟨Hx, Hown⟩
      isplitl [Hx]
      · icases (_root_.Perennial.fmt.bytesArgOwn_strings (dq := DFrac.own 1) hx').1 $$ Hx with ⟨%ii2, %sl2, %hp2, Hsl⟩
        unfold klog.argOkAt klog.strSliceArg
        iright; iexists sl2, ss; iframe Hsl
        ipureintro; obtain ⟨h1, h2, h3⟩ := hp2; rw [h1]; cases ii2; simp only at h2 h3; subst h2 h3; rfl
      · iapply Hback
        iapply klog.bytesOwn_congr (DFrac.own 1) xs (fun y hy => (hB' y hy).symm); iexact Hown

/-- The arguments of a call, with what is lent of them: the `[]string`s owned (`B` names their elements). -/
theorem klog.argsOkAt_lend (ds : List fmt.Directive) (xs : List GoInterface) :
    klog.argsOkAt (GF := GF) ds xs ⊢ ∃ B : GoInterface → Option _root_.Perennial.fmt.Lent, ⌜klog.lends B xs⌝ ∗
      _root_.Perennial.fmt.argsOkAtB B _root_.Perennial.fmt.methodVerbs ds xs ∗
      _root_.Perennial.fmt.bytesOwn (DFrac.own 1) B xs ∗
      (_root_.Perennial.fmt.bytesOwn (DFrac.own 1) B xs -∗ klog.argsOkAt ds xs) := by
  induction xs generalizing ds with
  | nil =>
    iintro -
    iexists fun _ => none
    isplitr
    · ipureintro; exact ⟨fun y h => absurd rfl h, fun y h => absurd h List.not_mem_nil⟩
    isplitr
    · cases ds <;> (unfold _root_.Perennial.fmt.argsOkAtB; itrivial)
    isplitr
    · iapply _root_.Perennial.fmt.bytesOwn_none
    iintro -
    cases ds <;> (unfold klog.argsOkAt; itrivial)
  | cons x xs ih =>
    cases ds with
    | nil =>
      unfold klog.argsOkAt _root_.Perennial.fmt.argsOkAtB
      iintro ⟨Hx, Hxs⟩
      iapply klog.lend_cons _ x xs _ _ (fun B B' h => klog.argsOkAtB_congr _ [] xs h)
      iframe Hx
      iapply ih; iexact Hxs
    | cons d ds =>
      unfold klog.argsOkAt _root_.Perennial.fmt.argsOkAtB
      iintro ⟨Hx, Hxs⟩
      iapply klog.lend_cons d x xs _ _ (fun B B' h => klog.argsOkAtB_congr _ ds xs h)
      iframe Hx
      iapply ih; iexact Hxs

theorem klog.argsOk_lend (f : GoString) (xs : List GoInterface) :
    klog.argsOk (GF := GF) f xs ⊢ ∃ B : GoInterface → Option _root_.Perennial.fmt.Lent,
      _root_.Perennial.fmt.argsOkB B _root_.Perennial.fmt.methodVerbs f xs ∗
      _root_.Perennial.fmt.bytesOwn (DFrac.own 1) B xs ∗
      (_root_.Perennial.fmt.bytesOwn (DFrac.own 1) B xs -∗ klog.argsOk f xs) := by
  unfold klog.argsOk _root_.Perennial.fmt.argsOkB
  iintro ⟨%ds, %hds, H⟩
  icases klog.argsOkAt_lend ds xs $$ H with ⟨%B, -, Hok, Hown, Hback⟩
  iexists B
  iframe Hown
  isplitl [Hok]
  · iright; iexists ds
    isplitr
    · ipureintro; exact hds
    iexact Hok
  iintro Hown
  iexists ds
  isplitr
  · ipureintro; exact hds
  iapply Hback $$ Hown

end lend

end EtcdGrove
end Perennial
