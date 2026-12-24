/-
**A flag set known by its bindings** (real start-up, 2026-12-24; Lean-first, no Rocq counterpart).

A program that registers many flags one after the other (`embed.Config.AddFlags`, `etcdmain.newConfig`) and then
finds them by name needs, of the state of its `FlagSet`, the names with the value each is bound to; not the usage
texts, nor the texts of the defaults (a duration's is not known). `flagsBound f bs ws` is `ownFlagSet` with the state
known so far: the flags registered are `bs` (name and `flag.Value`, in order), those set `ws`, no argument is left.

`wp_<kind>Var_bound`: the registrations over a list `B` of all the bindings to come, of which the first `n` are
made: each takes `B.take n` to `B.take (n + 1)`, and gives back what it borrows (`R`, whatever lends the variable's
cell), since every flag of such a program has its variable's current value as its default.
-/
module

public import Proof.flag.Values
public import Spec.flag.FlagSet__Var
public import Spec.flag.FlagSet__StringVar
public import Spec.flag.FlagSet__BoolVar
public import Spec.flag.FlagSet__IntVar
public import Spec.flag.FlagSet__Int64Var
public import Spec.flag.FlagSet__UintVar
public import Spec.flag.FlagSet__Uint64Var
public import Spec.flag.FlagSet__DurationVar

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

namespace flag

/-- The name of each flag and the value it is bound to. -/
abbrev Bindings [GooseExts] := List (GoString × GoInterface)

/-- The names are distinct and accepted by `Var`. -/
def bindingsOk (ns : List GoString) : Prop := ns.Nodup ∧ ∀ n ∈ ns, nameOk n

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The flag set `f` has the flags `bs`, of which `ws` were set** (exclusive; see the file header). -/
def flagsBound (f : Loc) (bs : Bindings) (ws : List GoString) : IProp GF :=
  iprop(∃ st : FlagSetSt, ownFlagSet f st ∗
    ⌜st.flags.map (fun fl => (fl.Name', fl.Value')) = bs ∧ st.wasSet = ws ∧ st.args = []⌝)

theorem flagsBound_new (f : Loc) : ownFlagSet (GF := GF) f {} ⊢ flagsBound f [] [] := by
  unfold flagsBound
  iintro H
  iexists _
  iframe H
  ipureintro; exact ⟨rfl, rfl, rfl⟩

/-- A name bound is found among the flags. -/
theorem flagsBound_mem {st : FlagSetSt} {bs : Bindings} (h : st.flags.map (fun fl => (fl.Name', fl.Value')) = bs)
    {n : GoString} {v : GoInterface} (hm : (n, v) ∈ bs) : ∃ fl ∈ st.flags, fl.Name' = n ∧ fl.Value' = v := by
  rw [← h, List.mem_map] at hm
  obtain ⟨fl, hf, he⟩ := hm
  exact ⟨fl, hf, congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem flagsBound_names {st : FlagSetSt} {bs : Bindings} (h : st.flags.map (fun fl => (fl.Name', fl.Value')) = bs) :
    st.flags.map (·.Name') = bs.map Prod.fst := by
  rw [← h, List.map_map]; rfl

end defs

/-- The next of the bindings to come is accepted, and not registered yet. -/
theorem bindings_fresh [GooseExts] {B : Bindings} (hB : bindingsOk (B.map Prod.fst)) {n : Nat} {b : GoString × GoInterface}
    (hn : B[n]? = some b) : nameOk b.1 ∧ b.1 ∉ (B.take n).map Prod.fst := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hn
  refine ⟨hB.2 _ (List.mem_map_of_mem (he ▸ List.getElem_mem hl)), fun hm => ?_⟩
  obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.1 hx
  have hin : i < n := by rw [List.length_take] at hi; omega
  have h1 := List.pairwise_iff_getElem.1 hB.1 i n (by rw [List.length_map]; omega) (by rw [List.length_map]; exact hl) hin
  apply h1
  rw [List.getElem_map, List.getElem_map, he, ← hxe, ← hxi, List.getElem_take]

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem flagsBound_add (f : Loc) (st : FlagSetSt) (B : Bindings) (n : Nat) (ws : List GoString)
    (name usage t : GoString) (v : GoInterface) (hn : B[n]? = some (name, v))
    (h : st.flags.map (fun fl => (fl.Name', fl.Value')) = B.take n ∧ st.wasSet = ws ∧ st.args = []) :
    ownFlagSet (GF := GF) f (st.add ⟨name, usage, v, t⟩) ⊢ flagsBound f (B.take (n + 1)) ws := by
  unfold flagsBound
  iintro H
  iexists _
  iframe H
  ipureintro
  refine ⟨?_, h.2.1, h.2.2⟩
  rw [List.take_add_one, hn, ← h.1]
  simp [FlagSetSt.add]

/-- `Var` of the next binding. -/
theorem wp_Var_bound (h : flag.FlagSet.Var.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (value : GoInterface)
    (name usage text : GoString) (P : IProp GF) (hn : B[n]? = some (name, value)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ isFlagValue value ∗
        valueString value text P ∗ P }}
      (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Var")) (Val #value)) (Val #name)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ P }} := by
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, #Hv, #Ht, HP⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  iapply (h f st value name usage text P h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf HP]
  · iframe Hf HP; iframe #
  inext
  iintro ⟨Hf, HP⟩
  iapply HΦ
  iframe HP
  ihave Hf := flagsBound_add f st B n ws name usage text value hn hst $$ Hf
  unfold flagsBound
  iexact Hf

/-- `StringVar` of the next binding, whose default is the variable's value. -/
theorem wp_StringVar_bound (h : flag.FlagSet.StringVar.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (p : Loc) (name usage : GoString)
    (v v0 : GoString) (R : IProp GF) (hn : B[n]? = some (name, ptrValue _root_.Perennial.flag.stringValue.ty p)) (hv : v = v0)
    (hR : R ⊢ (p ↦ v0 : IProp GF) ∗ ((p ↦ v0 : IProp GF) -∗ R)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ R }}
      (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"StringVar")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ R }} := by
  subst hv
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, HR⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  icases hR $$ HR with ⟨Hp, HR⟩
  iapply (h f st p name v v usage h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf Hp]
  · iframe Hf Hp; iexact Hpkg
  inext
  iintro ⟨Hf, Hp⟩
  iapply HΦ
  isplitl [Hf]
  · ihave Hf := flagsBound_add f st B n ws name usage _ _ hn hst $$ Hf
    unfold flagsBound
    iexact Hf
  · iapply HR $$ Hp

/-- `BoolVar` of the next binding, whose default is the variable's value. -/
theorem wp_BoolVar_bound (h : flag.FlagSet.BoolVar.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (p : Loc) (name usage : GoString)
    (v v0 : Bool) (R : IProp GF) (hn : B[n]? = some (name, ptrValue _root_.Perennial.flag.boolValue.ty p)) (hv : v = v0)
    (hR : R ⊢ (p ↦ v0 : IProp GF) ∗ ((p ↦ v0 : IProp GF) -∗ R)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ R }}
      (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"BoolVar")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ R }} := by
  subst hv
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, HR⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  icases hR $$ HR with ⟨Hp, HR⟩
  iapply (h f st p name v v usage h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf Hp]
  · iframe Hf Hp; iexact Hpkg
  inext
  iintro ⟨Hf, Hp⟩
  iapply HΦ
  isplitl [Hf]
  · ihave Hf := flagsBound_add f st B n ws name usage _ _ hn hst $$ Hf
    unfold flagsBound
    iexact Hf
  · iapply HR $$ Hp

/-- `IntVar` of the next binding, whose default is the variable's value. -/
theorem wp_IntVar_bound (h : flag.FlagSet.IntVar.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (p : Loc) (name usage : GoString)
    (v v0 : w64) (R : IProp GF) (hn : B[n]? = some (name, ptrValue _root_.Perennial.flag.intValue.ty p)) (hv : v = v0)
    (hR : R ⊢ (p ↦ v0 : IProp GF) ∗ ((p ↦ v0 : IProp GF) -∗ R)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ R }}
      (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"IntVar")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ R }} := by
  subst hv
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, HR⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  icases hR $$ HR with ⟨Hp, HR⟩
  iapply (h f st p name v v usage h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf Hp]
  · iframe Hf Hp; iexact Hpkg
  inext
  iintro ⟨Hf, Hp⟩
  iapply HΦ
  isplitl [Hf]
  · ihave Hf := flagsBound_add f st B n ws name usage _ _ hn hst $$ Hf
    unfold flagsBound
    iexact Hf
  · iapply HR $$ Hp

/-- `Int64Var` of the next binding, whose default is the variable's value. -/
theorem wp_Int64Var_bound (h : flag.FlagSet.Int64Var.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (p : Loc) (name usage : GoString)
    (v v0 : w64) (R : IProp GF) (hn : B[n]? = some (name, ptrValue _root_.Perennial.flag.int64Value.ty p)) (hv : v = v0)
    (hR : R ⊢ (p ↦ v0 : IProp GF) ∗ ((p ↦ v0 : IProp GF) -∗ R)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ R }}
      (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Int64Var")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ R }} := by
  subst hv
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, HR⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  icases hR $$ HR with ⟨Hp, HR⟩
  iapply (h f st p name v v usage h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf Hp]
  · iframe Hf Hp; iexact Hpkg
  inext
  iintro ⟨Hf, Hp⟩
  iapply HΦ
  isplitl [Hf]
  · ihave Hf := flagsBound_add f st B n ws name usage _ _ hn hst $$ Hf
    unfold flagsBound
    iexact Hf
  · iapply HR $$ Hp

/-- `UintVar` of the next binding, whose default is the variable's value. -/
theorem wp_UintVar_bound (h : flag.FlagSet.UintVar.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (p : Loc) (name usage : GoString)
    (v v0 : w64) (R : IProp GF) (hn : B[n]? = some (name, ptrValue _root_.Perennial.flag.uintValue.ty p)) (hv : v = v0)
    (hR : R ⊢ (p ↦ v0 : IProp GF) ∗ ((p ↦ v0 : IProp GF) -∗ R)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ R }}
      (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"UintVar")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ R }} := by
  subst hv
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, HR⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  icases hR $$ HR with ⟨Hp, HR⟩
  iapply (h f st p name v v usage h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf Hp]
  · iframe Hf Hp; iexact Hpkg
  inext
  iintro ⟨Hf, Hp⟩
  iapply HΦ
  isplitl [Hf]
  · ihave Hf := flagsBound_add f st B n ws name usage _ _ hn hst $$ Hf
    unfold flagsBound
    iexact Hf
  · iapply HR $$ Hp

/-- `Uint64Var` of the next binding, whose default is the variable's value. -/
theorem wp_Uint64Var_bound (h : flag.FlagSet.Uint64Var.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (p : Loc) (name usage : GoString)
    (v v0 : w64) (R : IProp GF) (hn : B[n]? = some (name, ptrValue _root_.Perennial.flag.uint64Value.ty p)) (hv : v = v0)
    (hR : R ⊢ (p ↦ v0 : IProp GF) ∗ ((p ↦ v0 : IProp GF) -∗ R)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ R }}
      (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Uint64Var")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ R }} := by
  subst hv
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, HR⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  icases hR $$ HR with ⟨Hp, HR⟩
  iapply (h f st p name v v usage h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf Hp]
  · iframe Hf Hp; iexact Hpkg
  inext
  iintro ⟨Hf, Hp⟩
  iapply HΦ
  isplitl [Hf]
  · ihave Hf := flagsBound_add f st B n ws name usage _ _ hn hst $$ Hf
    unfold flagsBound
    iexact Hf
  · iapply HR $$ Hp

/-- `DurationVar` of the next binding, whose default is the variable's value. -/
theorem wp_DurationVar_bound (h : flag.FlagSet.DurationVar.spec (GF := GF) (hG := hG)) (B : Bindings)
    (hB : bindingsOk (B.map Prod.fst)) (f : Loc) (n : Nat) (ws : List GoString) (p : Loc) (name usage : GoString)
    (v v0 : _root_.Perennial.time.Duration) (R : IProp GF) (hn : B[n]? = some (name, ptrValue _root_.Perennial.flag.durationValue.ty p)) (hv : v = v0)
    (hR : R ⊢ (p ↦ v0 : IProp GF) ∗ ((p ↦ v0 : IProp GF) -∗ R)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flagsBound f (B.take n) ws ∗ R }}
      (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"DurationVar")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
    {{ RET #(); flagsBound f (B.take (n + 1)) ws ∗ R }} := by
  subst hv
  obtain ⟨h1, h2⟩ := bindings_fresh hB hn
  iintro %Φ ⟨#Hpkg, Hf, HR⟩ HΦ
  unfold flagsBound
  icases Hf with ⟨%st, Hf, %hst⟩
  icases hR $$ HR with ⟨Hp, HR⟩
  iapply (h f st p name v v usage h1 (by rw [flagsBound_names hst.1]; exact h2)) $$ [Hf Hp]
  · iframe Hf Hp; iexact Hpkg
  inext
  iintro %t ⟨Hf, Hp⟩
  iapply HΦ
  isplitl [Hf]
  · ihave Hf := flagsBound_add f st B n ws name usage _ _ hn hst $$ Hf
    unfold flagsBound
    iexact Hf
  · iapply HR $$ Hp

end steps

end flag

end EtcdGrove
end Perennial
