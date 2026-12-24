/-
zapcore's sampler, which `zap.Config.Build` wraps around the core (`Config.Sampling`), keeps the core
contract (p2-su-zap, 2026-12-24): it drops some entries and passes the others to the core. Its counters are
atomics in one invariant, whose values no property depends on.
-/
module

public import Spec.go_uber_org.zap.zapcore.NewSamplerWithOptionsOk
public import Proof.go_uber_org.zap.zapcore.AddCore
public import Spec.go_uber_org.zap.zapcore.CoreWrites
public import Perennial.Spec.sync.atomic.Int64__Load
public import Perennial.Spec.sync.atomic.Int64__CompareAndSwap
public import Perennial.Spec.sync.atomic.Uint64__Add
public import Perennial.Spec.sync.atomic.Uint64__Store
public import Perennial.Spec.time.Time__UnixNano
public import Perennial.Proof.strings
public import Perennial.Spec.time.Duration__Nanoseconds

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

def zapcore.countersN : Namespace := nroot.@"zapcore.counters"

/-- The sampler's counters, shared (persistent): their values are arbitrary. -/
def zapcore.countersInv (cs : Loc) : IProp GF :=
  inv zapcore.countersN iprop(∃ a : zap.zapcore.counters, cs ↦ a)

instance zapcore.countersInv_persistent (cs : Loc) :
    Persistent (zapcore.countersInv (GF := GF) cs) := by
  unfold zapcore.countersInv; infer_instance

/-- Any counter can be opened for one atomic step. -/
theorem zapcore.countersInv_open (cs : Loc) (i j : Int) (hi : 0 ≤ i ∧ i < 7) (hj : 0 ≤ j ∧ j < 4096) :
    zapcore.countersInv (GF := GF) cs ⊢ |={⊤,∅}=> ∃ t : zap.zapcore.counter,
      (arrayIndexRef zap.zapcore.counter j (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs)) ↦ t ∗
      (∀ t' : zap.zapcore.counter, (arrayIndexRef zap.zapcore.counter j (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs)) ↦ t' ={∅,⊤}=∗ True) := by
  unfold zapcore.countersInv
  iintro #Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%a, Ha⟩
  obtain ⟨rows⟩ := a
  ihave %Hlen := array_len (GF := GF) (hG := hG) cs _ 7 rows $$ Ha
  have hil : i.toNat < rows.length := by omega
  icases array_acc (GF := GF) (hG := hG) cs i _ 7 ⟨rows⟩ rows[i.toNat] hi.1 (List.getElem?_eq_getElem hil) $$ Ha with ⟨Hr, Hback⟩
  generalize rows[i.toNat] = row
  obtain ⟨row⟩ := row
  ihave %Hlen2 := array_len (GF := GF) (hG := hG) _ _ 4096 row $$ Hr
  have hjl : j.toNat < row.length := by omega
  icases array_acc (GF := GF) (hG := hG) _ j _ 4096 ⟨row⟩ row[j.toNat] hj.1 (List.getElem?_eq_getElem hjl) $$ Hr with ⟨Ht, Hback2⟩
  imod fupd_mask_subseteq (E1 := ⊤ \ ↑zapcore.countersN) (E2 := ∅) (Std.LawfulSet.empty_subset) with Hm
  imodintro
  iexists _
  isplitl [Ht]
  · iexact Ht
  iintro %t' Ht
  ihave Hr := Hback2 $$ Ht
  ihave Ha := Hback $$ Hr
  imod Hm
  imod Hclose $$ [Ha] with _
  · iintro !>
    iexists _
    iexact Ha
  imodintro
  itrivial

theorem zapcore.counters_resetAt (cs : Loc) (i j : Int) (hi : 0 ≤ i ∧ i < 7) (hj : 0 ≤ j ∧ j < 4096) :
    zapcore.countersInv (GF := GF) cs ⊢ |={⊤,∅}=> ∃ v : w64,
      sync.atomic.ownInt64 (arrayIndexRef zap.zapcore.counter j
        (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs)).[zap.zapcore.counter, go!"resetAt"] (DFrac.own 1) v ∗
      (∀ v' : w64, sync.atomic.ownInt64 (arrayIndexRef zap.zapcore.counter j
        (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs)).[zap.zapcore.counter, go!"resetAt"] (DFrac.own 1) v'
        ={∅,⊤}=∗ True) := by
  iintro #Hinv
  imod zapcore.countersInv_open cs i j hi hj $$ Hinv with ⟨%c, Hc, Hcl⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hc
  iStructNamed Hc
  imodintro
  iexists c.resetAt'.v'
  rw [sync.atomic.ownInt64_unseal]; unfold sync.atomic.ownInt64Def
  isplitl [resetAt]
  · iexact resetAt
  iintro %v' H
  imod Hcl $$ %({ c with resetAt' := { c.resetAt' with v' := v' } } : zap.zapcore.counter) [H counter] with _
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  imodintro
  itrivial

theorem zapcore.counters_counter (cs : Loc) (i j : Int) (hi : 0 ≤ i ∧ i < 7) (hj : 0 ≤ j ∧ j < 4096) :
    zapcore.countersInv (GF := GF) cs ⊢ |={⊤,∅}=> ∃ v : w64,
      sync.atomic.ownUint64 (arrayIndexRef zap.zapcore.counter j
        (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs)).[zap.zapcore.counter, go!"counter"] (DFrac.own 1) v ∗
      (∀ v' : w64, sync.atomic.ownUint64 (arrayIndexRef zap.zapcore.counter j
        (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs)).[zap.zapcore.counter, go!"counter"] (DFrac.own 1) v'
        ={∅,⊤}=∗ True) := by
  iintro #Hinv
  imod zapcore.countersInv_open cs i j hi hj $$ Hinv with ⟨%c, Hc, Hcl⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hc
  iStructNamed Hc
  imodintro
  iexists c.counter'.v'
  rw [sync.atomic.ownUint64_unseal]; unfold sync.atomic.ownUint64Def
  isplitl [counter]
  · iexact counter
  iintro %v' H
  imod Hcl $$ %({ c with counter' := { c.counter' with v' := v' } } : zap.zapcore.counter) [H resetAt] with _
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  imodintro
  itrivial

theorem zapcore.false_ne_true : decide ((#false : val) = #true) = false :=
  decide_eq_false (fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide))

/-- `newCounters()` returns zero counters, shared from the start. -/
theorem zapcore.wp_newCounters :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore }}
      (App (Val (@! zap.zapcore.newCounters)) (Val #()))
    {{ (cs : Loc), RET #cs; zapcore.countersInv cs }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  imod inv_alloc zapcore.countersN ⊤ (iprop(∃ a : zap.zapcore.counters, «$r0_ptr» ↦ a)) $$ [«$r0»] with #Hinv
  · iintro !>
    iexists _
    iexact «$r0»
  imodintro
  iapply HΦ
  unfold zapcore.countersInv
  iexact Hinv

/-- `fnv32a(s)` returns some hash. -/
theorem zapcore.wp_fnv32a (s : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore }}
      (App (Val (@! zap.zapcore.fnv32a)) (Val #s))
    {{ (h : w32), RET #h; True }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (j : w64) (h : w32), "i" ∷ i_ptr ↦ j ∗ "hash" ∷ hash_ptr ↦ h ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j⌝ : IProp GF) $$ [i hash]
  · iexists _, _
    iframe
    ipureintro; decide
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  have hj1 : sint.Z (W64 (s.length : Int)) = s.length := by word
  by_cases hlt : sint.Z j < sint.Z (W64 (s.length : Int))
  · rw [decide_eq_true hlt]
    have hjl : sint.nat j < s.length := by word
    simp only [decide_true, ↓reduceIte]
    wp_auto
    simp only [Hj, List.getElem?_eq_getElem hjl, ↓reduceIte]
    wp_auto
    wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro; word
  · rw [decide_eq_false hlt]
    simp only [zapcore.false_ne_true, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    wp_auto
    iapply HΦ
    itrivial

/-- `cs.get(lvl, key)` at a level zap knows is one of the counters. -/
theorem zapcore.wp_counters_get (cs : Loc) (lvl : w8) (key : GoString)
    (hl : -1 ≤ sint.Z lvl ∧ sint.Z lvl ≤ 5) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore }}
      (App (App (Val (cs @!! go.GoType.PointerType zap.zapcore.counters.ty @!! go!"get")) (Val #lvl)) (Val #key))
    {{ (i j : Int), RET #(arrayIndexRef zap.zapcore.counter j (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs));
        ⌜(0 ≤ i ∧ i < 7) ∧ 0 ≤ j ∧ j < 4096⌝ }} := by
  wp_start
  wp_auto
  wp_apply zapcore.wp_fnv32a as %h -
  rw [ite_eq_left (by constructor <;> word)]
  wp_auto
  rw [ite_eq_left (by constructor <;> word)]
  wp_auto
  iapply HΦ
  ipureintro
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> word

/-- `c.IncCheckReset(t, tick)` on one of the sampler's counters returns some count. -/
theorem zapcore.wp_IncCheckReset
    (wp_Load : sync.atomic.Int64.Load.spec (GF := GF) (hG := hG))
    (wp_CAS : sync.atomic.Int64.CompareAndSwap.spec (GF := GF) (hG := hG))
    (wp_Add : sync.atomic.Uint64.Add.spec (GF := GF) (hG := hG))
    (wp_Store : sync.atomic.Uint64.Store.spec (GF := GF) (hG := hG))
    (wp_UnixNano : time.Time.UnixNano.spec (GF := GF) (hG := hG))
    (wp_Nanoseconds : time.Duration.Nanoseconds.spec (GF := GF) (hG := hG))
    (cs : Loc) (i j : Int) (hi : 0 ≤ i ∧ i < 7) (hj : 0 ≤ j ∧ j < 4096)
    (t : time.Time) (tick : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ zapcore.countersInv cs }}
      (App (App (Val ((arrayIndexRef zap.zapcore.counter j (arrayIndexRef (GoArray zap.zapcore.counter 4096) i cs))
        @!! go.GoType.PointerType zap.zapcore.counter.ty @!! go!"IncCheckReset")) (Val #t)) (Val #tick))
    {{ (n : w64), RET #n; True }} := by
  wp_start as #Hinv
  wp_auto
  wp_apply wp_UnixNano as %tn -
  -- `c.resetAt.Load()`
  wp_apply_core wp_Load _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  imod zapcore.counters_resetAt cs i j hi hj $$ Hinv with ⟨%r, Hr, Hcl⟩
  imodintro
  inext
  iexists r
  iframe Hr
  iintro Hr
  imod Hcl $$ Hr with -
  imodintro
  wp_auto
  wp_if_destruct
  · wp_apply_core wp_Add _ (W64 1) $$ [] [-]
    · iPkgInit
    imod zapcore.counters_counter cs i j hi hj $$ Hinv with ⟨%o, Ho, Hcl⟩
    imodintro
    inext
    iexists o
    iframe Ho
    iintro Ho
    imod Hcl $$ Ho with -
    imodintro
    wp_auto
    iapply HΦ
    itrivial
  wp_apply_core wp_Store _ (W64 1) $$ [] [-]
  · iPkgInit
  imod zapcore.counters_counter cs i j hi hj $$ Hinv with ⟨%o, Ho, Hcl⟩
  imodintro
  inext
  iexists o
  iframe Ho
  iintro Ho
  imod Hcl $$ Ho with -
  imodintro
  wp_auto
  wp_apply wp_Nanoseconds
  wp_apply_core wp_CAS _ r _ $$ [] [-]
  · iPkgInit
  imod zapcore.counters_resetAt cs i j hi hj $$ Hinv with ⟨%r2, Hr, Hcl⟩
  imodintro
  inext
  iexists r2, DFrac.own 1
  iframe Hr
  isplitr
  · ipureintro; split <;> rfl
  iintro Hr
  imod Hcl $$ Hr with -
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    itrivial
  · wp_apply_core wp_Add _ (W64 1) $$ [] [-]
    · iPkgInit
    imod zapcore.counters_counter cs i j hi hj $$ Hinv with ⟨%o, Ho, Hcl⟩
    imodintro
    inext
    iexists o
    iframe Ho
    iintro Ho
    imod Hcl $$ Ho with -
    imodintro
    wp_auto
    iapply HΦ
    itrivial

/-- A sampler with no hook around a core that writes nothing below `m` is such a core. -/
theorem zapcore.NewSamplerWithOptions.wp_proofOk
    (wp_Load : sync.atomic.Int64.Load.spec (GF := GF) (hG := hG))
    (wp_CAS : sync.atomic.Int64.CompareAndSwap.spec (GF := GF) (hG := hG))
    (wp_Add : sync.atomic.Uint64.Add.spec (GF := GF) (hG := hG))
    (wp_Store : sync.atomic.Uint64.Store.spec (GF := GF) (hG := hG))
    (wp_UnixNano : time.Time.UnixNano.spec (GF := GF) (hG := hG))
    (wp_Nanoseconds : time.Duration.Nanoseconds.spec (GF := GF) (hG := hG)) :
    zapcore.NewSamplerWithOptions.specOk (GF := GF) (hG := hG) := by
  intro m core tick first thereafter
  wp_start as #Hc
  iapply wp_fupd
  wp_auto
  wp_apply zapcore.wp_newCounters as %cs #Hinv
  wp_for
  ihave %Hsnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  ipersist Core
  ipersist counts
  ipersist tick
  ipersist first
  ipersist thereafter
  ipersist hook
  imodintro
  iapply HΦ
  ihave %Hci : (iprop(⌜∃ ci : GoInterfaceOk, core = GoInterface.ok ci⌝) : IProp GF) $$ []
  · unfold zapcore.coreOk
    icases Hc with ⟨%ci, %hci, -⟩
    ipureintro; exact ⟨ci, hci⟩
  obtain ⟨ci, rfl⟩ := Hci
  iapply zapcore.coreOk_intro
  isplitl []
  · iintro %lvl !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    icases zapcore.core_wp $$ Hc with ⟨#HE, -⟩
    wp_apply HE as %b %hb
    iapply HΦ
    ipureintro; exact hb
  · iintro %ent !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    icases zapcore.core_wp $$ Hc with ⟨#HE, #HC⟩
    wp_apply HE as %b %hb
    cases b
    · wp_auto
      iapply HΦ
      ileft; ipureintro; rfl
    · wp_auto
      wp_if_destruct
      · wp_if_destruct
        · wp_apply zapcore.wp_counters_get cs _ _ ⟨by word, by word⟩ as %i %j %hij
          wp_apply zapcore.wp_IncCheckReset wp_Load wp_CAS wp_Add wp_Store wp_UnixNano wp_Nanoseconds
            cs i j hij.1 hij.2 $$ [$Hinv] as %n -
          wp_if_destruct
          · wp_if_destruct
            · wp_func_call
              wp_call
              wp_auto
              iapply HΦ
              ileft; ipureintro; rfl
            · rw [ite_eq_right (by intro h0; apply Hif; word)]
              wp_auto
              wp_if_destruct
              · wp_func_call
                wp_call
                wp_auto
                wp_apply HC as %ce Hce
                iapply HΦ
                iexact Hce
              · wp_func_call
                wp_call
                wp_auto
                iapply HΦ
                ileft; ipureintro; rfl
          · wp_func_call
            wp_call
            wp_auto
            wp_apply HC as %ce Hce
            iapply HΦ
            iexact Hce
        · wp_apply HC as %ce Hce
          iapply HΦ
          iexact Hce
      · wp_apply HC as %ce Hce
        iapply HΦ
        iexact Hce

end proof

end EtcdGrove
end Perennial
