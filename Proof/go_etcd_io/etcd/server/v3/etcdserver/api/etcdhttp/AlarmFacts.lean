/-
What the health checks (`server/etcdserver/api/etcdhttp/health.go`) know of the member's alarms: `srvAlarmsP s P`, and the
range loop with `continue` and `return` their proofs use.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Alarms

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads**, whose body ends normally, continues, or returns (`Φ` of its
return): `P i` holds before the `i`-th iteration. -/
theorem etcdhttp.wp_slice_for_range {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, (⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1)) ∨
            (∃ v, ⌜bv = returnVal v⌝ ∗ Φ bv) }}) -∗
    (P vs.length -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    iintro %bv (⟨%hbv, HP⟩ | ⟨%v, %hbv, HΦr⟩)
    · rcases hbv with hbv | hbv <;> subst hbv
      · iapply wp_for_post_do
        wp_auto
        iframe
        iexists (j + 1)
        rw [hw]
        iframe
        ipureintro; exact hj1
      · iapply wp_for_post_continue
        wp_auto
        iframe
        iexists (j + 1)
        rw [hw]
        iframe
        ipureintro; exact hj1
    · subst hbv
      iapply wp_for_post_return
      (try wp_auto)
      iexact HΦr
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP

end loop

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The reason `checkAlarms` gives for an alarm of type `k`. -/
def etcdhttp.alarmReason (k : w32) : GoString :=
  if k = W32 1 then go!"ALARM NOSPACE" else if k = W32 2 then go!"ALARM CORRUPT" else go!"ALARM UNKNOWN"

/-- **The member's alarms satisfy `P`** (persistent): every call of `s.Alarms()`, by any goroutine and at any time, returns a
slice of its own whose elements are the frozen alarms of a list `l` of pairs (member, type) with `P l`. `P` is what the
owner of the alarm store keeps true of its set at all times: any list for a store whose alarms may be raised
(`srvAlarmsP_any`), the empty one for a deployment that raises none. -/
def etcdhttp.srvAlarmsP (s : Loc) (P : AlarmSet → Prop) : IProp GF :=
  iprop(□ ({{ True }}
      (App (Val (s @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Alarms")) (Val #()))
    {{ (sl : GoSlice), RET #sl; ∃ (ps : List Loc) (l : AlarmSet), sl ↦* ps ∗
        ([∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2) ∗ ⌜P l⌝ }}))

instance etcdhttp.srvAlarmsP_persistent (s : Loc) (P : AlarmSet → Prop) :
    Persistent (etcdhttp.srvAlarmsP (GF := GF) s P) := by
  unfold etcdhttp.srvAlarmsP; infer_instance

theorem etcdhttp.srvAlarmsP_mono (s : Loc) {P Q : AlarmSet → Prop} (h : ∀ l, P l → Q l) :
    etcdhttp.srvAlarmsP (GF := GF) s P ⊢ etcdhttp.srvAlarmsP s Q := by
  iintro #H
  iunfold etcdhttp.srvAlarmsP at H
  iunfold etcdhttp.srvAlarmsP
  iintro !> %Φ !> - HΦ
  iapply H $$ [] [HΦ]
  · itrivial
  inext
  iintro %sl ⟨%ps, %l, Hsl, Hps, %hl⟩
  iapply HΦ
  iexists ps, l
  iframe Hsl Hps
  ipureintro; exact h l hl

/-- Alarms each of some pair are the alarms of a list of pairs. -/
theorem etcdhttp.alarmMems_list (ps : List Loc) :
    ([∗list] p ∈ ps, ∃ (j : w64) (k : w32), alarmMemAt (GF := GF) p j k) ⊢
      ∃ l : AlarmSet, [∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2 := by
  induction ps with
  | nil =>
    iintro -
    iexists []
    iapply BigSepL2.bigSepL2_nil.2
    itrivial
  | cons p ps ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%j, %k, Hp⟩, H⟩
    icases ih $$ H with ⟨%l, H⟩
    iexists (j, k) :: l
    iapply BigSepL2.bigSepL2_cons.2
    iframe Hp H

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Of any member (its alarm store read-only in its field, with its lock): some alarms. -/
theorem etcdhttp.srvAlarmsP_any (hAlarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG)) (s a : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvAlarmStoreAddr s ↦□ a ∗ isAlarmStore a ⊢ etcdhttp.srvAlarmsP s (fun _ => True) := by
  iintro ⟨#Hpkg, #Ha, #Hst⟩
  iunfold etcdhttp.srvAlarmsP
  iintro !> %Φ !> - HΦ
  iapply hAlarms s a none $$ [] [HΦ]
  · iframe #
    (try itrivial)
  inext
  iintro %sl ⟨%ps, Hsl, Hps⟩
  icases etcdhttp.alarmMems_list ps $$ Hps with ⟨%l, Hps⟩
  iapply HΦ
  iexists ps, l
  iframe Hsl Hps

end laws

end EtcdGrove
end Perennial
