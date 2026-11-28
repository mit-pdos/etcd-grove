/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/fieldToAttribute.lean`. Lean-first (no Rocq
counterpart); pr-nocrash/etcd-22774 (2026-11-27).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.fieldToAttribute
public import Spec.go_opentelemetry_io.otel.attribute.String
public import Spec.go_opentelemetry_io.otel.attribute.Bool
public import Spec.go_opentelemetry_io.otel.attribute.Int
public import Spec.go_opentelemetry_io.otel.attribute.Int64
public import Perennial.Proof.fmt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

set_option hygiene false in
/-- The type switch, then the attribute of the value's kind, or of its `%v` string. -/
local macro "fta_fin" : tactic => `(tactic| (
  wp_auto
  (try simp (config := { decide := true }) only [↓reduceIte, decide_false, decide_true, reduceCtorEq])
  (try wp_auto)
  first
  | (wp_apply hS as %kv -)
  | (wp_apply hB as %kv -)
  | (wp_apply hI as %kv -)
  | (wp_apply hI64 as %kv -)
  | (wp_apply wp_slice_literal (V := GoInterface)
     (try (isplitr; · ipureintro; rfl))
     iintro %al ⟨Hal, -⟩
     (try wp_auto)
     wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%v"
       [.dir none _root_.Perennial.fmt.verb_v] _ _ _ (DFrac.own 1)
       (by fmt_encode) (.dir _ _ _ _ _ Ha .nil) Hargs0 $$ [Hal] as %s ⟨-, -⟩
     · iexact Hal
     (try wp_auto)
     wp_apply hS as %kv -)
  (try wp_auto)
  iapply HΦ
  itrivial))

theorem traceutil.fieldToAttribute.wp_proof
    (hS : «attribute».String.spec (GF := GF) (hG := hG))
    (hB : «attribute».Bool.spec (GF := GF) (hG := hG))
    (hI : «attribute».Int.spec (GF := GF) (hG := hG))
    (hI64 : «attribute».Int64.spec (GF := GF) (hG := hG)) :
    traceutil.fieldToAttribute.spec (GF := GF) (hG := hG) := by
  intro f
  wp_start as %Hwf
  ihave #Pattr : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.«attribute» $$ []
  · iPkgInit
  ihave #Pfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  have Hwf' := Hwf
  unfold traceutil.fieldsWf at Hwf'
  simp only [List.map_cons, List.map_nil] at Hwf'
  obtain ⟨args, Hargs⟩ := fmt.PureArgsWf.toPureArgs Hwf'
  rcases f with ⟨fk, fv⟩
  simp only at Hargs
  obtain ⟨a, rfl⟩ : ∃ a, args = [a] := by
    have hl := Hargs.length_eq
    match args, hl with
    | [a], _ => exact ⟨a, rfl⟩
  have Ha := fmt.PureArgs.dirOk_v Hargs a (List.mem_singleton_self _)
  have Hargs0 := Hargs
  generalize hxs : [fv] = xs at Hargs
  cases Hargs with
  | nil_ xs' args' h =>
    injection hxs with h1 h2
    subst h1
    fta_fin
  | bool b xs' args' h =>
    injection hxs with h1 h2
    subst h1
    fta_fin
  | int x z xs' args' hz h =>
    injection hxs with h1 h2
    subst h1
    cases hz <;> fta_fin
  | str s0 xs' args' h =>
    injection hxs with h1 h2
    subst h1
    fta_fin

end proof

end EtcdGrove
end Perennial
