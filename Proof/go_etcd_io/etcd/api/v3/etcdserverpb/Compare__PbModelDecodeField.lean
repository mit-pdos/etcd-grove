/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Compare__PbModelDecodeField.lean`: split first on which record it is (a known
field at its wire type, or another), then step the code.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.CopyBytesOrNil
public import Net.Spec.models_lab.pbcodec.CopyBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

-- Build speed: the unused-variables linter cost 2.0s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Compare.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytesOrNil : models_lab.pbcodec.CopyBytesOrNil.spec (GF := GF) (hG := hG))
    (wp_CopyBytes : models_lab.pbcodec.CopyBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    Compare.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp
  wp_start as ⟨Hst, Hb⟩
  iunfold cmpDecSt at Hst
  icases Hst with ⟨%sv, Hl, HB3, HB4, %Hs, HT, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  have hw0 : uint.nat (W64 0) = 0 := rfl
  have hw1 : uint.nat (W64 1) = 1 := rfl
  have hw2 : uint.nat (W64 2) = 2 := rfl
  have hw3 : uint.nat (W64 3) = 3 := rfl
  have hw4 : uint.nat (W64 4) = 4 := rfl
  have hw5 : uint.nat (W64 5) = 5 := rfl
  have hw6 : uint.nat (W64 6) = 6 := rfl
  have hw7 : uint.nat (W64 7) = 7 := rfl
  have hw8 : uint.nat (W64 8) = 8 := rfl
  have hw9 : uint.nat (W64 9) = 9 := rfl
  have hw10 : uint.nat (W64 10) = 10 := rfl
  have hw11 : uint.nat (W64 11) = 11 := rfl
  have hw12 : uint.nat (W64 12) = 12 := rfl
  have hw13 : uint.nat (W64 13) = 13 := rfl
  have hw14 : uint.nat (W64 14) = 14 := rfl
  have hw15 : uint.nat (W64 15) = 15 := rfl
  have hw16 : uint.nat (W64 16) = 16 := rfl
  have hw17 : uint.nat (W64 17) = 17 := rfl
  have hw18 : uint.nat (W64 18) = 18 := rfl
  have hw19 : uint.nat (W64 19) = 19 := rfl
  have hw20 : uint.nat (W64 20) = 20 := rfl
  have hw21 : uint.nat (W64 21) = 21 := rfl
  have hw22 : uint.nat (W64 22) = 22 := rfl
  have hw23 : uint.nat (W64 23) = 23 := rfl
  have hw24 : uint.nat (W64 24) = 24 := rfl
  have hw25 : uint.nat (W64 25) = 25 := rfl
  have hw26 : uint.nat (W64 26) = 26 := rfl
  have hw27 : uint.nat (W64 27) = 27 := rfl
  have hw28 : uint.nat (W64 28) = 28 := rfl
  have hw29 : uint.nat (W64 29) = 29 := rfl
  have hw30 : uint.nat (W64 30) = 30 := rfl
  have hw31 : uint.nat (W64 31) = 31 := rfl
  have hw32 : uint.nat (W64 32) = 32 := rfl
  have hw33 : uint.nat (W64 33) = 33 := rfl
  have hw34 : uint.nat (W64 34) = 34 := rfl
  have hw35 : uint.nat (W64 35) = 35 := rfl
  have hw36 : uint.nat (W64 36) = 36 := rfl
  have hw37 : uint.nat (W64 37) = 37 := rfl
  have hw38 : uint.nat (W64 38) = 38 := rfl
  have hw39 : uint.nat (W64 39) = 39 := rfl
  have hw40 : uint.nat (W64 40) = 40 := rfl
  have hw41 : uint.nat (W64 41) = 41 := rfl
  have hw42 : uint.nat (W64 42) = 42 := rfl
  have hw43 : uint.nat (W64 43) = 43 := rfl
  have hw44 : uint.nat (W64 44) = 44 := rfl
  have hw45 : uint.nat (W64 45) = 45 := rfl
  have hw46 : uint.nat (W64 46) = 46 := rfl
  have hw47 : uint.nat (W64 47) = 47 := rfl
  have hw48 : uint.nat (W64 48) = 48 := rfl
  have hw49 : uint.nat (W64 49) = 49 := rfl
  have hw50 : uint.nat (W64 50) = 50 := rfl
  have hw51 : uint.nat (W64 51) = 51 := rfl
  have hw52 : uint.nat (W64 52) = 52 := rfl
  have hw53 : uint.nat (W64 53) = 53 := rfl
  have hw54 : uint.nat (W64 54) = 54 := rfl
  have hw55 : uint.nat (W64 55) = 55 := rfl
  have hw56 : uint.nat (W64 56) = 56 := rfl
  have hw57 : uint.nat (W64 57) = 57 := rfl
  have hw58 : uint.nat (W64 58) = 58 := rfl
  have hw59 : uint.nat (W64 59) = 59 := rfl
  have hw60 : uint.nat (W64 60) = 60 := rfl
  have hw61 : uint.nat (W64 61) = 61 := rfl
  have hw62 : uint.nat (W64 62) = 62 := rfl
  have hw63 : uint.nat (W64 63) = 63 := rfl
  have hw64 : uint.nat (W64 64) = 64 := rfl
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | -- a `bytes` field: the bytes, copied (nil if empty)
      (have hN' : N = 3 ∨ N = 64 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hT; omega
       subst hT'
       rw [cmpStep_len c N (by omega)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold cmpDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         wp_apply wp_CopyBytesOrNil $$ [$Hbody] as %s2 ⟨Hs2, Hbody, %Hnil2, -⟩
         ihave Hs2 := bytesNilOwn_intro (GF := GF) _ _ Hnil2 $$ Hs2
         ihave Hb := Hw $$ Hbody
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold cmpDecSt
         subst N
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64, cmpApplyK]
         iexists _
         iframe Hl
         iframe
         ipureintro; exact Hs)
    | -- a varint field
      (have hN' : N = 1 ∨ N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hT; omega
       subst hT'
       rw [cmpStep_var c N (by omega)]
       wp_apply wp_ConsumeVarint $$ [$Hb] as %x %n %ok ⟨Hb, %Hr⟩
       cases hrv : EtcdGrove.Wire.readVarint bs with
       | none =>
         rw [hrv] at Hr; subst Hr
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold cmpDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         have hxv32 : W32 (uint.Z x) = BitVec.ofNat 32 xv := by
           rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
         have hxz : (x = W64 0) ↔ (xv = 0) := by
           rw [← hx]; constructor
           · intro h; subst h; rfl
           · intro h; word
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold cmpDecSt
         subst N
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64, cmpApplyK]
         iexists _
         iframe Hl
         iframe
         try (ipureintro
              first
                | exact hxv
                | (simp only [hxv, hxv32] at Hs ⊢
                   simp_all)))
    | -- a oneof member's varint: into the member's wrapper (reused if it holds the member, else new)
      (have hN' : N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hT; omega
       subst hT'
       rw [cmpStep_var c N (by omega)]
       wp_apply wp_ConsumeVarint $$ [$Hb] as %x %n %ok ⟨Hb, %Hr⟩
       cases hrv : EtcdGrove.Wire.readVarint bs with
       | none =>
         rw [hrv] at Hr; subst Hr
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold cmpDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         subst hxv
         rcases htu : c.targetUnion with _ | (w | w | w | bs' | w)
         · simp only [cmpTUAt]
           icases HT with %hiv
           first
           | (have e : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 6 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           first
           | (have e : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              simp only [decide_eq_false hq]
              wp_auto
              ihave HT := cmpTUAt_version_field _ _ (DFrac.own 1) hq $$ HV
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 6 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           first
           | (have e : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              simp only [decide_eq_false hq]
              wp_auto
              ihave HT := cmpTUAt_createRevision_field _ _ (DFrac.own 1) hq $$ HV
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 6 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           first
           | (have e : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 6 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              simp only [decide_eq_false hq]
              wp_auto
              ihave HT := cmpTUAt_modRevision_field _ _ (DFrac.own 1) hq $$ HV
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %sq, %hiv, HV, HVB⟩
           rcases hiv with ⟨hiv, hq⟩
           first
           | (have e : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 6 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           first
           | (have e : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 6 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs)
           | (have e : N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
              subst e
              wp_auto
              rw [hiv]
              wp_auto
              simp only [decide_eq_false hq]
              wp_auto
              ihave HT := cmpTUAt_lease_field _ _ (DFrac.own 1) hq $$ HV
              iapply HΦ
              simp only [Option.map_some, cmpApplyK]
              iframe Hb
              isplitr
              · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
              unfold cmpDecSt
              iexists _
              iframe Hl
              simp only
              iframe
              ipureintro; exact Hs))
    | -- the oneof's `value`: into its wrapper (reused if it holds `value`, else new), the bytes copied
      (have hN' : N = 7 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64] at hT; omega
       subst hT' hN'
       rw [cmpStep_len c 7 (by omega)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold cmpDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         rcases htu : c.targetUnion with _ | (w | w | w | bs' | w)
         · simp only [cmpTUAt]
           icases HT with %hiv
           wp_auto
           rw [hiv]
           wp_auto
           wp_apply wp_CopyBytes $$ [$Hbody] as %s2 ⟨Hs2, Hs2cap, %Hs2nn, Hbody⟩
           ihave Hb := Hw $$ Hbody
           try wp_auto
           ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» Hs2
           iapply HΦ
           simp only [Option.map_some, cmpApplyK]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold cmpDecSt
           iexists _
           iframe Hl
           simp only
           iframe
           ipureintro; exact Hs
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           wp_auto
           rw [hiv]
           wp_auto
           wp_apply wp_CopyBytes $$ [$Hbody] as %s2 ⟨Hs2, Hs2cap, %Hs2nn, Hbody⟩
           ihave Hb := Hw $$ Hbody
           try wp_auto
           ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» Hs2
           iapply HΦ
           simp only [Option.map_some, cmpApplyK]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold cmpDecSt
           iexists _
           iframe Hl
           simp only
           iframe
           ipureintro; exact Hs
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           wp_auto
           rw [hiv]
           wp_auto
           wp_apply wp_CopyBytes $$ [$Hbody] as %s2 ⟨Hs2, Hs2cap, %Hs2nn, Hbody⟩
           ihave Hb := Hw $$ Hbody
           try wp_auto
           ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» Hs2
           iapply HΦ
           simp only [Option.map_some, cmpApplyK]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold cmpDecSt
           iexists _
           iframe Hl
           simp only
           iframe
           ipureintro; exact Hs
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           wp_auto
           rw [hiv]
           wp_auto
           wp_apply wp_CopyBytes $$ [$Hbody] as %s2 ⟨Hs2, Hs2cap, %Hs2nn, Hbody⟩
           ihave Hb := Hw $$ Hbody
           try wp_auto
           ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» Hs2
           iapply HΦ
           simp only [Option.map_some, cmpApplyK]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold cmpDecSt
           iexists _
           iframe Hl
           simp only
           iframe
           ipureintro; exact Hs
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %sq, %hiv, HV, HVB⟩
           rcases hiv with ⟨hiv, hq⟩
           wp_auto
           rw [hiv]
           wp_auto
           simp only [decide_eq_false hq]
           wp_auto
           wp_apply wp_CopyBytes $$ [$Hbody] as %s2 ⟨Hs2, Hs2cap, %Hs2nn, Hbody⟩
           ihave Hb := Hw $$ Hbody
           try wp_auto
           ihave HT := cmpTUAt_value_field _ _ _ hq $$ HV Hs2
           iapply HΦ
           simp only [Option.map_some, cmpApplyK]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold cmpDecSt
           iexists _
           iframe Hl
           simp only
           iframe
           ipureintro; exact Hs
         · simp only [cmpTUAt]
           icases HT with ⟨%q, %hiv, HV⟩
           rcases hiv with ⟨hiv, hq⟩
           wp_auto
           rw [hiv]
           wp_auto
           wp_apply wp_CopyBytes $$ [$Hbody] as %s2 ⟨Hs2, Hs2cap, %Hs2nn, Hbody⟩
           ihave Hb := Hw $$ Hbody
           try wp_auto
           ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» Hs2
           iapply HΦ
           simp only [Option.map_some, cmpApplyK]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold cmpDecSt
           iexists _
           iframe Hl
           simp only
           iframe
           ipureintro; exact Hs)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 3 ∨ N = 7 ∨ N = 64) ∧ T = 2) ∨ ((N = 1 ∨ N = 2 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 8) ∧ T = 0)) := by
         intro h
         rcases h with ⟨h1 | h1 | h1, h2⟩ | ⟨h1 | h1 | h1 | h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := cmpStep_unknown c N T bs hnk
       rw [hN, hT] at Hr
       cases hsk : EtcdGrove.Wire.skipE 10001 N T bs with
       | none =>
         rw [hsk] at Hr; subst Hr
         wp_auto
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists c
         unfold cmpDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some r =>
         rw [hsk] at Hr
         obtain ⟨rfl, hk⟩ := Hr
         wp_auto
         wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
         try rw [hN]
         try rw [hT]
         ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
         ihave %Hbl := ownSlice_len _ _ _ $$ Hb
         have hks : sint.nat k = bs.length - r.length := by word
         rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
         icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
         wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
         ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
         · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
           iframe
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         unfold cmpDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26, hw27, hw28, hw29, hw30, hw31, hw32, hw33, hw34, hw35, hw36, hw37, hw38, hw39, hw40, hw41, hw42, hw43, hw44, hw45, hw46, hw47, hw48, hw49, hw50, hw51, hw52, hw53, hw54, hw55, hw56, hw57, hw58, hw59, hw60, hw61, hw62, hw63, hw64]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         ipureintro; exact Hs)

end proof

end EtcdGrove
end Perennial
