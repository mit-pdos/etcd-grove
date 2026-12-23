/- The proxy builds one option slice. Its WithSort closure can update its captured
order, so pass that resource through the client's three sequential option scans. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeModel
public import Proof.go_etcd_io.etcd.client.v3.OptsOwnRes
public import Proof.go_etcd_io.etcd.client.v3.OpGetRes
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WithLimit
public import Spec.go_etcd_io.etcd.client.v3.WithSortRes
public import Spec.go_etcd_io.etcd.client.v3.WithMaxCreateRev
public import Spec.go_etcd_io.etcd.client.v3.WithMinCreateRev
public import Spec.go_etcd_io.etcd.client.v3.WithMaxModRev
public import Spec.go_etcd_io.etcd.client.v3.WithMinModRev
public import Spec.go_etcd_io.etcd.client.v3.WithCountOnly
public import Spec.go_etcd_io.etcd.client.v3.WithKeysOnly
public import Spec.go_etcd_io.etcd.client.v3.WithSerializable
public import Spec.go_etcd_io.etcd.client.v3.NewOp

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

-- One append in the straight-line part of the conversion. The option
-- returned by WithSort and its linear resource stay separate.
set_option hygiene false in
local macro "appendRangeOpt" f:ident : tactic => `(tactic| (
  wp_apply wp_slice_literal (l := [$f])
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  iunfold optsOwnRes at Ho
  icases Ho with ⟨%fs, Hs, Hc, Hl⟩
  wp_apply wp_slice_append $$ [Hs Hc Hlit] as %sl ⟨Hs, Hc, -⟩
  · iframe
  ihave Ho := optsOwnRes_snoc _ _ _ _ _ R $$ [Hs Hc Hl Hfr]
  · iframe Hs Hc Hl Hfr
  (try wp_auto)))

theorem RangeRequestToOp.wp_proof
    (wp_WithRange : WithRange.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_WithLimit : WithLimit.spec (GF := GF) (hG := hG))
    (wp_WithSort : WithSort.specRes (GF := GF) (hG := hG))
    (wp_WithMaxCreateRev : WithMaxCreateRev.spec (GF := GF) (hG := hG))
    (wp_WithMinCreateRev : WithMinCreateRev.spec (GF := GF) (hG := hG))
    (wp_WithMaxModRev : WithMaxModRev.spec (GF := GF) (hG := hG))
    (wp_WithMinModRev : WithMinModRev.spec (GF := GF) (hG := hG))
    (wp_WithCountOnly : WithCountOnly.spec (GF := GF) (hG := hG))
    (wp_WithKeysOnly : WithKeysOnly.spec (GF := GF) (hG := hG))
    (wp_WithSerializable : WithSerializable.spec (GF := GF) (hG := hG))
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG)) :
    RangeRequestToOp.spec (GF := GF) (hG := hG) := by
  intro r o
  wp_start as #Hr
  iunfold txn.rangeRequestIs at Hr
  icases Hr with ⟨-, %ksl, %esl, %k, %e, %rev, %lim, %order, %target, %ser, %ko, %co,
    %minM, %maxM, %minC, %maxC, #Hk, #Hks, #He, #Hes, #Hlim, #Hrev, #Horder, #Htarget,
    #Hser, #Hko, #Hco, #HminM, #HmaxM, #HminC, #HmaxC, %ho, -, %hen⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave %hlen := ownSlice_len _ _ _ $$ Hes
  rw [txn.rangeEndOf_ok esl e hlen.1 hen] at ho
  subst o
  wp_auto
  ihave Hnil := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := GoFunc) (GF := GF)
  ihave Ho := optsOwn_nil _ $$ [$Hnil $Hcap]
  wp_join iprop(∃ s, r_ptr ↦ r ∗ opts_ptr ↦ s ∗ optsOwn s (rangeStart e)) with [r opts Ho]
    as ⟨%s1, r, opts, Ho⟩
  · iexists _
    iframe opts r
    have he : e = [] := by apply List.eq_nil_of_length_eq_zero; word
    simp only [he, rangeStart, ↓reduceIte]
    iexact Ho
  · have hne : e ≠ [] := by intro h; subst e; simp at hlen; word
    wp_apply wp_bytes_to_string $$ [$Hes] as -
    wp_apply wp_WithRange e as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    iunfold optsOwn at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts r
    rw [show rangeStart e = [] ++ [withRangeM e] by simp [rangeStart, hne]]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  wp_apply wp_WithRev rev $$ [$Pc] as %f0 #Hf0
  wp_apply wp_slice_literal (l := [f0])
  isplitr
  · ipureintro; rfl
  iintro %lit0 ⟨Hlit, -⟩
  iunfold optsOwn at Ho
  icases Ho with ⟨%fs0, Hs, Hc, Hl⟩
  wp_apply wp_slice_append $$ [$Hs $Hc $Hlit] as %sl0 ⟨Hs, Hc, -⟩
  ihave Ho := optsOwn_snoc _ _ _ _ _ $$ [$Hs $Hc $Hl $Hf0]
  (try wp_auto)
  wp_apply wp_WithLimit lim $$ [$Pc] as %f1 #Hf1
  wp_apply wp_slice_literal (l := [f1])
  isplitr
  · ipureintro; rfl
  iintro %lit1 ⟨Hlit, -⟩
  iunfold optsOwn at Ho
  icases Ho with ⟨%fs1, Hs, Hc, Hl⟩
  wp_apply wp_slice_append $$ [$Hs $Hc $Hlit] as %sl1 ⟨Hs, Hc, -⟩
  ihave Ho := optsOwn_snoc _ _ _ _ _ $$ [$Hs $Hc $Hl $Hf1]
  (try wp_auto)
  wp_apply wp_WithSort (W64 (sint.Z target)) (W64 (sint.Z order)) $$ [$Pc] as %f2 ⟨%R, HR, Hfr⟩
  ihave Ho := optsOwn_to_res _ _ R $$ Ho
  appendRangeOpt f2
  wp_apply wp_WithMaxCreateRev maxC $$ [$Pc] as %f3 #Hf3
  ihave Hfr := optSpec_res _ _ R $$ Hf3
  appendRangeOpt f3
  wp_apply wp_WithMinCreateRev minC $$ [$Pc] as %f4 #Hf4
  ihave Hfr := optSpec_res _ _ R $$ Hf4
  appendRangeOpt f4
  wp_apply wp_WithMaxModRev maxM $$ [$Pc] as %f5 #Hf5
  ihave Hfr := optSpec_res _ _ R $$ Hf5
  appendRangeOpt f5
  wp_apply wp_WithMinModRev minM $$ [$Pc] as %f6 #Hf6
  ihave Hfr := optSpec_res _ _ R $$ Hf6
  appendRangeOpt f6
  let gs0 := rangeFilters e rev lim order target minM maxM minC maxC
  ihave Ho : optsOwnRes sl gs0 R $$ [Ho]
  · iExactEq Ho; rfl
  let gs1 := gs0 ++ (if co then [withCountOnlyM] else [])
  wp_join iprop(∃ s, r_ptr ↦ r ∗ opts_ptr ↦ s ∗ optsOwnRes s gs1 R)
    with [r opts Ho] as ⟨%s2, r, opts, Ho⟩
  · iexists _
    iframe opts r
    simp only [gs1, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iexact Ho
  · wp_apply wp_WithCountOnly $$ [$Pc] as %f #Hf
    ihave Hfr := optSpec_res _ _ R $$ Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    iunfold optsOwnRes at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts r
    simp only [gs1, ↓reduceIte]
    iapply optsOwnRes_snoc $$ [$Hs' $Hc' $Hl $Hfr]
  let gs2 := gs1 ++ (if ko then [withKeysOnlyM] else [])
  wp_join iprop(∃ s, r_ptr ↦ r ∗ opts_ptr ↦ s ∗ optsOwnRes s gs2 R)
    with [r opts Ho] as ⟨%s3, r, opts, Ho⟩
  · iexists _
    iframe opts r
    simp only [gs2, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iexact Ho
  · wp_apply wp_WithKeysOnly $$ [$Pc] as %f #Hf
    ihave Hfr := optSpec_res _ _ R $$ Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    iunfold optsOwnRes at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts r
    simp only [gs2, ↓reduceIte]
    iapply optsOwnRes_snoc $$ [$Hs' $Hc' $Hl $Hfr]
  let gs3 := gs2 ++ (if ser then [withSerializableM] else [])
  wp_join iprop(∃ s, r_ptr ↦ r ∗ opts_ptr ↦ s ∗ optsOwnRes s gs3 R)
    with [r opts Ho] as ⟨%s4, r, opts, Ho⟩
  · iexists _
    iframe opts r
    simp only [gs3, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iexact Ho
  · wp_apply wp_WithSerializable $$ [$Pc] as %f #Hf
    ihave Hfr := optSpec_res _ _ R $$ Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    iunfold optsOwnRes at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts r
    simp only [gs3, ↓reduceIte]
    iapply optsOwnRes_snoc $$ [$Hs' $Hc' $Hl $Hfr]
  imod optsOwnRes_persist $$ Ho with #Hopts
  wp_apply wp_bytes_to_string $$ [$Hks] as -
  have hm := rangeModel k e rev lim order target ser ko co minM maxM minC maxC
  wp_apply (OpGet.wp_proofRes wp_NewOp k s4 gs3 R) $$ [$Pc $Hopts $HR] as %op ⟨#Hat, -⟩
  · ipureintro; exact hm.1
  iapply HΦ
  rw [← hm.2]
  iExactEq Hat; rfl

end Perennial.EtcdGrove.grpcproxy
end
