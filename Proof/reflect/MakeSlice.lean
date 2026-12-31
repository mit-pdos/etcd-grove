/-
`reflect.MakeSlice`, from Perennial's spec of its translated body (see the spec).
-/
module

public import Spec.reflect.MakeSlice
public import Perennial.Proof.reflect.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode reflectM

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem reflect.MakeSlice.wp_proof [HasExt reflectExt] : reflect.MakeSlice.spec (GF := GF) (hG := hG) := by
  intro rt n m
  iintro %Φ ⟨#Hinit, %Hpre⟩ HΦ
  obtain ⟨Hrt, hn, hnm, -⟩ := Hpre
  subst Hrt
  wp_apply (_root_.Perennial.reflect.wp_MakeSlice (V := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj)
    (S := go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)
    (E := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty) n m hn hnm) $$ [$Hinit]
    as %q %sl ⟨Hq, Hsl, Hcap, %hsl⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hcap
  ihave Hw := sliceValue_holds _ _ _ $$ Hq
  iapply HΦ
  iexists sl
  iframe
  ipureintro
  refine ⟨(show (W64 23 ||| W64 128 : w64) &&& W64 96 = W64 0 by decide), ?_, hsl⟩
  rw [List.length_replicate] at Hlen
  word

end proof

end EtcdGrove
end Perennial
