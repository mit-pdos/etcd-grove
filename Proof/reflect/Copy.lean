/-
`reflect.Copy`, from Perennial's spec of its translated body (see the spec).
-/
module

public import Spec.reflect.Copy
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

theorem reflect.Copy.wp_proof [HasExt reflectExt] : reflect.Copy.spec (GF := GF) (hG := hG) := by
  intro w sd ds v p dqw dq dq' ss os
  haveI : go.NotLayoutModelled github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty :=
    ⟨by unfold github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty; decide⟩
  haveI : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty ↓u
      go.StructType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.fields :=
    ⟨go.is_underlying (t := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)⟩
  iintro %Φ ⟨#Hinit, %Hpre, Hw, Hsd, Hp, Hss⟩ HΦ
  obtain ⟨hro, k, hk, rfl⟩ := Hpre
  rw [go.is_underlying] at hk
  cases hk
  icases (_root_.Perennial.reflect.Value.holds_indirect (k := 23) rfl (by decide) (by decide) rfl w dqw sd)
    $$ Hw with ⟨%qd, %hq, Hqd, Hback⟩
  obtain ⟨ht, ⟨hptr, hkd⟩, -, -⟩ := hq
  wp_apply (_root_.Perennial.reflect.wp_Copy (V := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj)
    (Sd := go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)
    (Ss := go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)
    (E := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty) w
    (_root_.Perennial.reflect.Value.mk (go.tok (go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty))
      (interface.mkOk (go.PointerType (go.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)) #p)
      (W64 ((23 : Nat) : Int) ||| W64 128 ||| W64 256))
    qd p dqw dq dq' sd ss ds os
    ht hptr hkd hro rfl rfl (show (W64 ((23 : Nat) : Int) ||| W64 128 ||| W64 256 : w64) &&& W64 31 = W64 23 by decide)
    (show (W64 ((23 : Nat) : Int) ||| W64 128 ||| W64 256 : w64) &&& W64 96 = W64 0 by decide)
    rfl rfl)
    $$ [$Hinit $Hqd $Hp $Hsd $Hss] as ⟨Hqd, Hp, Hsd, Hss⟩
  ihave Hw := Hback $$ Hqd
  have hl : os.take ds.length ++ ds.drop os.length =
      os.take (min ds.length os.length) ++ ds.drop (min ds.length os.length) := by
    rcases Nat.le_total ds.length os.length with h | h
    · rw [Nat.min_eq_left h, List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (Nat.le_refl _)]
    · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_of_length_le (Nat.le_refl _)]
  rw [hl]
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
