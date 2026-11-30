/- Lean-first (no Rocq counterpart).
The proof of `decObj` (`Spec/.../k8s/dist/decObj.lean`): the fields' reads, in order, chained through
`decPost_elim` and back through `decPost_intro`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.decObj
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__U64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Bool

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]


theorem decObj.wp_proof (wp_DecStr : Dec.Str.spec (GF := GF) (hG := hG)) (wp_DecU64 : Dec.U64.spec (GF := GF) (hG := hG)) (wp_DecBool : Dec.Bool.spec (GF := GF) (hG := hG)) :
    decObj.spec (GF := GF) (hG := hG) := by
  intro _ d bs ok
  wp_start as Hd
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_DecStr d bs ok $$ [Hd] as %y1 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
  try wp_auto
  wp_apply wp_DecStr d r1 ok1 $$ [Hd] as %y2 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
  try wp_auto
  wp_apply wp_DecStr d r2 ok2 $$ [Hd] as %y3 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
  try wp_auto
  wp_apply wp_DecStr d r3 ok3 $$ [Hd] as %y4 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r4, %ok4, Hd, %H4⟩
  try wp_auto
  wp_apply wp_DecStr d r4 ok4 $$ [Hd] as %y5 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r5, %ok5, Hd, %H5⟩
  try wp_auto
  wp_apply wp_DecStr d r5 ok5 $$ [Hd] as %y6 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r6, %ok6, Hd, %H6⟩
  try wp_auto
  wp_apply wp_DecU64 d r6 ok6 $$ [Hd] as %y7 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r7, %ok7, Hd, %H7⟩
  try wp_auto
  wp_apply wp_DecBool d r7 ok7 $$ [Hd] as %y8 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r8, %ok8, Hd, %H8⟩
  try wp_auto
  iapply HΦ
  iapply decPost_intro _ _ r8 _ ok8 _ _ ?_ $$ Hd
  · intro h
    obtain ⟨h8a, h8b⟩ := H8 h
    obtain ⟨h7a, h7b⟩ := H7 h8a
    obtain ⟨h6a, h6b⟩ := H6 h7a
    obtain ⟨h5a, h5b⟩ := H5 h6a
    obtain ⟨h4a, h4b⟩ := H4 h5a
    obtain ⟨h3a, h3b⟩ := H3 h4a
    obtain ⟨h2a, h2b⟩ := H2 h3a
    obtain ⟨h1a, h1b⟩ := H1 h2a
    refine ⟨h1a, ?_⟩
    subst h1b h2b h3b h4b h5b h6b h7b h8b
    simp only [objBytes, List.append_assoc]

end proof

end k8s_dist
end EtcdGrove
end Perennial
