/- Lean-first (no Rocq counterpart).
The proof of `DecInput` (`Spec/.../k8s/dist/DecInput.lean`): the fields' reads, in order, chained through
`decPost_elim`, then `Done`: when it accepts, every read succeeded and nothing is left.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DecInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.decObj
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.NewDec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Done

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


theorem DecInput.wp_proof (wp_DecInt : Dec.Int.spec (GF := GF) (hG := hG)) (wp_DecStr : Dec.Str.spec (GF := GF) (hG := hG)) (wp_DecBool : Dec.Bool.spec (GF := GF) (hG := hG)) (wp_decObj : decObj.spec (GF := GF) (hG := hG)) (wp_DecI64 : Dec.I64.spec (GF := GF) (hG := hG)) (wp_NewDec : NewDec.spec (GF := GF) (hG := hG)) (wp_DecDone : Dec.Done.spec (GF := GF) (hG := hG)) :
    DecInput.spec (GF := GF) (hG := hG) := by
  intro _ b bs dq
  wp_start as Hb
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_NewDec b bs dq $$ [Hb] as %d Hd
  · iframe
  try wp_auto
  wp_apply wp_DecInt d bs true $$ [Hd] as %y1 Hd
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
  wp_apply wp_DecBool d r5 ok5 $$ [Hd] as %y6 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r6, %ok6, Hd, %H6⟩
  try wp_auto
  wp_apply wp_DecStr d r6 ok6 $$ [Hd] as %y7 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r7, %ok7, Hd, %H7⟩
  try wp_auto
  wp_apply wp_DecBool d r7 ok7 $$ [Hd] as %y8 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r8, %ok8, Hd, %H8⟩
  try wp_auto
  wp_apply wp_DecBool d r8 ok8 $$ [Hd] as %y9 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r9, %ok9, Hd, %H9⟩
  try wp_auto
  wp_apply wp_DecStr d r9 ok9 $$ [Hd] as %y10 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r10, %ok10, Hd, %H10⟩
  try wp_auto
  wp_apply wp_DecBool d r10 ok10 $$ [Hd] as %y11 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r11, %ok11, Hd, %H11⟩
  try wp_auto
  wp_apply wp_DecStr d r11 ok11 $$ [Hd] as %y12 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r12, %ok12, Hd, %H12⟩
  try wp_auto
  wp_apply wp_DecBool d r12 ok12 $$ [Hd] as %y13 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r13, %ok13, Hd, %H13⟩
  try wp_auto
  wp_apply wp_DecStr d r13 ok13 $$ [Hd] as %y14 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r14, %ok14, Hd, %H14⟩
  try wp_auto
  wp_apply wp_DecBool d r14 ok14 $$ [Hd] as %y15 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r15, %ok15, Hd, %H15⟩
  try wp_auto
  wp_apply wp_decObj d r15 ok15 $$ [Hd] as %y16 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r16, %ok16, Hd, %H16⟩
  try wp_auto
  wp_apply wp_DecStr d r16 ok16 $$ [Hd] as %y17 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r17, %ok17, Hd, %H17⟩
  try wp_auto
  wp_apply wp_DecStr d r17 ok17 $$ [Hd] as %y18 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r18, %ok18, Hd, %H18⟩
  try wp_auto
  wp_apply wp_DecBool d r18 ok18 $$ [Hd] as %y19 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r19, %ok19, Hd, %H19⟩
  try wp_auto
  wp_apply wp_DecInt d r19 ok19 $$ [Hd] as %y20 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r20, %ok20, Hd, %H20⟩
  try wp_auto
  wp_apply wp_DecInt d r20 ok20 $$ [Hd] as %y21 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r21, %ok21, Hd, %H21⟩
  try wp_auto
  wp_apply wp_DecStr d r21 ok21 $$ [Hd] as %y22 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r22, %ok22, Hd, %H22⟩
  try wp_auto
  wp_apply wp_DecStr d r22 ok22 $$ [Hd] as %y23 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r23, %ok23, Hd, %H23⟩
  try wp_auto
  wp_apply wp_DecStr d r23 ok23 $$ [Hd] as %y24 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r24, %ok24, Hd, %H24⟩
  try wp_auto
  wp_apply wp_DecStr d r24 ok24 $$ [Hd] as %y25 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r25, %ok25, Hd, %H25⟩
  try wp_auto
  wp_apply wp_DecI64 d r25 ok25 $$ [Hd] as %y26 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r26, %ok26, Hd, %H26⟩
  try wp_auto
  wp_apply wp_DecInt d r26 ok26 $$ [Hd] as %y27 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r27, %ok27, Hd, %H27⟩
  try wp_auto
  wp_apply wp_DecStr d r27 ok27 $$ [Hd] as %y28 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r28, %ok28, Hd, %H28⟩
  try wp_auto
  wp_apply wp_DecInt d r28 ok28 $$ [Hd] as %y29 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r29, %ok29, Hd, %H29⟩
  try wp_auto
  wp_apply wp_DecBool d r29 ok29 $$ [Hd] as %y30 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r30, %ok30, Hd, %H30⟩
  try wp_auto
  wp_apply wp_DecInt d r30 ok30 $$ [Hd] as %y31 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r31, %ok31, Hd, %H31⟩
  try wp_auto
  wp_apply wp_DecBool d r31 ok31 $$ [Hd] as %y32 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r32, %ok32, Hd, %H32⟩
  try wp_auto
  wp_apply wp_DecDone d r32 ok32 $$ [Hd] as %dn %Hdn
  · iframe
  try wp_auto
  iapply HΦ
  ipureintro
  intro hd
  obtain ⟨hok, hnil⟩ := Hdn hd
  obtain ⟨h32a, h32b⟩ := H32 hok
  obtain ⟨h31a, h31b⟩ := H31 h32a
  obtain ⟨h30a, h30b⟩ := H30 h31a
  obtain ⟨h29a, h29b⟩ := H29 h30a
  obtain ⟨h28a, h28b⟩ := H28 h29a
  obtain ⟨h27a, h27b⟩ := H27 h28a
  obtain ⟨h26a, h26b⟩ := H26 h27a
  obtain ⟨h25a, h25b⟩ := H25 h26a
  obtain ⟨h24a, h24b⟩ := H24 h25a
  obtain ⟨h23a, h23b⟩ := H23 h24a
  obtain ⟨h22a, h22b⟩ := H22 h23a
  obtain ⟨h21a, h21b⟩ := H21 h22a
  obtain ⟨h20a, h20b⟩ := H20 h21a
  obtain ⟨h19a, h19b⟩ := H19 h20a
  obtain ⟨h18a, h18b⟩ := H18 h19a
  obtain ⟨h17a, h17b⟩ := H17 h18a
  obtain ⟨h16a, h16b⟩ := H16 h17a
  obtain ⟨h15a, h15b⟩ := H15 h16a
  obtain ⟨h14a, h14b⟩ := H14 h15a
  obtain ⟨h13a, h13b⟩ := H13 h14a
  obtain ⟨h12a, h12b⟩ := H12 h13a
  obtain ⟨h11a, h11b⟩ := H11 h12a
  obtain ⟨h10a, h10b⟩ := H10 h11a
  obtain ⟨h9a, h9b⟩ := H9 h10a
  obtain ⟨h8a, h8b⟩ := H8 h9a
  obtain ⟨h7a, h7b⟩ := H7 h8a
  obtain ⟨h6a, h6b⟩ := H6 h7a
  obtain ⟨h5a, h5b⟩ := H5 h6a
  obtain ⟨h4a, h4b⟩ := H4 h5a
  obtain ⟨h3a, h3b⟩ := H3 h4a
  obtain ⟨h2a, h2b⟩ := H2 h3a
  obtain ⟨h1a, h1b⟩ := H1 h2a
  subst h1b h2b h3b h4b h5b h6b h7b h8b h9b h10b h11b h12b h13b h14b h15b h16b h17b h18b h19b h20b h21b h22b h23b h24b h25b h26b h27b h28b h29b h30b h31b h32b
  subst hnil
  unfold inBytes
  simp only [List.append_assoc, List.append_nil]

end proof

end k8s_dist
end EtcdGrove
end Perennial
