/-
The proof of `decTRes` (`Spec/.../dist/kvremote/decTRes.lean`): the fields' reads, in order, chained through `decPost_elim` (the key-values through `decKVs`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTRes
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decKVs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]

theorem decTRes.wp_proof (wp_Int : Dec.Int.spec (GF := GF) (hG := hG)) (wp_I64 : Dec.I64.spec (GF := GF) (hG := hG)) (wp_Bool : Dec.Bool.spec (GF := GF) (hG := hG)) (wp_decKVs : decKVs.spec (GF := GF) (hG := hG)) :
    decTRes.spec (GF := GF) (hG := hG) := by
  intro d bs ok
  wp_start as Hd
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_Int d bs ok $$ [Hd] as %y1 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
  try wp_auto
  wp_apply wp_I64 d r1 ok1 $$ [Hd] as %y2 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
  try wp_auto
  wp_apply wp_Bool d r2 ok2 $$ [Hd] as %y3 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
  try wp_auto
  wp_apply +noauto wp_decKVs d r3 ok3 $$ [Hd] as %o4 %ys4 ⟨Ho4, Hd⟩
  · iframe
  ipersist Ho4
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r4, %ok4, Hd, %H4⟩
  try wp_auto
  wp_apply wp_I64 d r4 ok4 $$ [Hd] as %y5 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r5, %ok5, Hd, %H5⟩
  try wp_auto
  wp_apply wp_Bool d r5 ok5 $$ [Hd] as %y6 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r6, %ok6, Hd, %H6⟩
  try wp_auto
  have hpost : ok6 = true → ok = true ∧ bs = tResBytes ⟨y1, y2, y3, ys4, y5, y6⟩ ++ r6 := by
    intro h
    obtain ⟨h6a, h6b⟩ := H6 h
    obtain ⟨h5a, h5b⟩ := H5 h6a
    obtain ⟨h4a, h4b⟩ := H4 h5a
    obtain ⟨h3a, h3b⟩ := H3 h4a
    obtain ⟨h2a, h2b⟩ := H2 h3a
    obtain ⟨h1a, h1b⟩ := H1 h2a
    refine ⟨h1a, ?_⟩
    subst h1b h2b h3b h4b h5b h6b
    simp only [tResBytes, List.append_assoc]
  ispecialize HΦ $$ %_ %(⟨y1, y2, y3, ys4, y5, y6⟩ : EtcdGrove.etcd_txnlin.TResM)
  iapply HΦ
  isplitl []
  · iunfold EtcdGrove.etcd_txnlin.tresOwn
    isplit
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · iexact Ho4
  iapply decPost_intro _ _ r6 _ ok6 _ _ hpost
  iexact Hd

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
