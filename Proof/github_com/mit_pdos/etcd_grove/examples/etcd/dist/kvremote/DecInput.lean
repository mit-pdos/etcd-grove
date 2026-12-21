/-
The proof of `DecInput` (`Spec/.../dist/kvremote/DecInput.lean`): the fields' reads, in order, chained through
`decPost_elim` (the nodes in a loop over `decNode` while the flag holds), then `Done`.
Each store into a field of the local `in` rebuilds the record from projections of the previous one: without a
`dsimp only` after it, ten stores nest the record ten deep (exponential as a tree) and the proof took over half an
hour.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.DecInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.NewDec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Done
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decROpt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decCmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decLen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decNode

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

theorem DecInput.wp_proof (wp_NewDec : NewDec.spec (GF := GF) (hG := hG)) (wp_Done : Dec.Done.spec (GF := GF) (hG := hG)) (wp_Int : Dec.Int.spec (GF := GF) (hG := hG)) (wp_Str : Dec.Str.spec (GF := GF) (hG := hG)) (wp_decROpt : decROpt.spec (GF := GF) (hG := hG)) (wp_decCmps : decCmps.spec (GF := GF) (hG := hG)) (wp_decTOps : decTOps.spec (GF := GF) (hG := hG)) (wp_decLen : decLen.spec (GF := GF) (hG := hG)) (wp_decNode : decNode.spec (GF := GF) (hG := hG)) (wp_Bool : Dec.Bool.spec (GF := GF) (hG := hG)) :
    DecInput.spec (GF := GF) (hG := hG) := by
  intro b bs dq
  wp_start as Hb
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  try dsimp only
  wp_apply wp_NewDec b bs dq $$ [Hb] as %d Hd
  · iframe
  try wp_auto
  try dsimp only
  wp_apply wp_Int d bs true $$ [Hd] as %y1 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Str d r1 ok1 $$ [Hd] as %y2 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Str d r2 ok2 $$ [Hd] as %y3 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Str d r3 ok3 $$ [Hd] as %y4 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r4, %ok4, Hd, %H4⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Int d r4 ok4 $$ [Hd] as %y5 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r5, %ok5, Hd, %H5⟩
  try wp_auto
  try dsimp only
  wp_apply wp_decROpt d r5 ok5 $$ [Hd] as %y6 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r6, %ok6, Hd, %H6⟩
  try wp_auto
  try dsimp only
  wp_apply +noauto wp_decCmps d r6 ok6 $$ [Hd] as %o7 %ys7 ⟨Ho7, Hd⟩
  · iframe
  ipersist Ho7
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r7, %ok7, Hd, %H7⟩
  try wp_auto
  try dsimp only
  wp_apply +noauto wp_decTOps d r7 ok7 $$ [Hd] as %o8 %ys8 ⟨Ho8, Hd⟩
  · iframe
  ipersist Ho8
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r8, %ok8, Hd, %H8⟩
  try wp_auto
  try dsimp only
  wp_apply +noauto wp_decTOps d r8 ok8 $$ [Hd] as %o9 %ys9 ⟨Ho9, Hd⟩
  · iframe
  ipersist Ho9
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r9, %ok9, Hd, %H9⟩
  try wp_auto
  try dsimp only
  wp_apply wp_decLen d r9 ok9 $$ [Hd] as %n Hd
  · iframe
  ihave Hd : (∃ (r : List w8) (ok' : Bool), ownDec d r ok' ∗ ⌜0 ≤ sint.Z n⌝ ∗
      ⌜ok' = true → ok9 = true ∧ r9 = encU64 n ++ r⌝ : IProp GF) $$ [Hd]
  · icases Hd with (⟨%r, %h, Hd⟩ | ⟨%r, %h, Hd⟩)
    · iexists r, true
      iframe
      ipureintro; exact ⟨h.2.2.1, fun _ => ⟨h.1, h.2.1⟩⟩
    · iexists r, false
      iframe
      ipureintro; exact ⟨h, fun h' => by cases h'⟩
  icases Hd with ⟨%r0, %ok0, Hd, %Hn, %H0⟩
  have Hpre : ok0 = true → bs = encU64 y1 ++ encStr y2 ++ encStr y3 ++ encStr y4 ++ encU64 y5 ++ roptBytes y6 ++ cmpsBytes ys7 ++ tOpsBytes ys8 ++ tOpsBytes ys9 ++ encU64 n ++ r0 := by
    intro h
    obtain ⟨h0a, h0b⟩ := H0 h
    obtain ⟨h9a, h9b⟩ := H9 h0a
    obtain ⟨h8a, h8b⟩ := H8 h9a
    obtain ⟨h7a, h7b⟩ := H7 h8a
    obtain ⟨h6a, h6b⟩ := H6 h7a
    obtain ⟨h5a, h5b⟩ := H5 h6a
    obtain ⟨h4a, h4b⟩ := H4 h5a
    obtain ⟨h3a, h3b⟩ := H3 h4a
    obtain ⟨h2a, h2b⟩ := H2 h3a
    obtain ⟨h1a, h1b⟩ := H1 h2a
    subst h1b h2b h3b h4b h5b h6b h7b h8b h9b h0b
    simp only [List.append_assoc]
  clear H0 H1 H2 H3 H4 H5 H6 H7 H8 H9
  try wp_auto
  try dsimp only
  wp_apply wp_slice_make3 (V := lib.txnwork.Node) (W64 0) n ⟨by word, by word⟩ as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  unfold ownDec
  icases Hd with ⟨%s0, %dq0, Hd, Hs⟩
  try wp_auto
  try dsimp only
  ihave HI : (∃ (i : w64) (o : GoSlice) (ys : List lib.txnwork.Node) (ms : List EtcdGrove.etcd_txnlin.NodeM) (r : List w8) (ok' : Bool) (s : GoSlice) (dq : DFrac),
      "i" ∷ i_ptr ↦ i ∗ "Hstruct" ∷ in_ptr ↦ ({ Kind' := y1, Key' := y2, Val' := y3, End' := y4, Ign' := y5, Opt' := y6, Cmps' := o7, Then' := o8, Else' := o9, Subs' := o, Prev' := false } : Input) ∗ "Ho" ∷ o ↦* ys ∗
      "Hocap" ∷ ownSliceCap lib.txnwork.Node o (DFrac.own 1) ∗ "#Hys" ∷ ([∗list] a;b ∈ ys;ms, EtcdGrove.etcd_txnlin.nodeOwn (GF := GF) a b) ∗
      "Hd" ∷ d ↦ ({ B' := s, Ok' := ok' } : Dec) ∗ "Hs" ∷ s ↦*{dq} r ∗
      "%Hi" ∷ ⌜ms.length = sint.nat i ∧ 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z n ∧
        (ok' = true → bs = encU64 y1 ++ encStr y2 ++ encStr y3 ++ encStr y4 ++ encU64 y5 ++ roptBytes y6 ++ cmpsBytes ys7 ++ tOpsBytes ys8 ++ tOpsBytes ys9 ++ encU64 n ++ ms.flatMap nodeBytes ++ r)⌝ : IProp GF)
      $$ [i «in» Ho Hocap Hd Hs]
  · iexists W64 0, o0, [], [], r0, ok0, s0, dq0
    iframe
    isplitl []
    · iapply BigSepL2.bigSepL2_nil.2; ipureintro; trivial
    ipureintro
    refine ⟨rfl, by word, by word, fun h => ?_⟩
    simpa using Hpre h
  wp_for HI
  wp_if_destruct
  · wp_if_destruct
    case neg =>
      have hf : ok' = false := by
        cases ok'
        · rfl
        · exact absurd rfl Hif
      subst hf
      rw [if_pos (by simp)]
      wp_auto
      ihave Hd : ownDec d r false $$ [Hd Hs]
      · unfold ownDec
        iexists s, dq
        iframe
      try wp_auto
      wp_apply wp_Bool d r false $$ [Hd] as %yp Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%rp, %okp, Hd, %Hp⟩
      try wp_auto
      wp_apply wp_Done d rp okp $$ [Hd] as %dn %Hdn
      · iframe
      iapply HΦ
      cases dn
      · ileft; ipureintro; rfl
      obtain ⟨hok, -⟩ := Hdn rfl
      obtain ⟨hf', -⟩ := Hp hok
      cases hf'
    have hok : ok' = true := GoGlobalContext.intoVal_inj_bool Hif
    subst hok
    ihave Hd : ownDec d r true $$ [Hd Hs]
    · unfold ownDec
      iexists s, dq
      iframe
    wp_apply wp_decNode d r true $$ [Hd] as %x %xm ⟨#Hx, Hd⟩
    · iframe
    icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
    unfold ownDec
    icases Hd with ⟨%s2, %dq2, Hd, Hs⟩
    try wp_auto
    wp_apply wp_slice_literal (l := [x])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o2 ⟨Ho, Hocap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists i + W64 1, o2, ys ++ [x], ms ++ [xm], r2, ok2, s2, dq2
    iframe
    isplitl []
    · iapply BigSepL2.bigSepL2_snoc.2
      isplit
      · iexact Hys
      · iexact Hx
    ipureintro
    refine ⟨by simp [Hi.1]; word, by word, by word, fun h => ?_⟩
    obtain ⟨h2a, h2b⟩ := H2 h
    rw [Hi.2.2.2 h2a, h2b]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
  ipersist Ho
  ihave Hd : ownDec d r ok' $$ [Hd Hs]
  · unfold ownDec
    iexists s, dq
    iframe
  try wp_auto
  wp_apply wp_Bool d r ok' $$ [Hd] as %yp Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%rp, %okp, Hd, %Hp⟩
  try wp_auto
  wp_apply wp_Done d rp okp $$ [Hd] as %dn %Hdn
  · iframe
  iapply HΦ
  cases dn
  · ileft; ipureintro; rfl
  obtain ⟨hokp, hnil⟩ := Hdn rfl
  obtain ⟨hok, hrp⟩ := Hp hokp
  have hn : n = W64 ms.length := by first | word | (rw [hf] at hok; exact absurd hok (by decide))
  have hbs := Hi.2.2.2 hok
  iright
  iexists ((⟨y1, y2, y3, y4, y5, y6, ys7, ys8, ys9, ms, yp⟩ : EtcdGrove.etcd_txnlin.InM))
  isplitr
  · ipureintro; refine ⟨rfl, ?_⟩; rw [hbs, hrp, hnil, hn]; simp only [inputBytes, List.append_assoc, List.append_nil]
  iunfold EtcdGrove.etcd_txnlin.inOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplit
  · iexact Ho7
  isplit
  · iexact Ho8
  isplit
  · iexact Ho9
  iexists ys
  isplit
  · iexact Ho
  · iexact Hys

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
