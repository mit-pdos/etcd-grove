/-
The proof of `DecOutput` (`Spec/.../dist/kvremote/DecOutput.lean`): the fields' reads, in order, chained through
`decPost_elim` (the results in a loop over `decTRes` while the flag holds), then `Done`.
Each store into a field of the local `o` rebuilds the record from projections of the previous one: without a
`dsimp only` after it, the stores nest the record as deep (exponential as a tree) and the proof took over half an
hour.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.DecOutput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.NewDec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Done
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decLen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTRes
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

theorem DecOutput.wp_proof (wp_NewDec : NewDec.spec (GF := GF) (hG := hG)) (wp_Done : Dec.Done.spec (GF := GF) (hG := hG)) (wp_Int : Dec.Int.spec (GF := GF) (hG := hG)) (wp_I64 : Dec.I64.spec (GF := GF) (hG := hG)) (wp_Bool : Dec.Bool.spec (GF := GF) (hG := hG)) (wp_decLen : decLen.spec (GF := GF) (hG := hG)) (wp_decTRes : decTRes.spec (GF := GF) (hG := hG)) (wp_decKVs : decKVs.spec (GF := GF) (hG := hG)) :
    DecOutput.spec (GF := GF) (hG := hG) := by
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
  wp_apply wp_Bool d bs true $$ [Hd] as %y1 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Int d r1 ok1 $$ [Hd] as %y2 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
  try wp_auto
  try dsimp only
  wp_apply wp_I64 d r2 ok2 $$ [Hd] as %y3 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
  try wp_auto
  try dsimp only
  wp_apply wp_I64 d r3 ok3 $$ [Hd] as %y4 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r4, %ok4, Hd, %H4⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Bool d r4 ok4 $$ [Hd] as %y5 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r5, %ok5, Hd, %H5⟩
  try wp_auto
  try dsimp only
  wp_apply wp_decLen d r5 ok5 $$ [Hd] as %n Hd
  · iframe
  ihave Hd : (∃ (r : List w8) (ok' : Bool), ownDec d r ok' ∗ ⌜0 ≤ sint.Z n⌝ ∗
      ⌜ok' = true → ok5 = true ∧ r5 = encU64 n ++ r⌝ : IProp GF) $$ [Hd]
  · icases Hd with (⟨%r, %h, Hd⟩ | ⟨%r, %h, Hd⟩)
    · iexists r, true
      iframe
      ipureintro; exact ⟨h.2.2.1, fun _ => ⟨h.1, h.2.1⟩⟩
    · iexists r, false
      iframe
      ipureintro; exact ⟨h, fun h' => by cases h'⟩
  icases Hd with ⟨%r0, %ok0, Hd, %Hn, %H0⟩
  have Hpre : ok0 = true → bs = encBool y1 ++ encU64 y2 ++ encU64 y3 ++ encU64 y4 ++ encBool y5 ++ encU64 n ++ r0 := by
    intro h
    obtain ⟨h0a, h0b⟩ := H0 h
    obtain ⟨h5a, h5b⟩ := H5 h0a
    obtain ⟨h4a, h4b⟩ := H4 h5a
    obtain ⟨h3a, h3b⟩ := H3 h4a
    obtain ⟨h2a, h2b⟩ := H2 h3a
    obtain ⟨h1a, h1b⟩ := H1 h2a
    subst h1b h2b h3b h4b h5b h0b
    simp only [List.append_assoc]
  clear H0 H1 H2 H3 H4 H5
  try wp_auto
  try dsimp only
  wp_apply wp_slice_make3 (V := TRes) (W64 0) n ⟨by word, by word⟩ as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  unfold ownDec
  icases Hd with ⟨%s0, %dq0, Hd, Hs⟩
  try wp_auto
  try dsimp only
  ihave HI : (∃ (i : w64) (o : GoSlice) (ys : List TRes) (ms : List EtcdGrove.etcd_txnlin.TResM) (r : List w8) (ok' : Bool) (s : GoSlice) (dq : DFrac),
      "i" ∷ i_ptr ↦ i ∗ "Hstruct" ∷ o_ptr ↦ ({ Err' := y1, Fail' := y2, Rev' := y3, N' := y4, Ok' := y5, Res' := o, KVs' := (zero_val Output).KVs', Count' := (zero_val Output).Count', More' := (zero_val Output).More', Prev' := (zero_val Output).Prev' } : Output) ∗ "Ho" ∷ o ↦* ys ∗
      "Hocap" ∷ ownSliceCap TRes o (DFrac.own 1) ∗ "#Hys" ∷ ([∗list] a;b ∈ ys;ms, EtcdGrove.etcd_txnlin.tresOwn (GF := GF) a b) ∗
      "Hd" ∷ d ↦ ({ B' := s, Ok' := ok' } : Dec) ∗ "Hs" ∷ s ↦*{dq} r ∗
      "%Hi" ∷ ⌜ms.length = sint.nat i ∧ 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z n ∧
        (ok' = true → bs = encBool y1 ++ encU64 y2 ++ encU64 y3 ++ encU64 y4 ++ encBool y5 ++ encU64 n ++ ms.flatMap tResBytes ++ r)⌝ : IProp GF)
      $$ [i o Ho Hocap Hd Hs]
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
      have Hq : false = true → bs = encBool y1 ++ encU64 y2 ++ encU64 y3 ++ encU64 y4 ++ encBool y5 ++ (encU64 (W64 ms.length) ++ ms.flatMap tResBytes) ++ r :=
        fun h => by cases h
      ipersist Ho
      ihave Hd : ownDec d r false $$ [Hd Hs]
      · unfold ownDec
        iexists s, dq
        iframe
      try wp_auto
      try dsimp only
      wp_apply +noauto wp_decKVs d r false $$ [Hd] as %o7 %ys7 ⟨Ho7, Hd⟩
      · iframe
      ipersist Ho7
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r7, %ok7, Hd, %H7⟩
      try wp_auto
      try dsimp only
      wp_apply wp_I64 d r7 ok7 $$ [Hd] as %y8 Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r8, %ok8, Hd, %H8⟩
      try wp_auto
      try dsimp only
      wp_apply wp_Bool d r8 ok8 $$ [Hd] as %y9 Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r9, %ok9, Hd, %H9⟩
      try wp_auto
      try dsimp only
      wp_apply +noauto wp_decKVs d r9 ok9 $$ [Hd] as %o10 %ys10 ⟨Ho10, Hd⟩
      · iframe
      ipersist Ho10
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r10, %ok10, Hd, %H10⟩
      try wp_auto
      try dsimp only
      wp_apply wp_Done d r10 ok10 $$ [Hd] as %dn %Hdn
      · iframe
      try wp_auto
      iapply HΦ
      cases dn
      · ileft; ipureintro; rfl
      obtain ⟨hok, hnil⟩ := Hdn rfl
      obtain ⟨h10a, h10b⟩ := H10 hok
      obtain ⟨h9a, h9b⟩ := H9 h10a
      obtain ⟨h8a, h8b⟩ := H8 h9a
      obtain ⟨h7a, h7b⟩ := H7 h8a
      have hbs := Hq h7a
      iright
      iexists ((⟨y1, y2, y3, y4, y5, ms, ys7, y8, y9, ys10⟩ : EtcdGrove.etcd_txnlin.OutM))
      isplitr
      · ipureintro; refine ⟨rfl, ?_⟩; rw [hbs, h7b, h8b, h9b, h10b, hnil]; simp only [outputBytes, List.append_assoc, List.append_nil]
      iunfold EtcdGrove.etcd_txnlin.outOwn
      isplit
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      isplit
      · iexists ys
        isplit
        · iexact Ho
        · iexact Hys
      · isplit
        · iexact Ho7
        · iexact Ho10
    have hok : ok' = true := GoGlobalContext.intoVal_inj_bool Hif
    subst hok
    ihave Hd : ownDec d r true $$ [Hd Hs]
    · unfold ownDec
      iexists s, dq
      iframe
    wp_apply wp_decTRes d r true $$ [Hd] as %x %xm ⟨#Hx, Hd⟩
    · iframe
    icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
    unfold ownDec
    icases Hd with ⟨%s2, %dq2, Hd, Hs⟩
    try wp_auto
    try dsimp only
    wp_apply wp_slice_literal (l := [x])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o2 ⟨Ho, Hocap, -⟩
    try wp_auto
    try dsimp only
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
  have hn : n = W64 ms.length := by word
  have Hq : ok' = true → bs = encBool y1 ++ encU64 y2 ++ encU64 y3 ++ encU64 y4 ++ encBool y5 ++ (encU64 (W64 ms.length) ++ ms.flatMap tResBytes) ++ r := by
    intro h
    rw [Hi.2.2.2 h, hn]
    simp only [List.append_assoc]
  ipersist Ho
  ihave Hd : ownDec d r ok' $$ [Hd Hs]
  · unfold ownDec
    iexists s, dq
    iframe
  try wp_auto
  try dsimp only
  wp_apply +noauto wp_decKVs d r ok' $$ [Hd] as %o7 %ys7 ⟨Ho7, Hd⟩
  · iframe
  ipersist Ho7
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r7, %ok7, Hd, %H7⟩
  try wp_auto
  try dsimp only
  wp_apply wp_I64 d r7 ok7 $$ [Hd] as %y8 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r8, %ok8, Hd, %H8⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Bool d r8 ok8 $$ [Hd] as %y9 Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r9, %ok9, Hd, %H9⟩
  try wp_auto
  try dsimp only
  wp_apply +noauto wp_decKVs d r9 ok9 $$ [Hd] as %o10 %ys10 ⟨Ho10, Hd⟩
  · iframe
  ipersist Ho10
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r10, %ok10, Hd, %H10⟩
  try wp_auto
  try dsimp only
  wp_apply wp_Done d r10 ok10 $$ [Hd] as %dn %Hdn
  · iframe
  try wp_auto
  iapply HΦ
  cases dn
  · ileft; ipureintro; rfl
  obtain ⟨hok, hnil⟩ := Hdn rfl
  obtain ⟨h10a, h10b⟩ := H10 hok
  obtain ⟨h9a, h9b⟩ := H9 h10a
  obtain ⟨h8a, h8b⟩ := H8 h9a
  obtain ⟨h7a, h7b⟩ := H7 h8a
  have hbs := Hq h7a
  iright
  iexists ((⟨y1, y2, y3, y4, y5, ms, ys7, y8, y9, ys10⟩ : EtcdGrove.etcd_txnlin.OutM))
  isplitr
  · ipureintro; refine ⟨rfl, ?_⟩; rw [hbs, h7b, h8b, h9b, h10b, hnil]; simp only [outputBytes, List.append_assoc, List.append_nil]
  iunfold EtcdGrove.etcd_txnlin.outOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplit
  · iexists ys
    isplit
    · iexact Ho
    · iexact Hys
  · isplit
    · iexact Ho7
    · iexact Ho10

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
