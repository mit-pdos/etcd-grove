/-
The proof of `Spec/os/File__TruncateAu.lean` (I3b), no `sorry`: `File__Truncate.lean`'s Löb loop, its state
`ftStateH` at half (the caller's halves of an attempt's start state) and the tie `K`, each attempt
`wp_osFtruncateStart_auW` with the supply's `os.truncAuW` for that state (the halves and `K` handed
to it), then `wp_osFtruncateFinish_au` with the commit's update; the outcome's halves
(`os.truncOutH`) and `K` re-enter the loop on `EINTR` (`os.announce_idem`, `os.rsPost_announce`, `os.rsPost_rsPost`, `os.announce_rsPost`
relate the states to `m`'s). Lean-first.
-/
module

public import Proof.os.ForLoeb
public import Spec.os.File__TruncateAuT
public import Proof.os.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- The caller's half of a landed attempt from a state that had not landed is the landing from `m`. -/
theorem os.ftDoneH_of (p : Ino) (m m0 : OsMeta) (tg : Nat) (zs : List Cands)
    (hm0 : m0 = m ∨
      ∃ tc rz, (TcKnows m tg m.size tc ∧ TcFrom m (max m.size tg) tc rz) ∧
        m0 = (m.announce (min m.size tg) (rsHi true m.size tg) tg).withTc tc rz) :
    os.ftDoneH (GF := GF) p m0 tg zs ⊢ os.ftDoneH p m tg zs := by
  have hsz : m0.size = m.size := by rcases hm0 with rfl | ⟨_, _, -, rfl⟩ <;> simp
  have hpost : ∀ tc rz, (rsPost true m0 tg tg).withTc tc rz = (rsPost true m tg tg).withTc tc rz := by
    intro tc rz
    rcases hm0 with rfl | ⟨tc0, rz0, -, rfl⟩
    · rfl
    · rw [rsPost_withTc, os.rsPost_announce]
  have hk : ∀ tc rz, TcKnows m0 tg tg tc ∧ TcFrom m0 (max m.size tg) tc rz →
      TcKnows m tg tg tc ∧ TcFrom m (max m.size tg) tc rz := by
    intro tc rz h
    rcases hm0 with rfl | ⟨tc0, rz0, h0, rfl⟩
    · exact h
    · exact ⟨TcKnows.of_announce h0.1 h.1, TcFrom.trans h.2 h0.2 (Nat.le_refl _)⟩
  unfold os.ftDoneH
  rw [hsz]
  iintro ⟨%h, ⟨%tc, %rz, %htc, Hm⟩, Hb⟩
  rw [hpost]
  isplitr
  · ipureintro; exact h
  isplitl [Hm]
  · iexists tc, rz; iframe; ipureintro; exact hk tc rz htc
  iexact Hb

/-- A further attempt after one that landed (from `rsPost true m tg tg` up to the candidates known
past the size, nothing to cut off) leaves the landing from `m`, whatever its outcome. -/
theorem os.truncOutH_again (p : Ino) (m : OsMeta) (tc0 : GMap Nat Cands) (rz0 : List Nat) (tg n : Nat) (e : w64)
    (zs : List Cands) (hzs : zs.length = tg - m.size) (h0 : TcKnows m tg tg tc0)
    (h0' : TcFrom m (max m.size tg) tc0 rz0) :
    os.truncOutH (GF := GF) p tg ((rsPost true m tg tg).withTc tc0 rz0) [] n e ∗
      osBytes p m.size (DFrac.own (1 : Qp).half) (zs.map (fun c => ((0 : w8), c))) ⊢
      os.ftDoneH p m tg zs := by
  have hgo : ∀ zs' : List Cands,
      os.ftDoneH (GF := GF) p ((rsPost true m tg tg).withTc tc0 rz0) tg zs' ∗
      osBytes p m.size (DFrac.own (1 : Qp).half) (zs.map (fun c => ((0 : w8), c))) ⊢
      os.ftDoneH p m tg zs := by
    intro zs'
    unfold os.ftDoneH
    iintro ⟨⟨-, ⟨%tc, %rz, %htc, Hm⟩, -⟩, Hb⟩
    rw [rsPost_withTc, os.rsPost_rsPost]
    isplitr
    · ipureintro; exact hzs
    isplitl [Hm]
    · iexists tc
      iexists rz
      isplitr
      · ipureintro
        exact ⟨TcKnows.of_rsPost h0 htc.1,
          TcFrom.trans htc.2 h0' (show max tg tg ≤ max m.size tg by omega)⟩
      iexact Hm
    iexact Hb
  unfold os.truncOutH
  iintro ⟨Hr, Hb⟩
  icases Hr with (⟨-, %zs', Hd⟩ | ⟨-, (⟨%zs', Hd⟩ | Hu)⟩)
  · iapply hgo zs' $$ [Hd Hb]; iframe
  · iapply hgo zs' $$ [Hd Hb]; iframe
  · unfold os.ftUndoneH os.ftDoneH
    icases Hu with ⟨⟨%tc, %rz, %htc, Hm⟩, -⟩
    simp only [OsMeta.withTc_size] at htc ⊢
    rw [announce_withTc, os.announce_rsPost]
    isplitr
    · ipureintro; exact hzs
    isplitl [Hm]
    · iexists tc, rz; iframe; ipureintro
      exact ⟨TcKnows.of_rsPost h0 htc.1,
        TcFrom.trans htc.2 h0' (show max tg tg ≤ max m.size tg by omega)⟩
    iframe

/-- An announced state's least crash size is at most the target. -/
theorem os.announce_lo_le (m : OsMeta) (lo hi tg : Nat) (tc : GMap Nat Cands) (rz : List Nat) :
    ((m.announce lo hi tg).withTc tc rz).lo ≤ tg := by
  simp only [OsMeta.withTc_lo, OsMeta.announce]; exact Nat.min_le_right _ _

/-- An announced state's least crash size. -/
theorem os.announce_lo (m : OsMeta) (lo hi tg : Nat) (tc : GMap Nat Cands) (rz : List Nat) :
    ((m.announce lo hi tg).withTc tc rz).lo = min m.lo tg := by
  simp only [OsMeta.withTc_lo, OsMeta.announce]

/-- A landed state's least crash size. -/
theorem os.rsPost_lo (tr : Bool) (m : OsMeta) (tg sz' : Nat) (tc : GMap Nat Cands) (rz : List Nat) :
    ((rsPost tr m tg sz').withTc tc rz).lo = min m.lo tg := by
  simp only [OsMeta.withTc_lo, rsPost, OsMeta.announce]

/-- A landed state's least crash size is at most the target. -/
theorem os.rsPost_lo_le (tr : Bool) (m : OsMeta) (tg sz' : Nat) (tc : GMap Nat Cands) (rz : List Nat) :
    ((rsPost tr m tg sz').withTc tc rz).lo ≤ tg := by
  simp only [OsMeta.withTc_lo, rsPost, OsMeta.announce]; exact Nat.min_le_right _ _

/-- The state of the loop, the caller's halves: no attempt landed yet (the `OsMeta` is `m`, or as
an attempt announced it; the bytes to cut off have `xs`'s values), or one did. -/
def ftStateH (p : Ino) (m : OsMeta) (tg : Nat) (xs : List ByteG) : IProp GF :=
  iprop((∃ (m0 : OsMeta) (xs0 : List ByteG),
      ⌜(m0 = m ∨ ∃ (tc : GMap Nat Cands) (rz : List Nat),
          (TcKnows m tg m.size tc ∧ TcFrom m (max m.size tg) tc rz) ∧
          m0 = (m.announce (min m.size tg) (rsHi true m.size tg) tg).withTc tc rz) ∧
        xs0.map Prod.fst = xs.map Prod.fst ∧ xs0.length = m.size - tg⌝ ∗
      osMeta p (DFrac.own (1 : Qp).half) m0 ∗ osBytes p (min m.size tg) (DFrac.own (1 : Qp).half) xs0) ∨
    ∃ zs, os.ftDoneH p m tg zs)

theorem os.File.Truncate.wp_proofAuT : os.File.Truncate.specAuT (GF := GF) (hG := hG) := by
  intro f fd name dqf sz dq d m xs K P hfd0 hwr hsz hmaps hxs hP hPa
  unfold os.truncSup
  unfold os.ownFile
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, Hosfd, Hm, Hb, HK, #Hsup⟩
  try rw [os.file_ty_eq, os.File_ty_eq]
  ihave #Hf2 := Hf
  iStructNamed Hf2
  try wp_auto
  have h1 : ¬ (sint.Z fd < sint.Z (W64 0)) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd0
  rw [decide_eq_false h1]
  try wp_auto
  have h2 : ¬ (sint.Z sz < sint.Z (W64 0)) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hsz
  rw [decide_eq_false h2]
  try wp_auto
  ihave HS : ftStateH d.ino m sz.toNat xs $$ [Hm Hb]
  · unfold ftStateH; ileft; iexists m, xs; iframe; ipureintro; exact ⟨.inl rfl, rfl, hxs⟩
  wp_for_bind
  iloeb as IH generalizing HS HK Hosfd Hfd HΦ
  wp_for_step
  unfold ftStateH
  icases HS with (⟨%m0, %xs0, %hm0, Hm, Hb⟩ | ⟨%zs, Hd⟩)
  · obtain ⟨hm0, hv, hl⟩ := hm0
    have hsz0 : m0.size = m.size := by rcases hm0 with rfl | ⟨_, _, -, rfl⟩ <;> simp
    have hmaps0 : m0.maps = m.maps := by rcases hm0 with rfl | ⟨_, _, -, rfl⟩ <;> simp
    have hk0 : ∀ tc rz, TcKnows m0 sz.toNat m.size tc ∧ TcFrom m0 (max m.size sz.toNat) tc rz →
        TcKnows m sz.toNat m.size tc ∧ TcFrom m (max m.size sz.toNat) tc rz := by
      intro tc rz h
      rcases hm0 with rfl | ⟨tc0, rz0, h0, rfl⟩
      · exact h
      · exact ⟨TcKnows.of_announce h0.1 h.1, TcFrom.trans h.2 h0.2 (Nat.le_refl _)⟩
    rw [← hsz0] at hl
    ihave Hb : osBytes d.ino (min m0.size sz.toNat) (DFrac.own (1 : Qp).half) xs0 $$ [Hb]
    · rw [hsz0]; iexact Hb
    have hP0 : P m0 := by
      rcases hm0 with rfl | ⟨tc0, rz0, -, rfl⟩
      · exact hP
      · exact hPa _ (Nat.le_of_eq (os.announce_lo _ _ _ _ _ _)) (.inl hsz0)
    ihave Hau := Hsup $$ %m0 %xs0 %hl %hP0 HK Hm Hb
    unfold os.truncAuW
    try wp_auto
    wp_stub os.fsFtruncate.impl
    wp_apply wp_osFtruncateStart_auW fd sz dq d m0 xs0 hwr hsz (by rw [hmaps0]; exact hmaps)
      hl _ $$ Hinv Hosfd Hau as %t %n %- Hosfd Hau
    wp_apply wp_osFtruncateFinish_au t d.ino sz.toNat m0 xs0 n _ $$ Hinv Hau as %e ⟨Hr, HK⟩ %hne
    rw [hsz0] at hl
    have hann : ∀ tc rz,
        (m0.announce (min m0.size sz.toNat) (rsHi true m0.size sz.toNat) sz.toNat).withTc tc rz =
        (m.announce (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat).withTc tc rz := by
      intro tc rz
      rw [hsz0]; rcases hm0 with rfl | ⟨tc0, rz0, -, rfl⟩
      · rfl
      · rw [announce_withTc, os.announce_idem]
    ihave Hr : (⌜e = 0⌝ ∗ ∃ zs, os.ftDoneH d.ino m sz.toNat zs) ∨
        (⌜e ≠ 0⌝ ∗ ((∃ zs, os.ftDoneH d.ino m sz.toNat zs) ∨
          (∃ (xs1 : List ByteG) (tc : GMap Nat Cands) (rz : List Nat),
            ⌜(xs1.map Prod.fst = xs.map Prod.fst ∧ xs1.length = m.size - sz.toNat) ∧
              (TcKnows m sz.toNat m.size tc ∧ TcFrom m (max m.size sz.toNat) tc rz)⌝ ∗
            osMeta d.ino (DFrac.own (1 : Qp).half)
              ((m.announce (min m.size sz.toNat) (rsHi true m.size sz.toNat) sz.toNat).withTc tc rz) ∗
            osBytes d.ino (min m.size sz.toNat) (DFrac.own (1 : Qp).half) xs1))) $$ [Hr]
    · unfold os.truncOutH os.ftUndoneH
      icases Hr with (⟨%he, %zs, Hd⟩ | ⟨%he, (⟨%zs, Hd⟩ | ⟨⟨%tc, %rz, %htc, Hm⟩, Hb⟩)⟩)
      · ileft; isplitr; · ipureintro; exact he
        iexists zs; iapply os.ftDoneH_of _ m m0 _ zs hm0 $$ Hd
      · iright; isplitr; · ipureintro; exact he
        ileft; iexists zs; iapply os.ftDoneH_of _ m m0 _ zs hm0 $$ Hd
      · iright; isplitr; · ipureintro; exact he
        iright; iexists rsAnn n xs0, tc, rz
        rw [hsz0] at htc
        have htc' := hk0 tc rz htc
        rw [hann tc rz, hsz0]
        iframe
        ipureintro
        refine ⟨⟨?_, by rw [rsAnn_length]; exact hl⟩, htc'⟩
        rw [← hv]; simp [rsAnn, List.map_map, Function.comp_def]
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      icases Hr with (⟨%he, -⟩ | ⟨-, HS⟩)
      · exact absurd (he4 ▸ he) (by decide)
      wp_for_post
      inext
      iapply IH $$ [HS] HK Hosfd Hfd HΦ [$] [$] [$] [$]
      icases HS with (H | ⟨%xs1, %tc, %rz, %hxs1, Hm, Hb⟩)
      · iright; iexact H
      · ileft; iexists _, xs1; iframe; ipureintro; exact ⟨.inr ⟨tc, rz, hxs1.2, rfl⟩, hxs1.1⟩
    · rw [decide_eq_false he4]
      try wp_auto
      icases Hr with (⟨%he, Hg⟩ | ⟨%he, HS⟩)
      · subst he
        rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
        simp only [Bool.not_true]
        try wp_auto
        ihave #Hokn := (EtcdGrove.fmtErrorOkOrNil_nil (GF := GF))
        ihave #Hk := (osErrKnown_nil (GF := GF))
        wp_for_post
        iapply HΦ
        iframe Hokn Hk
        iframe
        isplitl []
        · (repeat' isplitl []) <;> iassumption
        ileft
        iframe
        ipureintro; rfl
      · have he0' : ¬ e = W64 0 := he
        rw [decide_eq_false he0']
        try wp_auto
        wp_apply os.wp_wrapErrno_errno _ inner name e $$ Hn as %err #Herr
        ihave #Hok := os.errnoPathErr_fmtErrorOk err e he0' $$ Hsys Herr
        ihave %hne0 := os.errnoPathErr_ne err e $$ Herr
        ihave #Hk := osErrKnown_pathErr err e he0' $$ Herr
        ihave #Hokn := EtcdGrove.fmtErrorOkOrNil_of _ $$ Hok
        wp_for_post
        iapply HΦ
        iframe Hokn Hk
        iframe
        isplitl []
        · (repeat' isplitl []) <;> iassumption
        iright
        isplitr
        · ipureintro; exact ⟨hne0, hne he0'⟩
        icases HS with (H | ⟨%xs1, %tc, %rz, %hxs1, Hm, Hb⟩)
        · ileft; iexact H
        · iright; unfold os.ftUndoneH; iexists xs1
          isplitr
          · ipureintro; exact hxs1.1.1
          isplitl [Hm]
          · iexists tc, rz; iframe; ipureintro; exact hxs1.2
          iexact Hb
  · -- a further attempt after one that landed: a resize to the size the file has
    iunfold os.ftDoneH at Hd
    icases Hd with ⟨%hzs, ⟨%tc0, %rz0, %htc0, Hm⟩, Hbs⟩
    have hdsz : ((rsPost true m sz.toNat sz.toNat).withTc tc0 rz0).size = sz.toNat := rfl
    have hdmaps : ((rsPost true m sz.toNat sz.toNat).withTc tc0 rz0).maps = m.maps := by
      simp [rsPost]
    ihave Hb0 : osBytes d.ino (min ((rsPost true m sz.toNat sz.toNat).withTc tc0 rz0).size sz.toNat)
        (DFrac.own (1 : Qp).half) [] $$ []
    · unfold osBytes; iapply (bytesG_nil _ _ _ _).2; iempintro
    ihave Hau := Hsup $$ %((rsPost true m sz.toNat sz.toNat).withTc tc0 rz0) %([] : List ByteG)
      %(by rw [hdsz]; simp) %(hPa _ (Nat.le_of_eq (os.rsPost_lo _ _ _ _ _ _)) (.inr hdsz)) HK Hm Hb0
    unfold os.truncAuW
    try wp_auto
    wp_stub os.fsFtruncate.impl
    wp_apply wp_osFtruncateStart_auW fd sz dq d ((rsPost true m sz.toNat sz.toNat).withTc tc0 rz0) []
      hwr hsz (by rw [hdmaps]; exact hmaps) (by rw [hdsz]; simp) _ $$ Hinv Hosfd Hau
      as %t %n %- Hosfd Hau
    wp_apply wp_osFtruncateFinish_au t d.ino sz.toNat _ [] n _ $$ Hinv Hau as %e ⟨Hr, HK⟩ %hne
    ihave Hd : os.ftDoneH d.ino m sz.toNat zs $$ [Hr Hbs]
    · iapply os.truncOutH_again _ m tc0 rz0 sz.toNat n e zs hzs htc0.1 htc0.2 $$ [Hr Hbs]; iframe
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      wp_for_post
      inext
      iapply IH $$ [Hd] HK Hosfd Hfd HΦ [$] [$] [$] [$]
      iright; iexists zs; iexact Hd
    · rw [decide_eq_false he4]
      try wp_auto
      by_cases he0 : e = W64 0
      · rw [decide_eq_true he0]
        simp only [Bool.not_true]
        try wp_auto
        ihave #Hokn := (EtcdGrove.fmtErrorOkOrNil_nil (GF := GF))
        ihave #Hk := (osErrKnown_nil (GF := GF))
        wp_for_post
        iapply HΦ
        iframe Hokn Hk
        iframe
        isplitl []
        · (repeat' isplitl []) <;> iassumption
        ileft
        ipureintro; rfl
      · rw [decide_eq_false he0]
        try wp_auto
        wp_apply os.wp_wrapErrno_errno _ inner name e $$ Hn as %err #Herr
        ihave #Hok := os.errnoPathErr_fmtErrorOk err e he0 $$ Hsys Herr
        ihave %hne0 := os.errnoPathErr_ne err e $$ Herr
        ihave #Hk := osErrKnown_pathErr err e he0 $$ Herr
        ihave #Hokn := EtcdGrove.fmtErrorOkOrNil_of _ $$ Hok
        wp_for_post
        iapply HΦ
        iframe Hokn Hk
        iframe
        isplitl []
        · (repeat' isplitl []) <;> iassumption
        iright
        ipureintro; exact ⟨hne0, hne he0⟩

/-- `specAu`, from `specAuT` (the error's tree dropped). -/
theorem os.File.Truncate.wp_proofAu : os.File.Truncate.specAu (GF := GF) (hG := hG) := by
  intro f fd name dqf sz dq d m xs K P hfd0 hwr hsz hmaps hxs hP hPa
  iintro %Φ H HΦ
  iapply (os.File.Truncate.wp_proofAuT f fd name dqf sz dq d m xs K P hfd0 hwr hsz hmaps hxs hP hPa) $$ H
  iintro !> %err ⟨Hf, Hfd, HK, Hr, Hok, -⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
