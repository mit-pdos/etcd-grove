/- Successful signed SeekEnd and Truncate for fitting file offsets. -/
module
public import Proof.os.OffNE
public import Proof.os.File__Truncate
public import GooseLang.Ext.Fs.NoIoErrResize

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

namespace Fs
section
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

theorem wp_osFtruncateFinishNE (t : Nat) (p : Ino) (tg : Nat) (m : OsMeta) (xs : List ByteG)
    (n : Nat) (hne : FsNoErrIno) (htg : tg ≤ maxBytes) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ rsTok (L := L) true t p tg m xs n -∗
      (rsDone (L := L) true p tg tg m n -∗ Φ (#(0 : w64))) -∗
      WP (ExternalOp fsExt.name "FtruncateFinish" (Val (osTokV t))) {{ Φ }} := by
  iintro #Hinv Ht HΦ
  obtain ⟨Sio, hi, h1, -, -⟩ := hne
  iapply wp_ext_postS "FtruncateFinish" (osTokV t) (by simp [val.isPanic])
    (rsTok (L := L) true t p tg m xs n)
    (fun (st : OsState) => ∃ c, st.proc.inflight !! t = some c ∧ c.kind = rsKind true tg ∧
      c.target = tg)
    (rsTok_inflight true t p tg m xs n) (· = #(0 : w64))
    stallLoop (fun h st g e' h' st' g' ⟨c, hc, hk, htc⟩ hs => ftFinish_noErr (Sio := Sio) hi t c tg
      h st g e' h' st' g' ⟨hc, hk, htc ▸ htg⟩ hs) _ (wp_stallLoop _) _ _ $$ [Ht]
  · iapply acc_self $$ Ht
  iintro Ht
  iapply wp_osFtruncateFinish t p tg m xs n CoPset.subseteq_top $$ Hinv Ht
  iintro %e Hr %he
  have he0 : e = 0 := go.intoVal_inj he
  subst he0
  icases Hr with (⟨-, Hd⟩ | ⟨%he', -⟩)
  · iapply HΦ $$ Hd
  exact absurd rfl he'
end
end Fs

namespace EtcdGrove
section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- Relative seek with a signed displacement, including reads of a trailer.
The resulting offset must be nonnegative. -/
theorem os.File.Seek.wp_proofEndSignedNE (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o off : w64)
    (dq dqm : DFrac) (d : OsFd) (m : OsMeta) (hfd : 0 ≤ fd.toInt) (hsz : m.size ≤ 0xffffffff000)
    (h0 : 0 ≤ m.size + off.toInt) (hoff : m.size + off.toInt ≤ 0xffffffff000) (hne : FsNoErrIno) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #off))
        (Val #(W64 2)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); os.ownFile f fd name dqf ∗
        osFd fd dq d ∗ osMeta d.ino dqm m ∗
        ⌜n = W64 m.size + off ∧ err = interface.nil⌝ ∗ os.ownOff f (W64 m.size + off) }} := by
  obtain ⟨Sio, hi, h1, -, -⟩ := hne
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Ho⟩, Hosfd, Hm⟩
  icombine Hf Hf' gives %hin
  cases hin
  ihave #Hf2 := Hf
  iStructNamed Hf2
  try wp_auto
  have hfd' : ¬ sint.Z fd < sint.Z (W64 0) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd
  rw [decide_eq_false hfd']
  try wp_auto
  try wp_auto
  wp_stub os.fsFdKind.impl
  wp_apply wp_osFdKind fd dq d CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
  try wp_auto
  try rw [show decide ((W64 0 : w64) = W64 0) = true from decide_eq_true rfl]
  try simp only [Bool.not_true]
  try wp_auto
  wp_stub os.fsFstat.impl
  wp_apply wp_osFstatNE hi fd dq dqm d m CoPset.subseteq_top $$ Hinv Hosfd Hm as Hosfd Hm
  · try rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
    try simp only [Bool.not_true]
    try wp_auto
    have hm : sint.Z (W64 0x4000000000000000) = 2 ^ 62 := rfl
    have hs : sint.Z (W64 (m.size : Int)) = m.size := by
      show BitVec.toInt _ = _
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofInt]; split <;> omega
    have ho : sint.Z off = off.toInt := rfl
    have hn : sint.Z (W64 (m.size : Int) + off) = m.size + off.toInt := by
      have : (off.toInt) ≤ 0xffffffff000 := by omega
      word
    have hz : sint.Z (W64 0) = 0 := rfl
    have hS : sint.Z (W64 0xffffffff000) = 0xffffffff000 := rfl
    rw [decide_eq_false (show ¬ sint.Z (W64 (m.size : Int) + off) < sint.Z (W64 0) by
      rw [hn, hz]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int) + off) by
      rw [hm, hn]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int)) by
      rw [hm, hs]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z off by
      rw [hm, ho]; omega)]
    try wp_auto
    · rw [decide_eq_false (show ¬ sint.Z (W64 0xffffffff000) < sint.Z (W64 (m.size : Int) + off) by
        rw [hS, hn]; omega)]
      try wp_auto
      iapply HΦ
      iframe Hosfd Hm
      isplitl [Hfd]
      · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
      · isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iexists inner; iframe; iassumption

/-- No retry is needed under the no-error premise for a fitting target. -/
theorem os.File.Truncate.wp_proofNE
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sz : w64) (dq : DFrac) (d : OsFd)
    (m : OsMeta) (xs : List ByteG) (hfd0 : 0 ≤ fd.toInt) (hwr : d.writable = true)
    (hsz : 0 ≤ sz.toInt) (hxs : xs.length = m.size - sz.toNat) (hne : FsNoErrIno) (htg : sz.toNat ≤ maxBytes) :
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ osFd (GF := GF) fd dq d ∗
      osMeta (GF := GF) d.ino (DFrac.own 1) m ∗
      osBytes (GF := GF) d.ino (min m.size sz.toNat) (DFrac.own 1) xs ∗
      mcellsAny (GF := GF) m.maps (min m.size sz.toNat) (rsHi true m.size sz.toNat) }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Truncate")) (Val #sz))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ osFd fd dq d ∗
      ⌜err = interface.nil⌝ ∗ os.ftDone d.ino m sz.toNat }} := by
  unfold os.ownFile
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, Hosfd, Hm, Hb, Hc⟩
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
  wp_for_bind
  wp_for_step
  try wp_auto
  wp_stub os.fsFtruncate.impl
  wp_apply wp_osFtruncateStart fd sz dq d m xs CoPset.subseteq_top hwr hsz hxs
    $$ Hinv Hosfd Hm Hb Hc as %t %n %- Hosfd Ht
  wp_apply wp_osFtruncateFinishNE t d.ino sz.toNat m xs n hne htg $$ Hinv Ht as Hd
  try wp_auto
  wp_for_post
  ihave Hd := rsDone_ftDone d.ino m m sz.toNat n (.inl rfl) $$ Hd
  iapply HΦ
  iframe Hosfd Hd
  isplitl [Hfd]
  · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
  ipureintro; rfl

end proof
end EtcdGrove
end Perennial
