/-
**`fileutil.ReadDir` of the snapshot directory under its pinned claim** (F1 option 2, phase B, 2026-12-04; for
`bootstrapSnapDirClean.spec`'s `RemoveMatchFile`): `Proof/os/NsS.lean`'s `os.File.Readdirnames.wp_dirS`, with the claim
held whole in the snapshot directory's invariant and pinned by the caller (`snapPin`, `SnapDirSteps.lean`) instead of a
fraction held by the caller: each `DirReadNext` step is taken with the invariant opened (`wp_snapPin_step`, a later
credit from the iteration's pure steps), at the pinned history `h`, which the read does not change. So a name of the
claim is returned iff `h.cur` has it, as in the unpinned spec; with `snapPin_cur`, every name returned is at most 255
bytes (`ReadDir.wp_snapPin`): a claim's by the name-length fact, the others are `snap.snapDirNames`'. `ReadDir`'s body is
`fileutil.ReadDir.wp_core` (`ReadDirCore.lean`). Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDirCore
public import Proof.os.NsS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

variable [GooseExts] in
/-- A name outside the claim (`snap.snapDirNames`: `db`, `<16 hex>.snap.db`) is short. -/
theorem snapDirNames_short (b : GoString) (hb : b ∈ snap.snapDirNames) : b.length ≤ 255 := by
  unfold snap.snapDirNames at hb
  rcases List.mem_cons.1 hb with rfl | hb
  · decide
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    rw [bootSnap.snapDBName_length]; decide

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [backend.FsNoErrAll]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions]

/-- `f.Readdirnames(n)`, `n ≤ 0`, of a shared directory fd of the pinned directory `J`, not yet read: every name
returned is valid; a name of the claim is returned iff the pinned history has it, at most once; or an error. -/
theorem os.File.Readdirnames.wp_snapPin (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac)
    (R : Roots) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (J : Ino) (h : NamesH) (n : w64) (hn : sint.Z n ≤ 0) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ os.ownFile (GF := GF) f fd name dqf ∗
        os.ownOff (GF := GF) f (W64 0) ∗ osDirFdS fd J .idle ∗ snapPin sd γd img Rm J h }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Readdirnames")) (Val #n))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); os.ownFile f fd name dqf ∗
        snapPin sd γd img Rm J h ∗
        ((∃ names : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
              (∀ b, Nsd.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧
              (∀ b, Nsd.Mem b → names.count b ≤ 1) ∧ names.length ≤ 2 ^ 44⌝ ∗ sl ↦* names ∗
            osDirFdS fd J .done) ∨
         ((∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) ∗
            ∃ r0 rs, osDirFdS fd J (.reading Nsd r0 rs))) }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, #Hsi, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Hoff⟩, Hosfd, Hcl⟩
  ihave #Hf2 := Hf
  iStructNamed Hf2
  wp_auto_lc 1
  rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z n by
    rw [show sint.Z (W64 0) = 0 from rfl]; omega)]
  icombine Hf Hf' gives %hin
  cases hin
  try wp_auto
  try rw [show decide ((W64 0 : w64) = W64 0) = true from decide_eq_true rfl]
  try simp only [Bool.not_true]
  try wp_auto
  iclear Hoff
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, Hcap⟩
  simp only [go.arrayLiteralSize, List.foldl]
  obtain ⟨fresh, hfresh⟩ : ∃ b : Bool, b = true := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs : List GoString, rs = [] := ⟨_, rfl⟩
  obtain ⟨r0, -⟩ : ∃ r0 : Nat, r0 = 0 := ⟨_, rfl⟩
  ihave Hosfd : osDirFdS fd J (if fresh then .idle else .reading Nsd r0 rs) $$ [Hosfd]
  · subst hfresh; simp only [↓reduceIte]; iexact Hosfd
  generalize hsl0 : slice.mk _ _ _ = sl0
  ihave Hsl : sl0 ↦* rs.reverse $$ [Hsl]
  · subst hrs; rw [List.reverse_nil]; iexact Hsl
  ihave Hp : ⌜(fresh = true → rs = []) ∧ (fresh = false → h.next ≤ r0) ∧
      (∀ b ∈ rs, NameOk b ∧ (Nsd.Mem b → (h.cur !! b).isSome)) ∧
      (∀ b, Nsd.Mem b → rs.count b ≤ 1) ∧ rs.length ≤ 2 ^ 44⌝ $$ []
  · ipureintro; subst hrs hfresh; simp
  clear hfresh hrs hsl0
  wp_for_bind
  iloeb as IH generalizing %fresh %rs %r0 %sl0 Hp Hosfd Hsl Hcap Hcl Hlc1
  wp_for_step
  icases Hp with %Hp
  obtain ⟨hfr, hr0, hin, hcnt, hlen⟩ := Hp
  try wp_auto
  wp_stub os.fsDirReadNext.impl
  wp_bind (ExternalOp _ _ (Val _))
  iapply (wp_snapPin_step "DirReadNext" _ sd γd img Rm J h) $$ Hlc1 Hcl
  iintro %nb Hnm %hpf
  iapply wp_osDirReadNextS R fd J Nsd r0 rs fresh (DFrac.own 1) h hfr hr0 osN_snapDirN osShN_snapDirN'
    $$ Hinv Hsi Hosfd Hnm
  iintro %v Hnm ⟨%r0', %hr1, %hr2, Hv⟩
  iexists h
  iframe Hnm
  isplitr
  · ipureintro; exact hpf
  iintro Hcl -
  icases Hv with (⟨%b, %hv, Hosfd⟩ | ⟨%hv, Hosfd⟩ | ⟨%e, %hv, Hosfd⟩)
  · obtain ⟨rfl, hb, hbr, -⟩ := hv
    try wp_auto
    ihave %hsl := ownSlice_len _ _ _ $$ Hsl
    by_cases hbig : sint.Z (W64 17592186044416) ≤ sint.Z sl0.len
    · rw [decide_eq_true hbig]
      try wp_auto
      wp_for
      wp_for_post
      iframe
    rw [decide_eq_false hbig]
    have hlt' : rs.length < 2 ^ 44 := by
      rw [List.length_reverse] at hsl
      word
    wp_auto_lc 1
    wp_apply wp_slice_literal (V := GoString) [b]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ %false %(b :: rs) %r0' %sl' [] [Hosfd] [Hsl] Hcap Hcl Hlc1 HΦ Hfd [$] [$] [$] [$]
    · ipureintro
      refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_, ?_, ?_, ?_⟩
      · cases fresh
        · rw [hr1 rfl]; exact hr0 rfl
        · exact hr2 rfl
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hb, fun hm => (hbr hm).1⟩
        · exact hin x hx
      · intro x hx
        rw [List.count_cons]
        by_cases hxb : x = b
        · subst hxb
          have := (hbr hx).2
          rw [List.count_eq_zero_of_not_mem this]; simp
        · simp only [beq_iff_eq, Ne.symm hxb, ↓reduceIte, Nat.add_zero]; exact hcnt x hx
      · rw [List.length_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hosfd
    · rw [List.reverse_cons]; iexact Hsl
  · obtain ⟨rfl, hall⟩ := hv
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe
    isplitl []
    · (repeat' isplitl []) <;> iassumption
    ileft
    iexists rs.reverse
    iframe
    ipureintro
    refine ⟨rfl, fun x hx => (hin x (List.mem_reverse.1 hx)).1, fun x hx => ?_, fun x hx => ?_,
      by rw [List.length_reverse]; exact hlen⟩
    · rw [List.mem_reverse]
      exact ⟨hall x hx, fun hm => (hin x hm).2 hx⟩
    · rw [List.count_reverse]; exact hcnt x hx
  · obtain ⟨he, rfl, -⟩ := hv
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      wp_auto_lc 1
      wp_for_post
      inext
      iapply IH $$ %false %rs %r0' %sl0 [] [Hosfd] Hsl Hcap Hcl Hlc1 HΦ Hfd [$] [$] [$] [$]
      · ipureintro
        refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_, hin, hcnt, hlen⟩
        cases fresh
        · rw [hr1 rfl]; exact hr0 rfl
        · exact hr2 rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hosfd
    · rw [decide_eq_false he4]
      try wp_auto
      rw [decide_eq_false (show ¬ e = W64 0 from he)]
      try wp_auto
      wp_apply os.wp_wrapErrno_errno _ inner name e $$ Hn as %err #Herr
      wp_for_post
      iapply HΦ
      iframe
      isplitl []
      · (repeat' isplitl []) <;> iassumption
      iright
      isplitr
      · iexists e; iframe Herr; ipureintro; exact he
      iexists r0', rs
      iexact Hosfd

/-- **`ReadDir(sd)` (no option) of the pinned snapshot directory**: on success every name returned is valid and at most
255 bytes (the claim's by the name-length fact, `snapPin_cur`; the others are `snap.snapDirNames`'); the pin, `sd`'s
spine and call permission back. -/
theorem fileutil.ReadDir.wp_snapPin
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (J : Ino) (h : NamesH) (R : Roots) (dq : DFrac) (qc : Qp)
    (hshort : ∀ b, Nsd.Mem b → h.cur !! b ≠ none → b.length ≤ 255) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
        osSharedInv R ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗ snapPin sd γd img Rm J h }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #sd)) (Val #slice.nil))
    {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
        snapPin sd γd img Rm J h ∗
        ((∃ rs : List GoString, ⌜err = interface.nil ∧ ∀ b ∈ rs, NameOk b ∧ b.length ≤ 255⌝ ∗ r ↦* rs) ∨
         ⌜err ≠ interface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, #Hsi, Hp, Hperm, Hpin⟩ HΦ
  ihave #Hosp1 : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  let OkN : List GoString → Prop := fun names => (∀ b ∈ names, NameOk b) ∧
    (∀ b, Nsd.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧ (∀ b, Nsd.Mem b → names.count b ≤ 1) ∧
    names.length ≤ 2 ^ 44
  have hOk : ∀ names, OkN names → names.length ≤ 2 ^ 62 := fun names h => by
    have := h.2.2.2; omega
  have wpOpen : ∀ Φ : val → IProp GF,
      ⊢ iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R sd dq J ∗
          osCallPerm (callKey R sd) qc ∗ snapPin sd γd img Rm J h) -∗
        (∀ (f : Loc) (err : GoInterface),
          ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd sd (DFrac.own 1) ∗
              iprop(os.ownOff f (W64 0) ∗ osDirFdS fd J .idle ∗ osInv) ∗
              iprop(osSharedInv R ∗ snapPin sd γd img Rm J h ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc)) ∨
           (⌜err ≠ interface.nil⌝ ∗ iprop(True) ∗
              iprop(osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗ snapPin sd γd img Rm J h))) -∗
          Φ (PairV #f #err)) -∗
        WP (App (Val (@! os.Open)) (Val #sd)) {{ Φ }} := by
    intro Φ
    iintro ⟨#Hosp0, #Hinv, #Hsi, Hp, Hperm, Hpin⟩ HΦ
    wp_apply os.Open.wp_dirS sd R J dq qc $$ [Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
    · iframe; (repeat' isplitl []) <;> iassumption
    icases Hr with (⟨%fd, %herr, Hf, Hoff, Hfd⟩ | %herr)
    · iapply HΦ; ileft; iexists fd; iframe
      isplitr
      · ipureintro; exact herr
      isplitl [] <;> iassumption
    · iapply HΦ; iright; iframe
      ipureintro; exact herr.1
  have wpRead : ∀ (f : Loc) (fd n : w64) (Φ : val → IProp GF), ⊢ ⌜sint.Z n ≤ 0⌝ -∗
      os.ownFile f fd sd (DFrac.own 1) -∗ iprop(os.ownOff f (W64 0) ∗ osDirFdS fd J .idle ∗ osInv) -∗
      iprop(osSharedInv R ∗ snapPin sd γd img Rm J h ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc) -∗
      (∀ (r : GoSlice) (err : GoInterface), os.ownFile f fd sd (DFrac.own 1) -∗
        iprop(osInv ∗ ∃ ph, osDirFdS fd J ph) -∗
        iprop(osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗ snapPin sd γd img Rm J h) -∗
        ((∃ names : List GoString, ⌜err = interface.nil ∧ OkN names⌝ ∗ r ↦* names) ∨
         (⌜err ≠ interface.nil⌝ ∗ iprop(True))) -∗ Φ (PairV #r #err)) -∗
      WP (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Readdirnames")) (Val #n))
        {{ Φ }} := by
    intro f fd n Φ
    iintro %hn Hf ⟨Hoff, Hfd, #Hinv⟩ ⟨#Hsi, Hpin, Hp, Hperm⟩ HΦ
    wp_apply os.File.Readdirnames.wp_snapPin f fd sd (DFrac.own 1) R sd γd img Rm J h n hn
      $$ [Hf Hoff Hfd Hpin] as %r %err ⟨Hf, Hpin, Hr⟩
    · iframe; isplitl [] <;> iassumption
    icases Hr with (⟨%names, %hr, Hr, Hfd⟩ | ⟨⟨%e, %he, #Herr⟩, %r0, %rs, Hfd⟩)
    · obtain ⟨herr, h1, h2, h3, h4⟩ := hr
      iapply HΦ $$ Hf [Hfd] [Hp Hperm Hpin]
      · isplitl []
        · iassumption
        iexists _; iexact Hfd
      · iframe
      ileft; iexists names; iframe; ipureintro; exact ⟨herr, h1, h2, h3, h4⟩
    · ihave %hne := os.errnoPathErr_ne err e $$ Herr
      iapply HΦ $$ Hf [Hfd] [Hp Hperm Hpin]
      · isplitl []
        · iassumption
        iexists _; iexact Hfd
      · iframe
      iright
      isplitr
      · ipureintro; exact hne
      ipureintro; trivial
  have wpClose : ∀ (f : Loc) (fd : w64) (Φ : val → IProp GF),
      ⊢ os.ownFile f fd sd (DFrac.own 1) -∗ iprop(osInv ∗ ∃ ph, osDirFdS fd J ph) -∗
        (∀ err : GoInterface, Φ #err) -∗
        WP (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #())) {{ Φ }} := by
    intro f fd Φ
    iintro Hf ⟨#Hinv, %ph, Hfd⟩ HΦ
    wp_apply os.File.Close.wp_dirS f fd sd J ph $$ [Hf Hfd] as %err -
    · iframe; iassumption
    iapply HΦ
  ihave Hsl : slice.nil ↦*{DFrac.own 1} ([] : List GoFunc) $$ []
  · iapply ownSlice_nil
  wp_apply (fileutil.ReadDir.wp_core wp_Strings wp_Ext sd slice.nil [] [] (DFrac.own 1) _ _ _ _ _ OkN
    (fun _ => iprop(True)) (fun _ => iprop(True)) rfl hOk wpOpen wpRead wpClose)
    $$ [Hp Hperm Hpin Hsl] as %r %err ⟨-, ⟨Hp, Hperm, Hpin⟩, Hr⟩
  · iframe
    (repeat' isplitl []) <;> (first | iassumption | (iapply BigSepL.bigSepL_nil.2; iempintro))
  iapply HΦ
  iframe
  icases Hr with (⟨%names, %rs, %hr, Hr⟩ | ⟨%herr, -⟩)
  · obtain ⟨herr, ⟨h1, h2, -, -⟩, hout⟩ := hr
    ileft; iexists rs; iframe; ipureintro
    refine ⟨herr, fun b hb => ?_⟩
    obtain ⟨srt, hperm, -, hrs⟩ := hout
    have hext : fileutil.optsExt ([] : List GoString) = "" := rfl
    rw [hext, if_pos rfl] at hrs
    subst hrs
    have hbn : b ∈ names := hperm.symm.mem_iff.1 hb
    refine ⟨h1 b hbn, ?_⟩
    by_cases hN : Nsd.Mem b
    · have hs := (h2 b hN).2 hbn
      exact hshort b hN (by intro h0; rw [h0] at hs; cases hs)
    · exact snapDirNames_short b (by simpa [Nsd, NameSet.Mem] using hN)
  · iright; ipureintro; exact herr

end proof

end snapSteps
end EtcdGrove
end Perennial

end
