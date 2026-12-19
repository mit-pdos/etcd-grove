/- Splitting and rejoining the temporary-name row. The create attempt
keeps a half claim in the invariant, including on create-then-error. -/
module

public import Proof.os.CreateTempAttempt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpCell
public import Spec.os.OpenFileExclS

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.backend
open Iris Iris.BI Iris.ProofMode Fs

theorem tmpN_au : (↑tmpN : CoPset) ⊆ osAuMask := by
  unfold osAuMask tmpN osN osShN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "osfs") p ⟨hp, h⟩⟩,
    fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "osfsShared") p ⟨hp, h⟩⟩

section pure
variable [GooseExts]

omit [GooseExts] in
private theorem tmp_len {b : GoString} (hb : b ∈ defragTmpList) : b.length ≤ 255 := by
  obtain ⟨k, -, rfl⟩ := (mem_defragTmpList b).mp hb
  have hl := internal.strconv.fmtUint10_length_le (W64 k)
  rw [List.length_append]
  change 7 + (internal.strconv.fmtUint (W64 k) (W64 10)).length ≤ 255
  omega

theorem tmpNamesSafeB_restrict {J : Ino} {N M : NameSet} {h : NamesH} {n : Nat}
    (hs : tmpNamesSafeB J N h n) (hm : ∀ b, M.Mem b → N.Mem b) :
    tmpNamesSafeB J M (h.restrict J M) n := by
  intro b hb K hK
  let K' := fun x => K x ∨ x < n
  have he := valAfter_congr_ents (h.restrict J M) J K K' b
    (fun xe hx => ⟨Or.inl, fun ha => ha.elim id (hK xe hx)⟩)
  rw [he, NamesH.valAfter_restrict h J M K' b hb]
  exact hs b (hm b hb) K' (fun _ _ => Or.inr)

/-- A create, unlink or the source side of a rename can only replace a
temporary name by a regular file or absence. The previous outcome is
still allowed if the filesystem loses the operation. -/
theorem defragTmp_log {J : Ino} {b : GoString} {h : NamesH} {n : Nat}
    (hb : b ∈ defragTmpList) (hs : tmpNamesSafeB J (.only [b]) h n)
    (x : Nat) (e : Fs.LogEntry) (c : Ents) (hc : ∀ i : Ino, c !! b ≠ some (.dir i)) :
    tmpNamesSafeB J (.only [b]) (h.log x e c) n := by
  intro a ha K hK
  obtain rfl : a = b := List.mem_singleton.mp ha
  rcases os.valAfter_log_or h J K a x e c with hv | hv
  · rw [hv]
    exact hs a ha K (fun xe hx => hK xe (List.mem_append_left _ hx))
  · rw [hv]
    exact ⟨fun _ => hc, fun _ => tmp_len hb⟩

/-- Transfer a crash guarantee from one side of a merge. Only entries
in the common restriction are relevant to that side's names. -/
private theorem tmpNamesSafeB_transfer {J : Ino} {N : NameSet} {h h' : NamesH} {n n' : Nat}
    (hs : tmpNamesSafeB J N h n) (he : h'.restrict J N = h.restrict J N) (hn : n ≤ n') :
    tmpNamesSafeB J N h' n' := by
  have hs' := tmpNamesSafeB_restrict (M := N) hs (fun _ => id)
  rw [← he] at hs'
  intro b hb K hk
  rw [← NamesH.valAfter_restrict h' J N K b hb]
  apply hs' b hb K
  intro xe hx hl
  obtain ⟨c, hm⟩ := NamesH.restrict_ents_idx hx
  exact hk (xe.1, xe.2.1, c) hm (Nat.lt_of_lt_of_le hl hn)

end pure

section claim
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} {hlc : HasLC} [hG : HeapGS hlc GF]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
/-- Reinsert a name after unlink or rename, even when another operation
has changed the remaining claim. Keep the later of the two bounds. -/
theorem tmpPartB_merge [go.BasicIntoValInj] (R : Roots)
    (J : Ino) (N M U : NameSet) (h k : NamesH) (E : CoPset) (hE : ↑osShN ⊆ E)
    (hu : ∀ b, U.Mem b ↔ N.Mem b ∨ M.Mem b) :
    osSharedInv (GF := GF) R ∗ tmpPartB (GF := GF) J N 1 h ∗ tmpPartB (GF := GF) J M 1 k ⊢
      |={E}=> ∃ l : NamesH, tmpPartB (GF := GF) J U 1 l ∗
        ⌜l.restrict J N = h.restrict J N ∧ l.restrict J M = k.restrict J M ∧ l.next = max h.next k.next⌝ := by
  unfold tmpPartB
  iintro ⟨#Hsi, ⟨Hn, %x, #Hx, %hs⟩, Hm, %y, #Hy, %ht⟩
  imod osNames_merge R J N M U h k hu hE $$ Hsi Hn Hm with ⟨%l, Hl, %he⟩
  imodintro
  iexists l
  iframe Hl
  isplitr
  · iexists max x y
    isplitr
    · rcases Nat.le_total x y with hxy | hyx
      · rw [Nat.max_eq_right hxy]; iexact Hy
      · rw [Nat.max_eq_left hyx]; iexact Hx
    ipureintro
    intro b hb
    rcases (hu b).mp hb with hb | hb
    · exact tmpNamesSafeB_transfer hs he.1 (Nat.le_max_left x y) b hb
    · exact tmpNamesSafeB_transfer ht he.2.1 (Nat.le_max_right x y) b hb
  ipureintro; exact he
/-- Prepare an exclusive-create attempt before opening the OS atomic
update. Only the chosen name needs to be shared with the code. -/
theorem defragTmp_take [go.BasicIntoValInj] (R : Roots) (J : Ino)
    (h : NamesH) (b : GoString) (hb : b ∈ defragTmpList) (E : CoPset) (hE : ↑osShN ⊆ E) :
    let N := NameSet.only defragTmpList
    let k := h.restrict J (N.inter [b])
    osSharedInv (GF := GF) R ∗ tmpPartB (GF := GF) J N 1 h ⊢
      |={E}=> osNames J (.only [b]) (.own (1 : Qp).half) k ∗
        tmpPartB (GF := GF) J (.only [b]) (1 : Qp).half k ∗
        tmpPartB (GF := GF) J (N.diff [b]) 1 (h.restrict J (N.diff [b])) := by
  intro N k
  unfold tmpPartB
  iintro ⟨#Hsi, Hn, %n, #Hlb, %hs⟩
  have he := os.nameSet_inter_single_same N b hb
  imod osNames_split R J N [b] h hE $$ Hsi Hn with ⟨Hb, Hr⟩
  imod osNames_rekey R J _ (.only [b]) k he hE $$ Hsi Hb with Hb
  have hfrac := (osNames_frac (GF := GF) J (.only [b]) (1 : Qp).half (1 : Qp).half k).1
  rw [Qp.half_add_half] at hfrac
  icases hfrac $$ Hb with ⟨Hb, Hb'⟩
  imodintro
  iframe Hb Hb' Hr
  isplitr
  · iexists n; iframe Hlb
    ipureintro
    intro a ha
    exact tmpNamesSafeB_restrict (M := N.inter [b]) hs
      (fun a hm => ((NameSet.mem_inter _ _ a).mp hm).1) a ((he a).mpr ha)
  · iexists n; iframe Hlb
    ipureintro
    exact tmpNamesSafeB_restrict hs (fun a hm => ((NameSet.mem_diff _ _ a).mp hm).1)

def tmpAfter (J : Ino) (b : GoString) (h : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => h
  | some (x, s, i) => h.log x (crEnt J b i s) (<[b := .file i]> h.cur)

omit Of in
/-- The other half of OpenFile's crOut restores crash safety on success,
collision or error. The file metadata remains available to the caller. -/
theorem defragTmp_create [go.BasicIntoValInj] [go.Semantics] [os.Assumptions]
    (J : Ino) (b : GoString) (hb : b ∈ defragTmpList)
    (q : Qp) (h : NamesH) :
    tmpPartB (GF := GF) J (.only [b]) q h ⊢
      osNames J (.only [b]) (.own q) h ∗
        (∀ o : Option (Nat × Nat × Ino), crOut J (.only [b]) b h (.own q) o ∗ crMeta o -∗
          tmpPartB (GF := GF) J (.only [b]) q (tmpAfter J b h o) ∗ crMeta o) := by
  unfold tmpPartB
  iintro ⟨Hn, %n, #Hlb, %hs⟩
  iframe Hn
  iintro %o ⟨Hout, Hm⟩
  iframe Hm
  rcases o with _ | ⟨x, s, i⟩
  · simp only [crOut, tmpAfter]
    iframe Hout
    iexists n; iframe Hlb; ipureintro; exact hs
  simp only [crOut, tmpAfter]
  icases Hout with ⟨-, -, Hn⟩
  iframe Hn
  iexists n; iframe Hlb
  ipureintro
  apply defragTmp_log hb hs
  intro j
  rw [GMap.lookup_insert]
  simp


/-- Atomic update for the real exclusive-create spec. On an abort,
the loop gets the original ticket back. A completed attempt changes
the ticket and the member's half to the very same history. -/
theorem defragTmp_au [go.BasicIntoValInj] [go.Semantics] [os.Assumptions]
    (J : Ino) (γ : GName) (N : Namespace) (hN : ↑N ⊆ osAuMask)
    (b : GoString) (h : NamesH) :
    inv N (tmpRowB (GF := GF) J γ) ∗ ghostVar γ (1 : Qp).half (some (b, h)) ⊢
      osAUnc (osNames J (.only [b]) (.own (1 : Qp).half) h)
        (fun o => iprop(crOut J (.only [b]) b h (.own (1 : Qp).half) o ∗ crMeta o))
        (fun o => iprop(ghostVar γ (1 : Qp).half (some (b, tmpAfter J b h o)) ∗ crMeta o)) := by
  iintro ⟨#Hi, Hg⟩
  iapply osAUnc_coiter _ _ _ (ghostVar γ (1 : Qp).half (some (b, h))) $$ [] Hg
  iintro !> Hg
  unfold osAUncPre
  iintro Hnc
  imod inv_acc hN $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  iunfold tmpRowB at Hrow
  icases Hrow with ⟨%st, Hg', Ht⟩
  ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
  subst st
  isimp only [tmpContentsB] at Ht
  icases Ht with ⟨%hb, Hpart, Hr⟩
  icases defragTmp_create J b hb _ h $$ Hpart with ⟨Hn, Hback⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask \ ↑N from Iris.Std.LawfulSet.empty_subset)) with Hmc
  imodintro
  iframe Hn Hnc
  isplit
  · iintro Hn
    imod Hmc with -
    icases Hback $$ %none [Hn] with ⟨Hp, -⟩
    · isimp only [crOut, crMeta]; iframe Hn
    imod Hclose $$ [Hg' Hp Hr] with -
    · inext; iunfold tmpRowB; iexists some (b, h); iframe Hg'
      isimp only [tmpContentsB]; isimp only [tmpAfter] at Hp
      iframe Hp Hr; ipureintro; exact hb
    imodintro; iexact Hg
  iintro %o Ho
  imod Hmc with -
  icases Hback $$ %o Ho with ⟨Hp, Hm⟩
  imod ghostVar_update_halves (some (b, tmpAfter J b h o)) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Hp Hr] with -
  · inext; iunfold tmpRowB; iexists some (b, tmpAfter J b h o); iframe Hg'
    isimp only [tmpContentsB]; iframe Hp Hr; ipureintro; exact hb
  imodintro; isplitl [Hg]
  · iExactEq Hg; rfl
  iExactEq Hm; rfl
/-- Select the generated name before calling OpenFile. This is outside
the OS update, so the shared filesystem invariant is available. -/
theorem defragTmp_begin [go.BasicIntoValInj] (R : Roots) (J : Ino)
    (γ : GName) (N : Namespace) (b : GoString) (hb : b ∈ defragTmpList)
    (E : CoPset) (hN : ↑N ⊆ E) (hE : ↑osShN ⊆ E \ ↑N) :
    osSharedInv (GF := GF) R ∗ inv N (tmpRowB (GF := GF) J γ) ∗
      ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) ⊢
      |={E}=> ∃ h : NamesH, osNames J (.only [b]) (.own (1 : Qp).half) h ∗
        ghostVar γ (1 : Qp).half (some (b, h)) := by
  iintro ⟨#Hsi, #Hi, Hg⟩
  imod inv_acc hN $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  iunfold tmpRowB at Hrow
  icases Hrow with ⟨%st, Hg', Ht⟩
  ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
  subst st
  isimp only [tmpContentsB] at Ht
  icases Ht with ⟨%h, Hp⟩
  let k := h.restrict J ((NameSet.only defragTmpList).inter [b])
  imod defragTmp_take R J h b hb _ hE $$ [$Hsi $Hp] with ⟨Hcode, Hp, Hr⟩
  imod ghostVar_update_halves (some (b, k)) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Hp Hr] with -
  · inext; iunfold tmpRowB; iexists some (b, k); iframe Hg'
    isimp only [tmpContentsB]
    isplitr; · ipureintro; exact hb
    isplitl [Hp]; · iExactEq Hp; rfl
    iexists _; iexact Hr
  imodintro
  iexists k; iframe Hg; iExactEq Hcode; rfl

/-- Rejoin on a collision, after removal or after the successful rename.
Even a leftover regular file is safe. The next attempt uses O_EXCL. -/
theorem defragTmp_end [go.BasicIntoValInj] (R : Roots) (J : Ino)
    (γ : GName) (N : Namespace) (b : GoString) (h hcode : NamesH)
    (E : CoPset) (hN : ↑N ⊆ E) (hE : ↑osShN ⊆ E \ ↑N) :
    osSharedInv (GF := GF) R ∗ inv N (tmpRowB (GF := GF) J γ) ∗
      osNames J (.only [b]) (.own (1 : Qp).half) hcode ∗
      ghostVar γ (1 : Qp).half (some (b, h)) ⊢
      |={E}=> ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) := by
  iintro ⟨#Hsi, #Hi, Hcode, Hg⟩
  imod inv_acc hN $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  iunfold tmpRowB at Hrow
  icases Hrow with ⟨%st, Hg', Ht⟩
  ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
  subst st
  isimp only [tmpContentsB] at Ht
  icases Ht with ⟨%hb, Hp, %k, Hr⟩
  iunfold tmpPartB at Hp
  icases Hp with ⟨Hn, Hfacts⟩
  ihave %hagree := osNames_agree J (.only [b]) _ _ h hcode $$ Hn Hcode
  subst hcode
  have hf := (osNames_frac (GF := GF) J (.only [b]) (1 : Qp).half (1 : Qp).half h).2
  rw [Qp.half_add_half] at hf
  ihave Hfull := hf $$ [$Hn $Hcode]
  imod tmpPartB_merge R J _ _ (.only defragTmpList) h k _ hE
    (os.nameSet_merge_single _ b hb) $$ [$Hsi $Hr Hfull Hfacts] with ⟨%l, Ht, -⟩
  · iunfold tmpPartB; iframe Hfull Hfacts
  imod ghostVar_update_halves (none : Option (GoString × NamesH)) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Ht] with -
  · inext; iunfold tmpRowB; iexists none; iframe Hg'
    isimp only [tmpContentsB]; iexists l; iexact Ht
  imodintro; iexact Hg

end claim

section attempt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} {hlc : HasLC} [hG : HeapGS hlc GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [sem : go.Semantics] [os.Assumptions]

open Iris.ProgramLogic Iris.Std

/-- One attempt in CreateTemp's loop. Keep the chosen claim split on
success for the copy and rename. On error the idle ticket is reusable
immediately, including for another attempt at the same name. -/
theorem wp_defragTmp_attempt (hOpen : os.OpenFile.specCreateExclSnc (GF := GF) (hG := hG))
    (R : Roots) (dir b : GoString) (J : Ino) (dq : DFrac) (qc : Qp)
    (γ : GName) (N : Namespace) (hN : ↑N ⊆ osAuMask) (hb : b ∈ defragTmpList)
    (flag : w64) (perm : w32) (hx : OpenExclOk (flag ||| W64 0x80000).toNat)
    (hpm : perm &&& W32 0o600 = W32 0o600) (hok : NameOk b) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv (GF := GF) R ∗
        osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗ inv N (tmpRowB (GF := GF) J γ) ∗
        ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child dir b))) (Val #flag)) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq J ∗
        osCallPerm (callKey R dir) qc ∗
        ((∃ (fd : w64) (x s : Nat) (i : Ino) (h' : NamesH), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧
              h'.cur !! b = some (.file i) ∧ PathFits (child dir b)⌝ ∗
            osNames J (.only [b]) (.own (1 : Qp).half) h' ∗ ghostVar γ (1 : Qp).half (some (b, h')) ∗
            osLogged x (crEnt J b i s) ∗ osMeta i (.own 1) newMeta ∗
            os.ownFile f fd (child dir b) (.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) ∗
          ⌜err ≠ interface.nil ∧ f = null⌝ ∗ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }} := by
  have hE : (↑osShN : CoPset) ⊆ ⊤ \ ↑N := by
    intro x hx
    exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun he => (LawfulSet.mem_diff.1 (hN x he)).2 hx⟩
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hc, #Hi, Hg⟩ HΦ
  iapply fupd_wp
  imod defragTmp_begin R J γ N b hb ⊤ CoPset.subseteq_top hE $$ [$Hsi $Hi $Hg] with ⟨%h, Hn, Hg⟩
  ihave Hau := defragTmp_au J γ N hN b h $$ [$Hi $Hg]
  imodintro
  iapply wp_fupd
  wp_apply hOpen dir b flag perm R J dq h (1 : Qp).half (1 : Qp).half qc
      (fun o => iprop(ghostVar γ (1 : Qp).half (some (b, tmpAfter J b h o)) ∗ crMeta o))
      hx hok (Qp.half_add_half 1) hpm
    $$ [$Hpkg $Hos $Hsi $Hp $Hc $Hn $Hau] as %f %err ⟨Hp, Hc, %o, ⟨Hg, Hm⟩, Ho, -, Hres⟩
  icases Hres with (⟨%fd, %x, %s, %i, %he, Hf, Hoff, Hfd⟩ | Herr)
  · obtain ⟨he, hfd, rfl, hf⟩ := he
    isimp only [crOut] at Ho
    isimp only [crMeta] at Hm
    icases Ho with ⟨-, Hl, Hn⟩
    imodintro
    iapply HΦ
    iframe Hp Hc
    ileft
    iexists fd, x, s, i, tmpAfter J b h (some (x, s, i))
    iframe Hg Hl Hm Hf Hoff Hfd
    isimp only [tmpAfter]; iframe Hn
    ipureintro; exact ⟨he, hfd, by simp [NamesH.log], hf⟩
  ihave Hn : osNames J (.only [b]) (.own (1 : Qp).half) (tmpAfter J b h o) $$ [Ho]
  · rcases o with _ | ⟨x, s, i⟩
    · iExactEq Ho; rfl
    · isimp only [crOut] at Ho
      icases Ho with ⟨-, -, Hn⟩; iExactEq Hn; rfl
  imod defragTmp_end R J γ N b _ _ ⊤ CoPset.subseteq_top hE $$ [$Hsi $Hi $Hn $Hg] with Hg
  imodintro
  iapply HΦ
  iframe Hp Hc
  iright; iframe Hg Herr

end attempt
end Perennial.EtcdGrove.backend

end
