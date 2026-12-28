/-
**A graceful restart pins the snapshot directory again** (2026-12-28; the etcd fix `rafthttp.Transport.Stop` waits for the
snapshot receives). While the member runs, each call that writes the snapshot directory holds a share of its open pin
(`snapDirShare`, `rafthttp/Net.lean`) for the call's whole run. A stop gives them all back, and the next incarnation's
`bootstrapSnapshot` pins the directory with them, as a crash restart's prefix has it pinned from the start:

* `snapPinG`: the pinned handle, a pin with the accessor law `PinOpenLaw` (`snapPinG_openLaw`), so that the prefix's two
  calls are proved over it as over `snapPin` (`bootstrapSnapDirClean.touch_holdsP`, `remove_holdsP`);
* `snapDirG_pin`: every share and the defragmentation's temporary names (`snap.defragTmpOwn`, the stop slot's) give it:
  the names go back into the claim, because the prefix may remove files of those names;
* `snapPinG_unpin`: the prefix's end gives both back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepR
public import GooseLang.Ext.Fs.TreeSharedRoots
public import GooseLang.Ext.Fs.PathAgree
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalFs backend etcd_dist.Skel

/-- What the claims `h1` on `N` and `h2` on `N'` know of the crashes, the merged claim `h` knows. -/
theorem snapNamesSafe_merge [GooseExts] {J : Ino} {N N' N'' : NameSet} {h h1 h2 : NamesH} {n1 n2 : Nat}
    (hN : ∀ b, N''.Mem b ↔ N.Mem b ∨ N'.Mem b)
    (e1 : h.restrict J N = h1.restrict J N) (e2 : h.restrict J N' = h2.restrict J N')
    (s1 : snapNamesSafe J N h1 n1) (s2 : snapNamesSafe J N' h2 n2) :
    snapNamesSafe J N'' h (max n1 n2) := by
  have key : ∀ (M : NameSet) (h0 : NamesH) (n0 : Nat), h.restrict J M = h0.restrict J M → n0 ≤ max n1 n2 →
      snapNamesSafe J M h0 n0 → ∀ b, M.Mem b → CrashLeaves h J b (fun v =>
        (b ≠ go!".touch" → ∀ i : Ino, v ≠ some (.dir i)) ∧ (v ≠ none → b.length ≤ 255)) (max n1 n2) := by
    intro M h0 n0 e hn hs b hb K hK
    let K' := fun x => K x ∨ x < n0
    have hs' := hs b hb K' (fun _ _ => Or.inr)
    have e1 : h0.valAfter J K' b = h.valAfter J K' b := by
      rw [← NamesH.valAfter_restrict h0 J M K' b hb, ← e, NamesH.valAfter_restrict h J M K' b hb]
    have e2 : h.valAfter J K b = h.valAfter J K' b :=
      valAfter_congr_ents h J K K' b (fun xe hx => ⟨Or.inl, fun ha => ha.elim id
        (fun hlt => hK xe hx (Nat.lt_of_lt_of_le hlt hn))⟩)
    rw [e1] at hs'
    rw [e2]
    exact hs'
  intro b hb
  rcases (hN b).1 hb with hb | hb
  · exact key N h1 n1 e1 (Nat.le_max_left _ _) s1 b hb
  · exact key N' h2 n2 e2 (Nat.le_max_right _ _) s2 b hb

section pin
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [backend.FsNoErrAll]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The carve undone**: the open arm's claim and the defragmentation's names are the whole claim again, at a history
whose `.touch` is the open arm's. -/
theorem snapDirOwnAtC_merge (sd : GoString) (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑osShN ⊆ E) :
    snap.snapDirOwnAtC (snap.snapDBPath sd) J h ∗ snapTouchOwn (GF := GF) h ∗ snap.defragTmpOwn sd ⊢
      |={E}=> ∃ h' : NamesH, snap.snapDirOwnAt (snap.snapDBPath sd) J h' ∗ snapTouchOwn h' := by
  iintro ⟨Hd, Hto, Ht⟩
  iunfold snap.snapDirOwnAtC at Hd
  iunfold snap.snapDirOwnAtX at Hd
  iunfold snap.defragTmpOwn at Ht
  irevert Hd Ht
  rw [backend.onFs_eq, backend.onFs_eq]
  iintro ⟨%d, %R, %q, %qc, %n, %hp, #Hos, #Hsi, Hp, Hc, Hn, #Hlb, %hnd, %hsh⟩
    ⟨%R', %q', %qc', %J', %ht, %n', -, #Hsi', Hp', -, Hn', #Hlb', %hnd', %hsh'⟩
  have hd : sd = d := List.append_cancel_right (congrFun hp 0)
  subst d
  imod osSharedInv_roots R E hE $$ Hsi with #Hr
  imod osSharedInv_roots R' E hE $$ Hsi' with #Hr'
  ihave %hj := osPathS_agree_roots R R' sd _ _ J J' $$ Hr Hr' Hp Hp'
  subst hj
  have hN : ∀ b, (NameSet.except snap.snapDirNames).Mem b ↔
      otherSnapNames.Mem b ∨ (NameSet.only defragTmpList).Mem b := by
    intro b
    change b ∉ snap.snapDirNames ↔ b ∉ snap.snapDirNames ++ defragTmpList ∨ b ∈ defragTmpList
    constructor
    · intro hb
      by_cases hd : b ∈ defragTmpList
      · exact Or.inr hd
      · exact Or.inl fun ha => (List.mem_append.1 ha).elim hb hd
    · rintro (hb | hb)
      · exact fun ha => hb (List.mem_append.2 (Or.inl ha))
      · exact (defragTmp_props hb).1
  imod osNames_merge R J (.except (snap.snapDirNames ++ defragTmpList)) (.only defragTmpList) (.except snap.snapDirNames) h ht hN hE
    $$ Hsi Hn Hn' with ⟨%h', Hn, %hm⟩
  obtain ⟨e1, e2, -⟩ := hm
  have e1 : h'.restrict J otherSnapNames = h.restrict J otherSnapNames := e1
  have hs : snapNamesSafe J (.except snap.snapDirNames) h' (max n n') :=
    snapNamesSafe_merge hN e1 e2
      (fun b hb K hK => ⟨fun htc => hnd b hb htc K hK, hsh b hb K hK⟩)
      (fun b hb K hK => ⟨fun _ => hnd' b hb K hK, hsh' b hb K hK⟩)
  have htc : h'.cur !! go!".touch" = h.cur !! go!".touch" := by
    rw [← restrict_touch h' J, e1, restrict_touch h J]
  ihave #Hlbm : osCommitLb (max n n') $$ []
  · rcases Nat.le_total n n' with hle | hle
    · rw [Nat.max_eq_right hle]; iexact Hlb'
    · rw [Nat.max_eq_left hle]; iexact Hlb
  imodintro
  iexists h'
  isplitr [Hto]
  · unfold snap.snapDirOwnAt
    rw [backend.onFs_eq]
    iexists sd, R, q, qc, max n n'
    iframe Hos Hsi Hp Hc Hn Hlbm
    ipureintro
    exact ⟨hp, fun b hb ht K hK => (hs b hb K hK).1 ht, fun b hb K hK => (hs b hb K hK).2⟩
  · iapply snapTouchOwn_congr h h' htc $$ Hto

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [backend.FsNoErrAll] [go.BasicIntoValInj] in
/-- **A graceful restart's pinned handle** (2026-12-28): the open handle's invariant (its marker `snapDirOpen γl` is
persistent, so no crash home is told anything new) with the pin's half at `(J, h)`. -/
def snapPinG (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (J : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ γt γk γl : GName, inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) ∗ snapDirOpen γl ∗
    ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt))

/-- `snapPinG` is a pin (`snapPinK_open`). -/
theorem snapPinG_openLaw (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    PinOpenLaw snapDirN sd (snapPinG (GF := GF) sd γd γh img Rm) := by
  refine ⟨osN_snapDirN, osShN_snapDirN', ?_⟩
  intro J h E hE
  unfold snapPinG
  iintro Hlc ⟨%γt, %γk, %γl, #Hinv, #Ho, Hh⟩ Hnc
  imod snapPinK_open sd γd γt γk γl γh img Rm J h E hE $$ Hlc Hinv Hh
    with ⟨%R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hf, Hcl⟩
  imodintro
  iframe Hnc
  iexists R, q, qc, n
  iframe Hos Hsh Hp Hc Hn Hlb
  isplitr; · ipureintro; exact hf
  iintro %h' %q' %qc' %hf' Hp Hc Hn
  imod Hcl $$ %h' %q' %qc' %hf' Hp Hc Hn with Hh
  imodintro
  iexists γt, γk, γl
  iframe Hinv Ho Hh

/-- **Every share pins the directory** (2026-12-28): no writer runs, so the open claim is taken back whole, with the
defragmentation's names, and pinned at its history. -/
theorem snapDirG_pin (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (E : CoPset) (hE : ↑snapDirN ⊆ E) (hS : ↑osShN ⊆ E \ ↑snapDirN) :
    ⊢ £ 1 -∗ snapDirInvG (GF := GF) sd γd γh img Rm -∗ snapDirTrk γh (1 : Qp).half -∗ snap.defragTmpOwn sd ={E}=∗
      ∃ (J : Ino) (h : NamesH), snapPinG sd γd γh img Rm J h ∗ snapTouchOwn h := by
  iintro Hlc #Hg Hh Ht
  iunfold snapDirInvG at Hg
  icases Hg with ⟨%γt, %γk, %γl, #Hinv, #Ho⟩
  iunfold snapDirTrk at Hh
  imod snapDirInv_acc γh hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later (E := E \ ↑snapDirN) $$ Hlc Hi with Hi
  iunfold snapDirInvK at Hi
  icases Hi with ⟨⟨%J, %h, Harm⟩, Hb⟩
  icases Harm with (⟨-, Hh0⟩ | ⟨Hd, -, Hh0, Hto⟩)
  · ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hh Hh0
    cases Heq
  imod snapDirOwnAtC_merge sd J h (E \ ↑snapDirN) hS $$ [$Hd $Hto $Ht] with ⟨%h', Hd, Hto⟩
  imod ghostVar_update_halves (some (J, h') : SnapPinSt) γh _ _ $$ Hh Hh0 with ⟨Hh, Hh0⟩
  imod Hclose $$ [Hd Hh0 Hb] with -
  · inext
    iunfold snapDirInvK
    iframe Hb
    iexists J, h'
    ileft
    iframe Hd Hh0
  imodintro
  iexists J, h'
  iframe Hto
  iunfold snapPinG
  iexists γt, γk, γl
  iframe Hinv Ho Hh

/-- **The graceful prefix's end**: the directory open again, with every share and the defragmentation's names. -/
theorem snapPinG_unpin (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑snapDirN ⊆ E) (hS : ↑osShN ⊆ E \ ↑snapDirN) :
    ⊢ £ 1 -∗ snapPinG (GF := GF) sd γd γh img Rm J h -∗ snapTouchOwn h ={E}=∗
      snapDirInvG sd γd γh img Rm ∗ snapDirTrk γh (1 : Qp).half ∗ snap.defragTmpOwn sd := by
  unfold snapPinG
  iintro Hlc ⟨%γt, %γk, %γl, #Hinv, #Ho, Hh⟩ Hto
  imod snapDirInv_acc γh hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later (E := E \ ↑snapDirN) $$ Hlc Hi with Hi
  iunfold snapDirInvK at Hi
  icases Hi with ⟨⟨%J0, %h0, Harm⟩, Hb⟩
  icases Harm with (⟨Hd, Hh0⟩ | ⟨-, -, Hh0, -⟩)
  rotate_left
  · ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hh Hh0
    cases Heq
  ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hh Hh0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj Heq)
  imod carveIdle (G := hG.goose_globalGS) hG.goose_localGS sd J h inferInstance (E \ ↑snapDirN) hS $$ Hd with ⟨Hd, Ht⟩
  imod ghostVar_update_halves (none : SnapPinSt) γh _ _ $$ Hh Hh0 with ⟨Hh, Hh0⟩
  imod Hclose $$ [Hd Hh0 Hb Hto] with -
  · inext
    iunfold snapDirInvK
    iframe Hb
    iexists J, h.restrict J otherSnapNames
    iright
    iframe Hd Ho Hh0
    iapply snapTouchOwn_congr h _ (restrict_touch h J) $$ Hto
  imodintro
  iframe Ht
  iunfold snapDirTrk
  iframe Hh
  iunfold snapDirInvG
  iexists γt, γk, γl
  iframe Hinv Ho

/-- **Half of the outside shares tracked, the others are too** (2026-12-28): the directory is not kept open for good
(`snapDirKept`), because that would put more than the whole pin outside a tracked quarter. -/
theorem snapDirTrk_all (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (E : CoPset) (hE : ↑snapDirN ⊆ E) (hK : ↑snapKeptN ⊆ E \ ↑snapDirN) :
    ⊢ £ 1 -∗ snapDirInvG (GF := GF) sd γd γh img Rm -∗ snapDirTrk γh (1 : Qp).half.half -∗
      snapDirShare γh (1 : Qp).half.half ={E}=∗ snapDirTrk γh (1 : Qp).half := by
  iintro Hlc #Hg Ht Hs
  iunfold snapDirShare at Hs
  icases Hs with (Hs | #Hk)
  · imodintro
    iunfold snapDirTrk at Ht Hs
    iunfold snapDirTrk
    iapply (ghostVar_split_half γh (1 : Qp).half (none : SnapPinSt)).2
    iframe Ht Hs
  iunfold snapDirInvG at Hg
  icases Hg with ⟨%γt, %γk, %γl, #Hinv, -⟩
  imod snapDirInv_acc γh hE $$ Hinv with ⟨Hi, -⟩
  imod lc_fupd_elim_later (E := E \ ↑snapDirN) $$ Hlc Hi with Hi
  iunfold snapDirKept at Hk
  imod inv_acc hK $$ Hk with ⟨>Ho, -⟩
  iunfold snapDirTrk at Ht Ho
  iunfold snapDirInvK at Hi
  icases Hi with ⟨⟨%J, %h, Harm⟩, -⟩
  icases Harm with (⟨-, Hh0⟩ | ⟨-, -, Hh0, -⟩)
  · ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Ht Hh0
    cases Heq
  ihave Hw := (ghostVar_split_half γh 1 (none : SnapPinSt)).2 $$ [$Ho $Hh0]
  ihave %hv := ghostVar_valid_2 _ _ _ _ _ $$ Hw Ht
  exfalso
  have h1 := hv.1
  exact absurd h1 (by
    intro h
    have h' : ((1 : Qp) + (1 : Qp).half.half).val ≤ 1 := h
    have hp := ((1 : Qp).half.half).property
    simp at h'
    grind)

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [backend.FsNoErrAll] [go.BasicIntoValInj] in
/-- **A graceful restart's prefix** (exclusive): the directory pinned, at some directory and history, with the leftover
probe file: the handle its two calls are proved over (`bootstrapSnapDirCleanOpen.spec`). -/
def snapDirPinG (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) : IProp GF :=
  iprop(∃ (γh : GName) (J : Ino) (h : NamesH), snapPinG sd γd γh img Rm J h ∗ snapTouchOwn h)

/-- **The open directory, lent whole, pinned** (`snapDirG_pin`). -/
theorem snapDirReopen_pin (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (C : IProp GF) :
    ⊢ £ 1 -∗ £ 1 -∗ snapDirReopen (GF := GF) sd γd img Rm C -∗ |NC={⊤}=>
      snapDirPinG sd γd img Rm ∗ (snap.defragTmpOwn sd -∗ C) := by
  have hS : (↑osShN : CoPset) ⊆ ⊤ \ ↑snapDirN := osShN_snapDirN_top
  have hK : (↑snapKeptN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
    unfold snapKeptN snapDirN
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun h => ndot_ne_disjoint nroot (by decide : "snap_dir_kept" ≠ "rafthttp_snap_dir") p ⟨hp, h⟩⟩
  unfold snapDirReopen
  iintro Hlc1 Hlc2 ⟨#Hi, Ha, Ht, HC⟩ Hnc
  iunfold snapDirInvH at Hi
  icases Hi with ⟨%γh, #Hi⟩
  iunfold snapDirAll at Ha
  icases Ha with ⟨%γh', %sd', %img', %Rm', #Hi', Htr, Hs⟩
  imod snapDirInvG_agree sd sd' γd γh γh' img img' Rm Rm' ⊤ CoPset.subseteq_top $$ Hi Hi' Hnc with ⟨Hnc, %he⟩
  subst he
  imod snapDirTrk_all sd γd γh img Rm ⊤ CoPset.subseteq_top hK $$ Hlc1 Hi Htr Hs with Htr
  imod snapDirG_pin sd γd γh img Rm ⊤ CoPset.subseteq_top hS $$ Hlc2 Hi Htr Ht with ⟨%J, %h, Hp, Hto⟩
  imodintro
  iframe Hnc HC
  iunfold snapDirPinG
  iexists γh, J, h
  iframe Hp Hto

/-- **The graceful prefix's end**: the open handle, every share and the defragmentation's names back. -/
theorem snapDirPinG_open (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    ⊢ £ 1 -∗ snapDirPinG (GF := GF) sd γd img Rm ={⊤}=∗
      snapDirInvH sd γd img Rm ∗ snapDirAll γd ∗ snap.defragTmpOwn sd := by
  unfold snapDirPinG
  iintro Hlc ⟨%γh, %J, %h, Hp, Hto⟩
  imod snapPinG_unpin sd γd γh img Rm J h ⊤ CoPset.subseteq_top osShN_snapDirN_top $$ Hlc Hp Hto
    with ⟨#Hi, Htr, Ht⟩
  imodintro
  iframe Ht
  isplitr
  · iunfold snapDirInvH; iexists γh; iexact Hi
  iapply snapDirAll_intro sd γd γh img Rm
  iframe Hi Htr

end pin

section free
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `snapDirReopen_pin` at the program's file extension: without one, the lent names are `False`. -/
theorem snapDirReopen_pinF (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (C : IProp GF) :
    ⊢ £ 1 -∗ £ 1 -∗ snapDirReopen (GF := GF) sd γd img Rm C -∗ |NC={⊤}=>
      snapDirPinG sd γd img Rm ∗ (snap.defragTmpOwn sd -∗ C) := by
  rcases hfs : backend.theFs GF with _ | c
  · unfold snapDirReopen snap.defragTmpOwn backend.onFs
    rw [hfs]
    iintro - - ⟨-, -, Ht, -⟩ -
    iexfalso; iexact Ht
  obtain ⟨S, ok, has, ne⟩ := c
  letI := S; letI := ok; letI := has; letI := ne
  exact snapDirReopen_pin sd γd img Rm C

/-- `snapDirPinG_open` at the program's file extension: without one, the leftover `.touch`'s ownership is `False`. -/
theorem snapDirPinG_openF (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    ⊢ £ 1 -∗ snapDirPinG (GF := GF) sd γd img Rm ={⊤}=∗
      snapDirInvH sd γd img Rm ∗ snapDirAll γd ∗ snap.defragTmpOwn sd := by
  rcases hfs : backend.theFs GF with _ | c
  · unfold snapDirPinG snapTouchOwn backend.onFs
    rw [hfs]
    iintro - ⟨%γh, %J, %h, -, Ht⟩
    iexfalso; iexact Ht
  obtain ⟨S, ok, has, ne⟩ := c
  letI := S; letI := ok; letI := has; letI := ne
  exact snapDirPinG_open sd γd img Rm

end free

end snapSteps
end EtcdGrove
end Perennial
