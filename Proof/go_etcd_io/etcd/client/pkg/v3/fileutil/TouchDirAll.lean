/-
`fileutil.TouchDirAll` and `CreateDirAll` over `fsExt`: proofs (W4/W13 of `notes/wal-fsext-plan.md`),
over their callees' specs (`Exist`, `syncDir`, `os.MkdirAll.specS`, `IsDirWriteable`, `CheckDirPermission`,
`filepath`'s `Clean`/`Dir`, `zap`'s `Error`/`Warn`, `ReadDir`) and the two above-root hypotheses
(`os.Stat.specAboveRoot`, `syncDir.specAboveRoot`: the `Exist` loop may climb past the root). `TouchDirAll`'s one
spec has two cases (hNS H7, N2): an absent name (`touchAbsent`) and an existing directory (`touchDir`, until then
`TouchDirAllExisting.lean`'s `wp_proofExisting`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Spec.os.MkdirAll
public import Spec.path.filepath.Clean
public import Spec.path.filepath.Dir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchLemmas
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas
public import GooseLang.Ext.Fs.TreeSharedCoh
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllLemmas
public import Proof.os.NamesLend
public import Proof.os.StatNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [bivi : go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

/-- An entry of a claim writing a name of `N` is an entry of its restriction to `N`. -/
private theorem restrict_ents_of {h : NamesH} {j : Ino} {N : NameSet} {xe : Nat × LogEntry × Ents}
    (hx : xe ∈ h.ents) {b : GoString} (hb : N.Mem b) (hw : xe.2.1.op.Writes j b) :
    (xe.1, xe.2.1, restrictN N xe.2.2) ∈ (h.restrict j N).ents := by
  classical
  unfold NamesH.restrict
  exact List.mem_map.2 ⟨xe, List.mem_filter.2 ⟨hx, decide_eq_true ⟨b, hb, hw⟩⟩, rfl⟩

/-- An entry of a restriction is an entry of the claim, at the same index. -/
private theorem ents_of_restrict {h : NamesH} {j : Ino} {N : NameSet} {xe : Nat × LogEntry × Ents}
    (hx : xe ∈ (h.restrict j N).ents) : ∃ xe' ∈ h.ents, xe'.1 = xe.1 := by
  unfold NamesH.restrict at hx
  obtain ⟨xe', hxe, he⟩ := List.mem_map.1 hx
  exact ⟨xe', (List.mem_filter.1 hxe).1, by rw [← he]⟩

/-- A probe's steps keep a bound on the entries writing a name but `.touch` (`touchOk`: a step writes only `.touch`). -/
private theorem touchOk_pin (J : Ino) (n : Nat) (h h' : NamesH) (hok : touchOk J h h')
    (hP : ∀ xe ∈ h.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n) :
    ∀ xe ∈ h'.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n := by
  rcases hok with rfl | ⟨x, e, c, rfl, -, -, hw, -, -⟩
  · exact hP
  intro xe hxe b hb hwb
  simp only [NamesH.log, List.mem_append, List.mem_singleton] at hxe
  rcases hxe with hxe | rfl
  · exact hP xe hxe b hb hwb
  · exact absurd (hw b hwb) hb

/-- `osAUnc`'s result weakened (coinduction; as the WAL's `osAUnc_mono`). -/
private theorem osAUnc_mono' {A : Type} (α : IProp GF) (β Q Q' : A → IProp GF) :
    ⊢ □ (∀ o, Q o -∗ Q' o) -∗ osAUnc α β Q -∗ osAUnc α β Q' := by
  iintro #HQ Hau
  iapply osAUnc_coiter α β Q' (osAUnc α β Q) $$ [] Hau
  iintro !> Hau
  ihave Hp := osAUnc_unfold α β Q $$ Hau
  unfold osAUncPre
  iintro Hnc
  imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
  imodintro
  iframe Hα Hnc
  isplit
  · icases Hcl with ⟨Hcl, -⟩
    iexact Hcl
  · icases Hcl with ⟨-, Hcl⟩
    iintro %o Hb
    imod Hcl $$ %o Hb with HQo
    imodintro
    iapply HQ $$ HQo

/-- A probe's lender, its state pinned with the bound on the entries writing a name but `.touch` (`touchOk_pin`). -/
private theorem touchLend_pin (J : Ino) (N : NameSet) (r : Qp) (Ld : NamesH → IProp GF) (n : Nat) :
    osNamesLend (GF := GF) J N r (touchOk J) Ld ⊢
      osNamesLend J N r (touchOk J) (fun h => iprop(Ld h ∗
        ⌜∀ xe ∈ h.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n⌝)) := by
  unfold osNamesLend
  iintro #HL !> %A %h %β %β' %hn %hsplit ⟨HLd, %hP⟩
  have hs' : ∀ o, β o ⊢ iprop(⌜touchOk J h (hn o)⌝ ∗ osNames J N (DFrac.own r) (hn o) ∗
      (β' o ∗ ⌜touchOk J h (hn o)⌝)) := fun o => (hsplit o).trans (by
    iintro ⟨%hok, Hn, Hb⟩
    isplitr
    · ipureintro; exact hok
    iframe Hn Hb
    ipureintro; exact hok)
  ihave Hau := HL $$ %A %h %β %(fun o => iprop(β' o ∗ ⌜touchOk J h (hn o)⌝)) %hn %hs' HLd
  iapply osAUnc_mono' $$ [] Hau
  iintro !> %o ⟨HL', Hb, %hok⟩
  simp only
  iframe HL' Hb
  ipureintro; exact touchOk_pin J n h (hn o) hok hP

include bivi in
/-- `TouchDirAll` of an absent name (`.absent`): the `mkdir` lent by `osNamesLendMk`'s first part, the probe in the new
directory by its second, the latter's state carrying the bound on the new directory's entries (`touchLend_pin`). -/
private theorem touchAbsent
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_MkdirAll : os.MkdirAll.specS (GF := GF) (hG := hG))
    (wp_IsDirWriteable : go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec (GF := GF) (hG := hG))
    (hSyncAbove : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot (GF := GF) (hG := hG))
    (hStatAbove : os.Stat.specAboveRoot (GF := GF) (hG := hG))
    (lg : Loc) (R : Roots) (jp : Ino) (d parent name : GoString) (nl : Nat) (qp q r : Qp) (h : NamesH)
    (Ld : NamesH → IProp GF) (LdJ : Ino → NamesH → IProp GF)
    (hd : d = child parent name) (hname : NameOk name) (hlen : d.length < 2 ^ 60) (hnone : h.cur !! name = none)
    (hqr : q + r = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
        osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
        osNames jp (.only [name]) (DFrac.own q) h ∗ Ld h ∗ (osNamesLendMk jp (.only [name]) r name Ld LdJ ∗ osLogLb nl) }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R parent (DFrac.own qp) jp ∗
        osCallPerm (callKey R parent) 1 ∗
        ∃ h' : NamesH, osNames jp (.only [name]) (DFrac.own q) h' ∗ Ld h' ∗
          ((⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ ⌜∀ b, b ≠ name → h'.cur !! b = h.cur !! b⌝ ∗
              tmpSubQ LdJ (h'.cur !! name)) ∨
            (⌜err = interface.nil⌝ ∗ ∃ (hJ : NamesH) (J : Ino) (n : Nat),
              ⌜h'.cur !! name = some (.dir J) ∧ (∀ b, b ≠ name → h'.cur !! b = h.cur !! b) ∧ h'.next ≤ n ∧
                nl ≤ n ∧
                hJ.cur = ∅ ∧ ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n⌝ ∗
              osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ LdJ J hJ ∗ osCommitLb n)) }} := by
  wp_start as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn, HLd, #HLm, #Hnl⟩
  wp_auto
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  simp only [hlgnn, decide_false, Bool.not_false]
  wp_apply wp_verifyAssert_true as -
  subst hd
  icases osPathS_cleanAbs_keep R parent _ jp $$ Hp with ⟨Hp, %hclean⟩
  wp_apply wp_Exist (child parent name) _ _
    (os.Stat.wp_absentS parent name R jp (.only [name]) (DFrac.own qp) (DFrac.own q) h 1 hname
      (by simp [NameSet.Mem]) hnone) $$ [Hp Hn Hperm] as %b ⟨%err, %hb, Hp, Hn, Hperm, %herr⟩
  · iframe; isplitl [] <;> iassumption
  simp only [herr, decide_false] at hb
  subst hb
  wp_auto
  wp_apply wp_Clean (child parent name)
  iintro %cl %hcl
  rw [abs_child hclean hname] at hcl
  subst hcl
  iunfold osPathS at Hp
  icases Hp with ⟨%rt, %j0, %cs, %hpp, Hs⟩
  obtain ⟨hR, hm, hcs, hpar⟩ := hpp
  obtain ⟨rcs, hrcs, hrcsok, hr⟩ := (hR.2.2 _ hm).1
  subst hr hpar
  have hkn : callKey R (child (joinPath (joinPath [] rcs) cs) name) = callKey R (joinPath [] rcs) := by
    rw [← joinPath_snoc]; exact callKey_joinPath hR hm _
  rw [callKey_joinPath hR hm cs]
  wp_auto
  obtain ⟨full, hfull⟩ : ∃ full, full = (rcs ++ cs) ++ [name] := ⟨_, rfl⟩
  have hfok : ∀ c ∈ full, NameOk c := by
    intro c hc
    subst hfull
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | rfl
    · exact hrcsok c hc
    · exact hcs c hc
    · exact hname
  have hflen : full.length = (rcs ++ cs).length + 1 := by subst hfull; simp; omega
  have hdir : os.ancPath (full.take full.length) = child (joinPath (joinPath [] rcs) cs) name := by
    rw [List.take_length, ancPath_ne (by subst hfull; simp), hfull, joinPath_snoc, joinPath_joinPath]
  ihave IH : iprop(∃ (k : Nat) (sl : GoSlice),
      "d" ∷ d_ptr ↦ os.ancPath (full.take k) ∗ "created" ∷ created_ptr ↦ sl ∗
      "Hsl" ∷ sl ↦* touchC full (k + 1) ∗ "Hs" ∷ osSpine j0 cs (DFrac.own qp) jp ∗
      "Hn" ∷ osNames jp (.only [name]) (DFrac.own q) h ∗ "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) 1 ∗
      "%hk" ∷ ⌜k ≤ full.length⌝) $$ [d created Hs Hn Hperm]
  · iexists full.length, slice.nil
    rw [hdir, touchC_end]
    iframe
    isplitl []
    · iapply ownSlice_nil
    ipureintro; exact Nat.le_refl _
  wp_join iprop(∃ (j : Nat) (sl : GoSlice), created_ptr ↦ sl ∗ sl ↦* touchC full j ∗
      osSpine j0 cs (DFrac.own qp) jp ∗ osNames jp (.only [name]) (DFrac.own q) h ∗ osCallPerm (callKey R (joinPath [] rcs)) 1 ∗
      ⌜j ≤ full.length⌝)
    at (App (App (App (Val doFor) _) _) _) with [IH] as ⟨%j, %sl, created, Hsl, Hs, Hn, Hperm, %hj⟩
  · wp_for IH
    wp_apply wp_existAnc wp_Exist hStatAbove R rcs cs name full j0 jp qp (DFrac.own q) h k hfull hR hm hrcs hcs hname
      hnone hk $$ [Hs Hn Hperm] as %b ⟨Hs, Hn, Hperm, %hb⟩
    · iframe; isplitl [] <;> iassumption
    cases b with
    | true =>
      have hkl : k < full.length := by
        rcases Nat.lt_or_eq_of_le hk with h' | h'
        · exact h'
        · exact absurd (hb h') (by decide)
      simp only [Bool.not_true]
      rw [if_neg (by simp only [decide_eq_true_eq]; intro h; exact Bool.false_ne_true (go.intoVal_inj h)),
        if_pos (by simp)]
      isplitr
      · itrivial
      iexists k + 1, sl
      iframe
      ipureintro; omega
    | false =>
      simp only [Bool.not_false]
      rw [if_pos (by simp)]
      wp_auto
      wp_apply wp_slice_literal (V := GoString) [os.ancPath (full.take k)]
      isplitr
      · ipureintro; rfl
      iintro %jsl ⟨Hjsl, Hcap⟩
      wp_auto
      wp_apply wp_slice_append _ [os.ancPath (full.take k)] sl (touchC full (k + 1)) (DFrac.own 1)
        $$ [Hjsl Hcap Hsl] as %s' ⟨Hs', -, -⟩
      · iframe
      rw [List.singleton_append, ← touchC_cons full k hk]
      wp_apply wp_Dir (os.ancPath (full.take k))
      iintro %dr %hdr
      rw [dir_take full hfok k hk] at hdr
      subst hdr
      wp_auto
      by_cases hk0 : k = 0
      · subst hk0
        rw [decide_eq_true (by rfl)]
        wp_auto
        iapply wp_for_post_break
        isplitr
        · ipureintro; rfl
        iexists 0, s'
        iframe
        ipureintro; omega
      · rw [decide_eq_false (by rw [← dir_take full hfok k hk]; exact dir_take_ne full hfok k (by omega) hk)]
        wp_auto
        wp_for_post
        wp_apply wp_Dir (os.ancPath (full.take k))
        iintro %dr %hdr
        rw [dir_take full hfok k hk] at hdr
        subst hdr
        wp_auto
        iexists k - 1, s'
        rw [show k - 1 + 1 = k by omega]
        iframe
        ipureintro; omega
  ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).2 $$ Hs
  imod osNames_restrictCur R jp (.only [name]) _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hc⟩
  have hmk : ∀ dq o, mkOutN (GF := GF) jp (.only [name]) name h dq o = mkOut jp name h dq o := by
    intro dq o
    rcases o with _ | ⟨x, s, J⟩
    · rfl
    · simp only [mkOutN, mkOut,
        restrictN_insert_self _ hc (show (NameSet.only [name]).Mem name by simp [NameSet.Mem])]
  iunfold osNamesLendMk at HLm
  icases HLm with ⟨#HLm1, #HLm2⟩
  ihave Hau := HLm1 $$ %h %hnone HLd
  wp_apply wp_MkdirAll (joinPath (joinPath [] rcs) cs) name (W32 448) R jp qp h q r
      (fun o => iprop(Ld (mkNames jp name h o) ∗ mkHalf LdJ o)) hname hnone hqr (by decide)
      $$ [Hp Hperm Hn Hau] as %err ⟨#Hfe, Hp, Hperm, %o, %hok, ⟨HLd, Hhalf⟩, Hout⟩
  · rw [← callKey_joinPath hR hm cs]; iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  rw [callKey_joinPath hR hm cs]
  ihave Hout : mkOut jp name h (DFrac.own q) o $$ [Hout]
  · rw [← hmk]; iexact Hout
  cases err with
  | ok e =>
    wp_auto
    iapply HΦ
    iframe Hfe Hp Hperm
    rcases o with _ | ⟨x, s, J⟩
    · dsimp only [mkOut, mkNames, mkHalf]
      iexists h
      iframe Hout HLd
      ileft
      isplitr
      · ipureintro; intro hc; cases hc
      isplitr
      · iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
      isplitr
      · ipureintro; intro _ _; rfl
      rw [hnone]; simp only [tmpSubQ]; iempintro
    · dsimp only [mkOut, mkNames, mkHalf]
      icases Hout with ⟨-, Hn1⟩
      icases Hhalf with ⟨%hJ, HJ, HLJ, %hJc⟩
      iexists h.log x (mkEnt jp name J s) (<[name := Node.dir J]> h.cur)
      iframe Hn1 HLd
      ileft
      isplitr
      · ipureintro; intro hc; cases hc
      isplitr
      · iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
      isplitr
      · ipureintro; intro c hcn
        simp only [NamesH.log]; exact GMap.lookup_insert_ne _ _ (Ne.symm hcn)
      rw [show (h.log x (mkEnt jp name J s) (<[name := Node.dir J]> h.cur)).cur !! name = some (.dir J) by
        simp [NamesH.log]]
      iapply tmpSubQ_dir LdJ J hJ (fun c _ => by rw [hJc.1]; simp)
      iframe HJ HLJ
      rw [show hJ.cur !! go!".touch" = none by rw [hJc.1]; simp]
      unfold WalFs.tmpEnt; iempintro
  | nil =>
    obtain ⟨⟨x, s, J⟩, rfl⟩ := Option.isSome_iff_exists.1 (hok rfl)
    dsimp only [mkOut, mkNames, mkHalf]
    icases Hout with ⟨-, Hn1⟩
    icases Hhalf with ⟨%hJ, HJ, HLJ, %hJc⟩
    generalize hh1 : h.log x (mkEnt jp name J s) (<[name := Node.dir J]> h.cur) = h1
    have hcur1 : h1.cur !! name = some (.dir J) := by subst hh1; simp [NamesH.log]
    have hcur1' : ∀ c, c ≠ name → h1.cur !! c = h.cur !! c := by
      intro c hcn; subst hh1; simp only [NamesH.log]; exact GMap.lookup_insert_ne _ _ (Ne.symm hcn)
    have hn1 : h1.next = x + 1 := by subst hh1; simp [NamesH.next, NamesH.log]
    imod osNames_next R jp _ _ h1 CoPset.subseteq_top $$ Hsi Hn1 with ⟨Hn1, #Hlb1⟩
    -- (D31) the sync's bound: the parent claim's next index and the caller's log bound `nl`
    ihave #Hlb : osLogLb (max nl h1.next) $$ []
    · rcases Nat.le_total nl h1.next with hle | hle
      · rw [Nat.max_eq_right hle]; iexact Hlb1
      · rw [Nat.max_eq_left hle]; iexact Hnl
    ihave Hs := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).1 $$ Hp
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    have hCl := touchC_length full j
    wp_auto
    ihave IH : iprop(∃ (i : w64) (dv : GoString),
        "i" ∷ i_ptr ↦ i ∗ "d" ∷ d_ptr ↦ dv ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗
        "Hs" ∷ osSpine j0 cs (DFrac.own qp) jp ∗ "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) 1 ∗
        "Hc" ∷ (⌜sint.nat i < (touchC full j).length⌝ ∨ osCommitLb (max nl h1.next)) ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ (touchC full j).length⌝) $$ [i d err Hs Hperm]
    · iexists W64 0, _
      iframe
      isplitl []
      · ileft; ipureintro; rw [show sint.nat (W64 0) = 0 from rfl]; omega
      ipureintro
      refine ⟨by decide, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl]; omega
    wp_for IH
    obtain ⟨hi0, hil⟩ := Hi
    wp_if_destruct
    · have Hlt : sint.nat i < (touchC full j).length := by rw [Hlen.1]; word
      have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨hi0, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      have He : (touchC full j)[(sint.Z i).toNat]? = some (os.ancPath (full.take (j + sint.nat i))) := by
        rw [show (sint.Z i).toNat = sint.nat i by word, List.getElem?_eq_getElem Hlt, touchC_get]
      have hji : j + sint.nat i ≤ full.length := by omega
      wp_apply wp_load_slice_index sl (sint.Z i) _ (DFrac.own 1) _ hi0 $$ [Hsl] as Hsl
      · iframe; ipureintro; exact He
      wp_apply wp_Dir (os.ancPath (full.take (j + sint.nat i)))
      iintro %dr %hdr
      rw [dir_take full hfok _ hji] at hdr
      subst hdr
      have hk' : j + sint.nat i - 1 ≤ (rcs ++ cs).length := by omega
      rw [show full.take (j + sint.nat i - 1) = (rcs ++ cs).take (j + sint.nat i - 1) by
        rw [hfull, List.take_append_of_le_length hk']]
      wp_apply wp_syncDirAnc hSync hSyncAbove R rcs cs j0 jp (DFrac.own qp) 1 (max nl h1.next) (j + sint.nat i - 1)
        hR hm hrcs hcs hk' $$ [Hs Hperm] as %e ⟨#Hfe, Hs, Hperm, Hr⟩
      · iframe; iframe #
      cases e with
      | ok e =>
        wp_auto
        wp_for_post
        iapply HΦ
        ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).2 $$ Hs
        iframe Hfe Hp Hperm
        iexists h1
        iframe Hn1 HLd
        ileft
        isplitr
        · ipureintro; intro hc; cases hc
        isplitr
        · iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
        isplitr
        · ipureintro; exact hcur1'
        rw [hcur1]
        iapply tmpSubQ_dir LdJ J hJ (fun c _ => by rw [hJc.1]; simp)
        iframe HJ HLJ
        rw [show hJ.cur !! go!".touch" = none by rw [hJc.1]; simp]
        unfold WalFs.tmpEnt; iempintro
      | nil =>
        wp_auto
        wp_for_post
        iframe
        iexists i + W64 1, _
        iframe
        have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
        rw [hi1]
        isplitl [Hr Hc]
        · by_cases hlast : sint.nat i + 1 < (touchC full j).length
          · ileft; ipureintro; exact hlast
          · iright
            have hge : rcs.length ≤ j + sint.nat i - 1 := by
              have : (rcs ++ cs).length = rcs.length + cs.length := List.length_append
              omega
            icases Hr $$ %hge with (%hc | ⟨-, #Hcm⟩)
            · exact absurd rfl hc
            · iexact Hcm
        ipureintro
        refine ⟨by word, by omega⟩
    · icases Hc with (%hc | #Hcm)
      · exfalso; rw [Hlen.1] at hc; word
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).2 $$ Hs
      obtain ⟨ε, a', b', hqd, hqq⟩ := os.qp_common qp q
      subst hqd hqq
      icases (osPathS_frac R (joinPath (joinPath [] rcs) cs) ε a' jp).1 $$ Hp with ⟨Hpe, Hpa⟩
      icases (osNames_frac jp (.only [name]) ε b' h1).1 $$ Hn1 with ⟨Hne, Hnb⟩
      ihave Hpc := osPathS_child R _ name (DFrac.own ε) jp J h1 hname hcur1 $$ Hpe Hne
      imod osNames_histCoh R J (.except []) (DFrac.own (1 : Qp).half) hJ CoPset.subseteq_top $$ Hsi HJ
        with ⟨HJ, %hJcoh⟩
      -- (D6-T6) the new directory's entries on names other than `.touch` are below the parent's next index
      -- `x + 1`, which the parent's sync committed; the probe's entries write only `.touch` (`touchOk`)
      have hP0 : ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < h1.next := by
        intro xe hxe _ _ _
        have hlt := hJcoh.1 xe hxe
        rw [hJc.2] at hlt; rw [hn1]; exact hlt
      ihave #HLJ' := touchLend_pin J (.except []) (1 : Qp).half (LdJ J) h1.next $$ [HLm2]
      · iapply HLm2
      ihave Hte : WalFs.tmpEnt (GF := GF) (hJ.cur !! go!".touch") $$ []
      · rw [show hJ.cur !! go!".touch" = none by rw [hJc.1]; simp]; unfold WalFs.tmpEnt; iempintro
      wp_apply wp_IsDirWriteable (child (joinPath (joinPath [] rcs) cs) name) R J (DFrac.own ε)
          (.except []) (1 : Qp).half (1 : Qp).half 1 hJ
          (fun h' => iprop(LdJ J h' ∗ ⌜∀ xe ∈ h'.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b →
            xe.1 < h1.next⌝)) hlen (by simp [NameSet.Mem]) (Qp.half_add_half 1)
        $$ [Hpc Hperm HJ HLJ Hte]
      · rw [hkn]; iframe; iframe #; ipureintro; exact hP0
      rw [hkn]
      iintro %err ⟨#Hfe, Hpc, Hperm, %hT, HJ, ⟨HLJ, %hPT⟩, Ht, %hpost⟩
      icases Fs.osPathS_unchild R _ name jp J ε a' hname $$ [Hpc Hpa] with ⟨%h'', Hp, Hne, %-⟩
      · iframe
      icases osNames_agree jp (.only [name]) _ _ h'' h1 $$ Hne Hnb with %he
      subst he
      ihave Hn1 := (osNames_frac jp (.only [name]) ε b' h'').2 $$ [Hne Hnb]
      · iframe
      wp_auto
      iapply HΦ
      iframe Hfe Hp Hperm
      iexists h''
      iframe Hn1 HLd
      cases err with
      | ok e =>
        ileft
        isplitr
        · ipureintro; intro hc; cases hc
        isplitr
        · iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
        isplitr
        · ipureintro; exact hcur1'
        rw [hcur1]
        iapply tmpSubQ_dir LdJ J hT (fun c hc => by rw [hpost.2 c hc, hJc.1]; simp)
        iframe HJ HLJ Ht
      | nil =>
        iright
        isplitr
        · ipureintro; rfl
        iexists hT, J, max nl h''.next
        iframe HJ HLJ Hcm
        ipureintro
        refine ⟨hcur1, hcur1', Nat.le_max_right _ _, Nat.le_max_left _ _, ?_,
          fun xe hxe b hb hw => Nat.lt_of_lt_of_le (hPT xe hxe b hb hw) (Nat.le_max_right _ _)⟩
        apply GMap.ext; intro c
        by_cases hc : c = go!".touch"
        · subst hc; rw [hpost.1 rfl]; simp
        · rw [hpost.2 c hc, hJc.1]

include bivi in
/-- `TouchDirAll` of an existing directory (`.dir`): the probe lent by `osNamesLend`. -/
private theorem touchDir
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_CheckDirPermission : go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission.spec (GF := GF)
      (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_IsDirWriteable : go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec (GF := GF) (hG := hG))
    (hSyncAbove : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot (GF := GF) (hG := hG))
    (hStatAbove : os.Stat.specAboveRoot (GF := GF) (hG := hG))
    (lg : Loc) (R : Roots) (J : Ino) (nl : Nat) (d : GoString) (dq : DFrac) (qc : Qp) (N : NameSet) (q r : Qp)
    (hJ : NamesH) (Ld : NamesH → IProp GF) (hlen : d.length < 2 ^ 60) (hmem : N.Mem go!".touch")
    (hqr : q + r = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
        osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗ osNames J N (DFrac.own q) hJ ∗ Ld hJ ∗
        (osNamesLend J N r (touchOk J) Ld ∗ WalFs.tmpEnt (hJ.cur !! go!".touch") ∗ osLogLb nl) }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        ∃ h' : NamesH, osNames J N (DFrac.own q) h' ∗ Ld h' ∗
          (WalFs.tmpEnt (h'.cur !! go!".touch") ∗
            ⌜(err = interface.nil → h'.cur !! go!".touch" = none) ∧
              ∀ b, b ≠ go!".touch" → h'.cur !! b = hJ.cur !! b⌝ ∗
            (⌜err = interface.nil ∧ FsNoErrAt d ∧ ∀ j, (d, j) ∉ R⌝ -∗ osCommitLb nl)) }} := by
  wp_start as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn, HLd, #HL, Htouch, #Hnl⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  simp only [hlgnn, decide_false, Bool.not_false]
  wp_apply wp_verifyAssert_true as -
  icases osPathS_cleanAbs_keep R d dq J $$ Hp with ⟨Hp, %hclean⟩
  -- (#92 item 7) the first `Stat`'s error witnessed: where the file system cannot fail on `d`, `Exist` answers `true`
  have hEx := wp_Exist d
    iprop(osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc)
    (fun err => iprop(osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
      ⌜err ≠ interface.nil → ¬ FsNoErrAt d⌝))
    (by
      iintro %Φ' Hpre HΦ'
      wp_apply os.Stat.wp_dirSW d R J dq qc $$ Hpre as %fi %err ⟨Hp, Hperm, Hor⟩
      iapply HΦ'
      iframe Hp Hperm
      icases Hor with (⟨%fs, %sz, %h1, -⟩ | %h2)
      · ipureintro; intro hne; exact absurd h1.1 hne
      · ipureintro; intro _; exact h2.2)
  wp_apply hEx $$ [Hp Hperm] as %b ⟨%err0, %hb, Hp, Hperm, %hne0⟩
  · iframe; isplitl [] <;> iassumption
  have hbF : b = false → ¬ FsNoErrAt d := fun hbf => hne0 (fun he => by simp [he] at hb; simp [hb] at hbf)
  clear hEx hb hne0
  iunfold osPathS at Hp
  icases Hp with ⟨%rt, %j0, %cs, %hpp, Hs⟩
  obtain ⟨hR, hm, hcs, hd⟩ := hpp
  obtain ⟨rcs, hrcs, hrcsok, hr⟩ := (hR.2.2 _ hm).1
  subst hr hd
  have hkey : callKey R (joinPath (joinPath [] rcs) cs) = callKey R (joinPath [] rcs) :=
    callKey_joinPath hR hm cs
  obtain ⟨full, hfull⟩ : ∃ full, full = rcs ++ cs := ⟨_, rfl⟩
  have hfok : ∀ c ∈ full, NameOk c := by
    intro c hc
    subst hfull
    rcases List.mem_append.1 hc with hc | hc
    · exact hrcsok c hc
    · exact hcs c hc
  have hfne : full ≠ [] := by subst hfull; simp [hrcs]
  have hdfull : joinPath (joinPath [] rcs) cs = os.ancPath full := by
    rw [joinPath_joinPath, ancPath_ne hfne, hfull]
  have hcl : path.cleanModel (joinPath (joinPath [] rcs) cs) = joinPath (joinPath [] rcs) cs :=
    filepath.cleanModel_cleanAbs _ hclean
  cases b
  · have hnF := hbF rfl
    wp_auto
    wp_apply wp_Clean
    iintro %cl %hcl'
    rw [hcl] at hcl'
    subst hcl'
    rw [hdfull]
    have hkey' : callKey R (os.ancPath full) = callKey R (joinPath [] rcs) := hdfull ▸ hkey
    ihave Hperm := osCallPerm_congr _ hkey' $$ Hperm
    wp_auto
    ihave IH : iprop(∃ (k : Nat) (sl : GoSlice),
        "d" ∷ d_ptr ↦ os.ancPath (full.take k) ∗ "created" ∷ created_ptr ↦ sl ∗
        "Hsl" ∷ sl ↦* touchC full (k + 1) ∗ "Hs" ∷ osSpine j0 cs dq J ∗
        "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) qc ∗
        "%hk" ∷ ⌜k ≤ full.length⌝) $$ [d created Hs Hperm]
    · iexists full.length, slice.nil
      rw [List.take_length, touchC_end]
      iframe
      isplitl []
      · iapply ownSlice_nil
      ipureintro; exact Nat.le_refl _
    wp_join iprop(∃ (j : Nat) (sl : GoSlice), created_ptr ↦ sl ∗ sl ↦* touchC full j ∗
        osSpine j0 cs dq J ∗ osCallPerm (callKey R (joinPath [] rcs)) qc ∗ ⌜j ≤ full.length + 1⌝)
      at (App (App (App (Val doFor) _) _) _) with [IH] as ⟨%j, %sl, created, Hsl, Hs, Hperm, %hj⟩
    · wp_for IH
      subst hfull
      wp_apply wp_Exist _ _ _ (wp_statAnc hStatAbove R rcs cs j0 J dq qc k hR hm hrcs hcs hk)
        $$ [Hs Hperm] as %b ⟨%err, %hb, Hs, Hperm⟩
      · iframe; isplitl [] <;> iassumption
      cases b with
      | true =>
        simp only [Bool.not_true]
        rw [if_neg (by simp only [decide_eq_true_eq]; intro h; exact Bool.false_ne_true (go.intoVal_inj h)),
          if_pos (by simp)]
        isplitr
        · itrivial
        iexists k + 1, sl
        iframe
        ipureintro; omega
      | false =>
        simp only [Bool.not_false]
        rw [if_pos (by simp)]
        wp_auto
        wp_apply wp_slice_literal (V := GoString) [os.ancPath ((rcs ++ cs).take k)]
        isplitr
        · ipureintro; rfl
        iintro %jsl ⟨Hjsl, Hcap⟩
        wp_auto
        wp_apply wp_slice_append _ [os.ancPath ((rcs ++ cs).take k)] sl (touchC (rcs ++ cs) (k + 1))
          (DFrac.own 1) $$ [Hjsl Hcap Hsl] as %s' ⟨Hs', -, -⟩
        · iframe
        rw [List.singleton_append, ← touchC_cons (rcs ++ cs) k hk]
        wp_apply wp_Dir (os.ancPath ((rcs ++ cs).take k))
        iintro %dr %hdr
        rw [dir_take (rcs ++ cs) hfok k hk] at hdr
        subst hdr
        wp_auto
        by_cases hk0 : k = 0
        · subst hk0
          rw [decide_eq_true (by rfl)]
          wp_auto
          iapply wp_for_post_break
          isplitr
          · ipureintro; rfl
          iexists 0, s'
          iframe
          ipureintro; omega
        · have hne := dir_take_ne (rcs ++ cs) hfok k (by omega) hk
          rw [dir_take (rcs ++ cs) hfok k hk] at hne
          rw [decide_eq_false hne]
          wp_auto
          wp_for_post
          wp_apply wp_Dir (os.ancPath ((rcs ++ cs).take k))
          iintro %dr %hdr
          rw [dir_take (rcs ++ cs) hfok k hk] at hdr
          subst hdr
          wp_auto
          iexists k - 1, s'
          rw [show k - 1 + 1 = k by omega]
          iframe
          ipureintro; omega
    rw [← hdfull]
    try wp_auto
    -- `wp_spineS` is stated over `os.MkdirAll` (`@! os.MkdirAll`, go-models-rest), not `go!"os.MkdirAll"`
    try rw [show (go!"os.MkdirAll" : GoString) = os.MkdirAll from rfl]
    wp_apply os.MkdirAll.wp_spineS (joinPath [] rcs) j0 (W32 448) R dq qc hR hm cs J hcs (by decide) $$ [Hs Hperm]
      as %err ⟨Hs, Hperm, #Hfe⟩
    · iframe; (repeat' isplitl []) <;> iassumption
    cases err with
    | ok e =>
      wp_auto
      iapply HΦ
      isplitr
      · iexact Hfe
      ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
      iframe Hp Hperm
      iexists hJ
      iframe
      isplitr
      · ipureintro; exact ⟨fun hc => (by cases hc), fun _ _ => rfl⟩
      iintro %hc; exact absurd hc.2.1 hnF
    | nil =>
    imod osNames_next R J _ _ hJ CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    have hCl := touchC_length full j
    wp_auto
    ihave IH : iprop(∃ (i : w64) (dv : GoString),
        "i" ∷ i_ptr ↦ i ∗ "d" ∷ d_ptr ↦ dv ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗
        "Hs" ∷ osSpine j0 cs dq J ∗ "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) qc ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ (touchC full j).length⌝) $$ [i d err Hs Hperm]
    · iexists W64 0, _
      iframe
      ipureintro
      refine ⟨by decide, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl]; omega
    wp_for IH
    obtain ⟨hi0, hil⟩ := Hi
    wp_if_destruct
    · have Hlt : sint.nat i < (touchC full j).length := by rw [Hlen.1]; word
      have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨hi0, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      have He : (touchC full j)[(sint.Z i).toNat]? = some (os.ancPath (full.take (j + sint.nat i))) := by
        rw [show (sint.Z i).toNat = sint.nat i by word, List.getElem?_eq_getElem Hlt, touchC_get]
      have hji : j + sint.nat i ≤ full.length := by omega
      wp_apply wp_load_slice_index sl (sint.Z i) _ (DFrac.own 1) _ hi0 $$ [Hsl] as Hsl
      · iframe; ipureintro; exact He
      wp_apply wp_Dir (os.ancPath (full.take (j + sint.nat i)))
      iintro %dr %hdr
      rw [dir_take full hfok _ hji] at hdr
      subst hdr
      have hk' : j + sint.nat i - 1 ≤ (rcs ++ cs).length := by subst hfull; omega
      rw [hfull]
      wp_apply wp_syncDirAnc hSync hSyncAbove R rcs cs j0 J dq qc hJ.next (j + sint.nat i - 1)
        hR hm hrcs hcs hk' $$ [Hs Hperm] as %e ⟨#Hfe, Hs, Hperm, -⟩
      · iframe; iframe #
      rw [← hfull]
      cases e with
      | ok e =>
        wp_auto
        wp_for_post
        iapply HΦ
        isplitr
        · iexact Hfe
        ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
        ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
        iframe Hp Hperm
        iexists hJ
        iframe
        isplitr
        · ipureintro; exact ⟨fun hc => (by cases hc), fun _ _ => rfl⟩
        iintro %hc; exact absurd hc.2.1 hnF
      | nil =>
        wp_auto
        wp_for_post
        iframe
        iexists i + W64 1, _
        iframe
        have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
        rw [hi1]
        ipureintro
        refine ⟨by word, by omega⟩
    · ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
      try wp_auto
      wp_apply wp_IsDirWriteable _ R J dq N q r qc hJ Ld hlen hmem hqr $$ [Hp Hperm Hn HLd Htouch]
      · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
      iintro %err ⟨Hfe2, Hp, Hperm, %h', Hn, HLd, Ht, %hpost⟩
      wp_auto
      iapply HΦ
      iframe Hfe2 Hp Hperm
      iexists h'
      iframe Hn HLd Ht
      isplitr
      · ipureintro; exact hpost
      iintro %hc; exact absurd hc.2.1 hnF
  · wp_auto
    ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
    wp_apply wp_CheckDirPermission _ _ R J dq qc $$ [Hp Hperm] as %err1 ⟨Hp, Hperm⟩
    · iframe; isplitl [] <;> iassumption
    try wp_auto
    wp_join at next with [err lg]
    · cases err1 with
      | nil => wp_auto; wp_join_done
      | ok e1 =>
      wp_auto
      wp_apply wp_ZError _ as %f -
      try wp_auto
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply wp_Warn
      · iexact Hlg
      wp_join_done
    wp_apply wp_Clean
    iintro %c %hc
    rw [hc, hcl]
    wp_apply wp_Dir
    iintro %dr %hdr
    rw [hdfull] at hdr
    rw [show os.ancPath full = os.ancPath (full.take full.length) by rw [List.take_length]] at hdr
    rw [dir_take full hfok _ (Nat.le_refl _)] at hdr
    subst hdr
    icases (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).1 $$ Hp with Hs
    ihave Hperm := osCallPerm_congr _ hkey $$ Hperm
    subst hfull
    wp_apply wp_syncDirAnc hSync hSyncAbove R rcs cs j0 J dq qc nl ((rcs ++ cs).length - 1)
      hR hm hrcs hcs (by omega) $$ [Hs Hperm] as %e ⟨#Hfe, Hs, Hperm, Hcm⟩
    · iframe; iframe #
    ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
    ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
    cases e with
    | ok e =>
      wp_auto
      iapply HΦ
      isplitr
      · iexact Hfe
      iframe Hp Hperm
      iexists hJ
      iframe
      isplitr
      · ipureintro; exact ⟨fun hc => (by cases hc), fun _ _ => rfl⟩
      iintro %hc
      obtain ⟨h1, -⟩ := hc
      cases h1
    | nil =>
      -- (#92 item 7) the parent's `syncDir` committed `nl`, where `d` is below its root (not a root itself)
      ihave Hw : iprop(⌜∀ j, (joinPath (joinPath [] rcs) cs, j) ∉ R⌝ -∗ osCommitLb nl) $$ [Hcm]
      · iintro %hnr
        by_cases hcs0 : cs = []
        · subst hcs0
          exact absurd hm (by simpa [joinPath] using hnr j0)
        · have hk : rcs.length ≤ (rcs ++ cs).length - 1 := by
            have := List.length_pos_iff.2 hcs0; simp only [List.length_append]; omega
          icases Hcm $$ %hk with (%hne | ⟨-, #Hc⟩)
          · exact absurd rfl hne
          · iexact Hc
      wp_auto
      wp_apply wp_IsDirWriteable _ R J dq N q r qc hJ Ld hlen hmem hqr $$ [Hp Hperm Hn HLd Htouch]
      · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
      iintro %err ⟨Hfe2, Hp, Hperm, %h', Hn, HLd, Ht, %hpost⟩
      wp_auto
      iapply HΦ
      iframe Hfe2 Hp Hperm
      iexists h'
      iframe Hn HLd Ht
      isplitr
      · ipureintro; exact hpost
      iintro %hc
      iapply Hw
      ipureintro; exact hc.2.2

theorem fileutil.TouchDirAll.wp_proof
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_MkdirAll : os.MkdirAll.specS (GF := GF) (hG := hG))
    (wp_CheckDirPermission : go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission.spec (GF := GF)
      (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_IsDirWriteable : go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec (GF := GF) (hG := hG))
    (hSyncAbove : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot (GF := GF) (hG := hG))
    (hStatAbove : os.Stat.specAboveRoot (GF := GF) (hG := hG)) :
    fileutil.TouchDirAll.spec (GF := GF) := by
  intro lg R d t dq qc N q r h Ld LdJ hlen hqr hpre
  cases t with
  | absent jp parent name nl =>
    obtain ⟨hd, hname, rfl, hnone, qd, rfl⟩ := hpre
    exact touchAbsent wp_Exist wp_Clean wp_Dir wp_MkdirAll wp_IsDirWriteable hSync hSyncAbove hStatAbove
      lg R jp d parent name nl qd q r h Ld LdJ hd hname hlen hnone hqr
  | dir J nl =>
    exact touchDir wp_Exist wp_Clean wp_Dir wp_CheckDirPermission wp_ZError wp_Warn wp_IsDirWriteable hSync
      hSyncAbove hStatAbove lg R J nl d dq qc N q r h Ld hlen hpre hqr

theorem fileutil.CreateDirAll.wp_proof (hT : fileutil.TouchDirAll.spec (GF := GF))
    (wp_ReadDir : go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.spec (GF := GF) (hG := hG)) :
    fileutil.CreateDirAll.spec (GF := GF) := by
  intro lg R jp d parent name qp h hd hname hlen hnone
  wp_start as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn⟩
  wp_auto
  -- the caller lends itself the other halves (`osNamesLendMk_own`), and joins them back
  imod osNames_restrictCur R jp (.only [name]) _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hc⟩
  icases (osNames_join jp _ _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  ihave #HLm := osNamesLendMk_own (GF := GF) jp (.only [name]) (1 : Qp).half name (by simp [NameSet.Mem])
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  wp_apply hT lg R d (.absent jp parent name 0) (DFrac.own qp) 1 (.only [name]) (1 : Qp).half (1 : Qp).half h
      (fun h' => iprop(osNames jp (.only [name]) (DFrac.own (1 : Qp).half) h' ∗
        ⌜restrictN (.only [name]) h'.cur = h'.cur⌝))
      (fun J hJ => osNames J (.except []) (DFrac.own (1 : Qp).half) hJ) hlen (Qp.half_add_half 1)
      ⟨hd, hname, rfl, hnone, qp, rfl⟩
    $$ [Hp Hperm Hq Hr] as %err ⟨-, Hp, Hperm, %h', Hq, ⟨Hr, -⟩, Hres⟩
  · iframe; iframe #; isplitr
    · ipureintro; exact hc
    · dsimp only; isplitl []
      · iexact HLm
      · iexact Hlb0
  simp only [TouchAt.ino, TouchAt.base]
  ihave Hn := (osNames_join jp _ _ _ h' (Qp.half_add_half 1)).1 $$ [Hq Hr]
  · iframe
  icases Hres with (⟨%herr, -, -, Hsub⟩ | ⟨%herr, %hJ, %J, %n, %hf, HJq, HJr, #Hc⟩)
  · cases err with
    | nil => exact absurd rfl herr
    | ok e =>
      wp_auto
      iapply HΦ
      iframe
      ileft
      isplitr
      · ipureintro; intro hc; cases hc
      iexists h'
      unfold tmpDirH
      iframe Hn
      iapply tmpSubQ_own $$ Hsub
  subst herr hd
  ihave HJ := (osNames_join J (.except []) _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
  · iframe
  wp_auto
  obtain ⟨ε, a', b', hqd, hqq⟩ := os.qp_common qp 1
  subst hqd
  icases (osPathS_frac R parent ε a' jp).1 $$ Hp with ⟨Hpe, Hpa⟩
  icases (osNames_join jp (.only [name]) ε b' h' hqq).2 $$ Hn with ⟨Hne, Hnb⟩
  ihave Hpc := osPathS_child R _ name (DFrac.own ε) jp J h' hname hf.1 $$ Hpe Hne
  icases osCallPerm_child R parent name _ jp 1 $$ Hpa Hperm with ⟨Hpa, Hperm⟩
  wp_apply wp_ReadDir (child parent name) slice.nil [] [] (DFrac.own 1) R J (DFrac.own ε) 1 (.except [])
      (DFrac.own 1) hJ rfl $$ [Hpc Hperm HJ]
  · iframe
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []
    · iapply ownSlice_nil
    iapply BigSepL.bigSepL_nil.2
    iempintro
  iintro %r %e ⟨Hpc, Hperm, HJ, -, Hres⟩
  icases Fs.osPathS_unchild R _ name jp J ε a' hname $$ [Hpc Hpa] with ⟨%h'', Hp, Hne, %-⟩
  · iframe
  icases osCallPerm_unchild R parent name _ jp 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  icases osNames_agree jp (.only [name]) _ _ h'' h' $$ Hne Hnb with %he
  subst he
  ihave Hn := (osNames_join jp (.only [name]) ε b' h'' hqq).1 $$ [Hne Hnb]
  · iframe
  icases Hres with (⟨%names, %rs, %hrd, Hr⟩ | ⟨%he, -⟩)
  · obtain ⟨rfl, -, hnm, -, hout⟩ := hrd
    have hnames : names = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro b hb
      have := (hnm b (by simp [NameSet.Mem])).2 hb
      rw [hf.2.2.2.2.1] at this; simp at this
    subst hnames
    obtain ⟨srt, hperm, -, hrs⟩ := hout
    have hsrt : srt = [] := (List.Perm.nil_eq hperm).symm
    subst hsrt
    simp only [fileutil.optsExt, List.foldl_nil, ↓reduceIte] at hrs
    subst hrs
    ihave %hl := ownSlice_len _ _ _ $$ Hr
    have hr0 : r.len = W64 0 := by simp at hl; word
    wp_auto
    rw [hr0]
    wp_auto
    iapply HΦ
    iframe
    iright
    isplitr
    · ipureintro; rfl
    iexists h'', hJ, J, n
    iframe
    isplitl []
    · ipureintro; exact ⟨hf.1, hf.2.2.1, hf.2.2.2.2.1⟩
    iexact Hc
  · cases e with
    | nil => exact absurd rfl he.1
    | ok e =>
      wp_auto
      iapply HΦ
      iframe
      ileft
      isplitr
      · ipureintro; intro hc; cases hc
      iexists h''
      iapply tmpDirH_dirE jp name h'' J hJ hf.1 hf.2.2.2.2.1 $$ [Hn HJ]
      iframe

end proof

end EtcdGrove
end Perennial
